import ProsysLintDriver

/-! Helpers that compile Lean fixtures with the plugin, run the layers on them and compare results. -/

namespace ProsysLintTests

open Lean ProsysLint ProsysLintDriver
open System (FilePath)

/-- A named test. -/
structure TestCase where
  /-- The name that the test report shows. -/
  name : String
  /-- The test, which throws when it fails. -/
  run : IO Unit

/-- Fails the running test. -/
def failTest {α : Type} (message : String) : IO α :=
  throw <| IO.userError message

/-- Fails the running test unless the values are equal. -/
def expectEqual {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    failTest s!"{label}\n  expected: {repr expected}\n  actual:   {repr actual}"

/-- Fails the running test unless the action throws an error whose message contains the text. -/
def expectError {α : Type} (label expected : String) (action : IO α) : IO Unit := do
  let outcome ← action.toBaseIO
  match outcome with
  | .ok _ => failTest s!"{label}: expected an error containing `{expected}`"
  | .error error =>
    unless (toString error).contains expected do
      failTest s!"{label}: expected an error containing `{expected}`, got `{error}`"

/-- Runs an action in a new directory below the repository `tmp/` and removes it afterwards. -/
def withScratch {α : Type} (name : String) (action : FilePath → IO α) : IO α := do
  let directory := (← IO.currentDir) / "tmp" / s!"{name}-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDirAll directory
  try action directory finally IO.FS.removeDirAll directory

/-- Writes files below a directory, creating their parent directories. -/
def writeFiles (directory : FilePath) (files : List (String × String)) : IO Unit := do
  for (relative, text) in files do
    let path := directory / relative
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile path text

/-- Orders (rule, line, detail) rows. -/
def rowBefore (left right : String × Nat × String) : Bool :=
  ((compare left.1 right.1).then ((compare left.2.1 right.2.1).then (compare left.2.2 right.2.2))) == .lt

/-- Orders pairs of strings. -/
def pairBefore (left right : String × String) : Bool :=
  ((compare left.1 right.1).then (compare left.2 right.2)) == .lt

/-- Runs a process and fails the test when it fails. -/
def runOk (spawn : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output spawn
  unless result.exitCode == 0 do
    failTest s!"`{spawn.cmd} {spawn.args}` failed with {result.exitCode}:\n{result.stdout}{result.stderr}"
  return result.stdout

/-- Builds a target of this repository and returns its output file. -/
def queryTarget (target : String) : IO FilePath := do
  let output ← runOk { cmd := ← lakeTool "LAKE", args := #["query", target] }
  return output.trimAscii.toString

/-- The plugin library, built once per test run. -/
initialize pluginPath : IO.Ref (Option FilePath) ← IO.mkRef none

/-- Returns the plugin library, building it on first use. -/
def plugin : IO FilePath := do
  if let some path ← pluginPath.get then
    return path
  let path ← queryTarget pluginTarget
  pluginPath.set (some path)
  return path

/-- The driver executable, built once per test run. -/
initialize driverPath : IO.Ref (Option FilePath) ← IO.mkRef none

/-- Returns the driver executable, building it on first use. -/
def driver : IO FilePath := do
  if let some path ← driverPath.get then
    return path
  let path ← queryTarget "prosys-lint/prosys-lint"
  driverPath.set (some path)
  return path

/-- Returns `LEAN_PATH` with a directory in front, so that `lean` imports the modules below it. -/
def leanPathWith (directory : FilePath) : IO String := do
  return s!"{directory}:{(← IO.getEnv "LEAN_PATH").getD ""}"

/-- Compiles one module with the plugin in a scope and returns its findings as (rule, line, detail). -/
def lintLean (directory : FilePath) (scope : Scope) (source : String) (module : Name := `Fixture)
    : IO (Array (String × Nat × String)) := do
  let path := directory / "Fixture.lean"
  IO.FS.writeFile path source
  let setup := directory / "setup.json"
  let setupJson :=
    Json.mkObj [
      ("name", toJson module.toString),
      ("package", "prosys-lint"),
      ("isModule", false),
      ("options", Json.mkObj []),
      ("plugins", toJson #[(← plugin).toString]),
      ("importArts", Json.mkObj []),
      ("dynlibs", Json.arr #[])
    ]
  IO.FS.writeFile setup setupJson.compress
  let output := directory / "findings"
  discard <| runOk {
    cmd := ← lakeTool "LEAN"
    args := #[path.toString, "--setup", setup.toString]
    env := #[("PROSYS_LINT_OUTPUT", some output.toString), ("PROSYS_LINT_SCOPE", some scope.name)]
  }
  let linted : LintedModule := { name := module, scope, source := path, trace := "", setup }
  let (findings, missing) ← syntaxFindings directory output #[linted]
  expectEqual "modules without findings" missing #[]
  let rows := findings.map fun located =>
    (located.finding.rule, located.finding.line, ((located.finding.subject.splitOn "|").drop 1 |> "|".intercalate))
  return rows.qsort rowBefore

/-- Compiles a module into an `.olean` below the directory, which the environment layer imports. -/
def compileModule (directory : FilePath) (module : Name) (source : String) : IO Unit := do
  let path := (module.components.foldl (fun path part => path / part.toString) directory).addExtension "lean"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path source
  discard <| runOk {
    cmd := ← lakeTool "LEAN"
    args := #[path.toString, "-o", (path.withExtension "olean").toString]
    env := #[("LEAN_PATH", some (← leanPathWith directory))]
  }

/-- Runs the environment rules on the compiled modules below the directory as (rule, subject). -/
def runEnvironmentRules (directory : FilePath) (request : Request) : IO (Array (String × String)) := do
  let driverProcess := {
    cmd := (← driver).toString
    env := #[("LEAN_PATH", some (← leanPathWith directory))]
  }
  let findings ← environmentFindings driverProcess (directory / "request.json") 2 request
  let rows := findings.map fun (_, reported) => (reported.rule, reported.subject)
  return rows.qsort pairBefore

/-- Lists modules with one scope for an environment request. -/
def scopedModules (scope : Scope) (modules : Array Name) : Array RequestModule :=
  modules.map fun name => { name, scope }

end ProsysLintTests
