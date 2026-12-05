import ProsysLint.Finding
import ProsysLintDriver.Process
import ProsysLintDriver.Workspace

/-!
Elaborates the linted modules with the `ProsysLint` plugin and reads the findings that it writes.

Below a directory named by the module, the plugin writes one JSON file per command with findings into
a directory named by the `lean` process, and a `done.json` record with that name, the FNV-1a hash of
the source, the header findings and the test cases without an intent comment. The driver elaborates
a module only when Lake's input hash of the module, the plugin or the scope of the module changed
since its last successful elaboration.
-/

namespace ProsysLintDriver

open Lean ProsysLint
open System (FilePath)

/-- The file that stores the key of the last successful elaboration of a module. -/
def keyFileName : String :=
  "inputs.key"

/-- Reads a JSON file. -/
def readJsonFile (path : FilePath) (description : String) : IO Json := do
  unless ← path.pathExists do
    throw <| IO.userError s!"{description} {path} is missing; build the module first"
  IO.ofExcept <| Json.parse (← IO.FS.readFile path)

/-- Adds the plugin to the plugins of a Lake setup. -/
def addPlugin (setup : Json) (plugin : FilePath) : Except String Json := do
  let entry := Json.mkObj [("path", toJson plugin.toString)]
  let plugins ← setup.getObjValAs? (Array Json) "plugins"
  let plugins := if plugins.contains entry then plugins else plugins.push entry
  return setup.mergeObj (Json.mkObj [("plugins", toJson plugins)])

/-- A module whose key changed since its last successful elaboration. -/
structure StaleModule where
  /-- The linted module. -/
  module : LintedModule
  /-- The key of the current inputs of the module. -/
  key : String

/-- Returns the key of the module, or nothing when its last successful run had the same key. -/
def staleKey? (output : FilePath) (pluginHash : String) (module : LintedModule)
    : IO (Option StaleModule) := do
  let trace ← readJsonFile module.trace s!"the trace of {module.name}"
  let inputHash ← IO.ofExcept (trace.getObjVal? "depHash")
  let key := s!"{inputHash.compress} {pluginHash} {module.scope.name}"
  let directory := output / module.name.toString
  let keyFile := directory / keyFileName
  if (← (directory / "done.json").pathExists) && (← keyFile.pathExists) then
    if (← IO.FS.readFile keyFile) == key then
      return none
  return some { module, key }

/-- The process that elaborates one module with the plugin: `lean <source> --setup <setup>`. -/
def elaboration (lean : IO.Process.SpawnArgs) (package output : FilePath) (stale : StaleModule)
    : IO.Process.SpawnArgs :=
  let setup := output / stale.module.name.toString / "setup.json"
  {
    lean with
    args := lean.args ++ #[stale.module.source.toString, "--setup", setup.toString]
    cwd := package
    env :=
      lean.env ++
        #[("PROSYS_LINT_OUTPUT", some output.toString),
          ("PROSYS_LINT_SCOPE", some stale.module.scope.name)]
  }

/-- Elaborates one module and stores its key after a successful run. -/
def elaborate (lean : IO.Process.SpawnArgs) (package output : FilePath) (stale : StaleModule)
    : IO Check := do
  let check ← runCheck stale.module.name.toString (elaboration lean package output stale)
  if check.exitCode == 0 then
    IO.FS.writeFile (output / stale.module.name.toString / keyFileName) stale.key
  return check

/-- Finds the stale module of a name. -/
def findStale (stale : Array StaleModule) (name : String) : IO StaleModule := do
  let some found := stale.find? (·.module.name.toString == name)
    | throw <| IO.userError s!"no stale module {name}"
  return found

/-- Elaborates each module with the plugin unless its key matches its last successful run.

The key is Lake's input hash of the module, the hash of the plugin library and the scope of the
module. Each `lean` process uses the setup that Lake compiled the module with, plus the plugin, and
writes no build output. -/
def elaborateStaleModules (lean : IO.Process.SpawnArgs) (package output : FilePath)
    (modules : Array LintedModule) (plugin : FilePath) (jobs : Nat) (progress : ProgressOutput)
    : IO Unit := do
  let pluginHash := (← IO.FS.readFile (plugin.addExtension "hash")).trimAscii.toString
  let stale ← modules.filterMapM (staleKey? output pluginHash)
  for entry in stale do
    let setup ← readJsonFile entry.module.setup s!"the setup of {entry.module.name}"
    let directory := output / entry.module.name.toString
    IO.FS.createDirAll directory
    IO.FS.writeFile (directory / "setup.json") (← IO.ofExcept (addPlugin setup plugin)).compress
  let start ← IO.monoMsNow
  let names := stale.map (·.module.name.toString)
  let failed ← runChecks names (fun name => findStale stale name >>= elaborate lean package output) jobs progress
  unless failed.isEmpty do
    throw <| IO.userError <|
      s!"the plugin failed to elaborate {failed.size} modules: {", ".intercalate failed.toList}"
  progress.writeLine <|
    s!"prosys-lint: elaborated {stale.size} of {modules.size} modules of {package} with the " ++
      s!"plugin in {formatSeconds ((← IO.monoMsNow) - start)}"

/-- Reads the findings that one elaboration of a module wrote. -/
def recordedFindings (output : FilePath) (module : Name) (completion : Completion)
    : IO (Array Finding) := do
  let directory := output / module.toString / completion.build
  let mut findings := completion.findings
  if ← directory.isDir then
    let files := (← directory.readDir).filter (·.fileName.endsWith ".json") |>.map (·.path)
    for file in files.qsort (·.toString < ·.toString) do
      findings := findings ++ (← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?))
  return findings

/-- Returns the completion record of the current source, if the plugin wrote one. -/
def currentCompletion? (output : FilePath) (module : LintedModule) (source : String)
    : IO (Option Completion) := do
  let file := output / module.name.toString / "done.json"
  unless ← file.pathExists do
    return none
  let completion : Completion ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  if completion.source != hexDigits (fnv1a source.toUTF8) then
    return none
  return some completion

/-- Returns the findings of the current sources and the modules that have none recorded. -/
def syntaxFindings (repository output : FilePath) (modules : Array LintedModule)
    : IO (Array PathFinding × Array Name) := do
  let mut findings := #[]
  let mut missing := #[]
  for module in modules do
    let source := (← IO.FS.readFile module.source).replace "\r\n" "\n"
    match ← currentCompletion? output module source with
    | none => missing := missing.push module.name
    | some completion =>
      let lines := sourceLines source
      let path := relativePath module.source repository
      for finding in ← recordedFindings output module.name completion do
        unless leanComments.allows (lineText lines finding.line) finding.rule do
          findings := findings.push {
            rule := finding.rule
            path
            line := finding.line
            subject := finding.subject
            message := finding.message
          }
  return (findings, missing)

end ProsysLintDriver
