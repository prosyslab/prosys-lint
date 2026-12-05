import Lake.Toml.Load
import ProsysLint.SyntaxRules
import ProsysLintDriver.Report

/-!
Reads the `[[lean]]` table of `prosys-lint.toml` that configures the Lake package of the driver.

The repository keeps one configuration file. Its `[python]` table belongs to the Python linter, and
each `[[lean]]` table configures the Lake package in its `root` directory.
-/

namespace ProsysLintDriver

open Lean ProsysLint
open System (FilePath)
open Lake.Toml (Table Value)

/-- The configuration file that the driver reads when no `--config` names another one. -/
def defaultConfigurationFile : FilePath :=
  "prosys-lint.toml"

/-- What the configuration says about the Lake package of the driver. -/
structure PackageConfig where
  /-- The directory of the configuration file; finding and baseline paths are relative to it. -/
  repository : FilePath
  /-- The directory of the Lake package. -/
  package : FilePath
  /-- The module roots of each scope: a library name or the root module of an executable. -/
  scopes : Array (Scope × Array Name)
  /-- The baseline of reviewed environment exceptions. -/
  baseline : FilePath
  /-- The rules that the package does not check. -/
  ignore : Array String
  /-- Whether the environment rules run. -/
  environment : Bool
  /-- Whether Batteries' linters run. -/
  batteries : Bool

/-- Stops the driver with a configuration error. -/
def configError {α : Type} (message : String) : IO α :=
  throw <| IO.userError message

/-- Parses a TOML file. -/
def readToml (path : FilePath) : IO (String × Table) := do
  let text ← IO.FS.readFile path
  match ← (Lake.Toml.loadToml (Parser.mkInputContext text path.toString)).toBaseIO with
  | .ok table => return (text, table)
  | .error log =>
    let messages ← log.toList.mapM (·.toString)
    configError s!"cannot read {path}:\n{"".intercalate messages}"

/-- Rejects the keys of a table that the configuration does not define. -/
def checkKeys (table : Table) (allowed : Array String) (place : String) : IO Unit := do
  let unknown := table.keys.map (·.toString (escape := false)) |>.filter (!allowed.contains ·)
  unless unknown.isEmpty do
    configError s!"{place} has unknown keys: {", ".intercalate unknown.toList}"

/-- Reads one element of a list of non-empty strings. -/
def listString (key place : String) : Value → IO String
  | .string _ text => if text.isEmpty then configError s!"{place}: `{key}` has an empty string" else pure text
  | _ => configError s!"{place}: `{key}` must be a list of non-empty strings"

/-- Reads an optional list of non-empty strings. -/
def stringList (table : Table) (key place : String) : IO (Array String) := do
  match table.find? (.mkSimple key) with
  | none => return #[]
  | some (.array _ items) => items.mapM (listString key place)
  | some _ => configError s!"{place}: `{key}` must be a list of non-empty strings"

/-- Reads an optional boolean that is true by default. -/
def boolean (table : Table) (key place : String) : IO Bool := do
  match table.find? (.mkSimple key) with
  | none => return true
  | some (.boolean _ value) => return value
  | some _ => configError s!"{place}: `{key}` must be true or false"

/-- Reads one `[[lean]]` entry as a table. -/
def leanTable (place : String) : Value → IO Table
  | .table _ table => pure table
  | _ => configError s!"{place} must be a table"

/-- Resolves the `root` of a `[[lean]]` table to the real path of its directory. -/
def tableRoot (repository : FilePath) (place : String) (table : Table) : IO FilePath := do
  let some (.string _ root) := table.find? `root
    | configError s!"{place}: `root` must name the directory of the Lake package"
  unless ← (repository / root).isDir do
    configError s!"{place}: the root {root} is not a directory"
  IO.FS.realPath (repository / root)

/-- Reads the module roots of one scope. -/
def scopeRoots (table : Table) (place : String) (scope : Scope) : IO (Scope × Array Name) := do
  return (scope, (← stringList table scope.name place).map String.toName)

/-- Reads the baseline path, by default `prosys-lint-baseline.json` in the package directory. -/
def baselinePath (repository package : FilePath) (table : Table) (place : String) : IO FilePath := do
  match table.find? `baseline with
  | none => return package / "prosys-lint-baseline.json"
  | some (.string _ path) => return repository / path
  | some _ => configError s!"{place}: `baseline` must be a path"

/-- Reads the configuration of the package from its `[[lean]]` table. -/
def packageConfig (repository package : FilePath) (place : String) (table : Table)
    : IO PackageConfig := do
  let keys :=
    #["root", "baseline", "ignore", "environment", "batteries"] ++ Scope.all.map Scope.name
  checkKeys table keys place
  let scopes ← Scope.all.mapM (scopeRoots table place)
  if scopes.all (·.2.isEmpty) then
    configError s!"{place}: name module roots in `production`, `tests` or `proofs`"
  let ignore ← stringList table "ignore" place
  let unknown := ignore.filter (!leanRules.contains ·)
  unless unknown.isEmpty do
    configError s!"{place}: `ignore` names rules that the Lean linter does not check: {unknown}"
  return {
    repository
    package
    scopes
    baseline := ← baselinePath repository package table place
    ignore
    environment := ← boolean table "environment" place
    batteries := ← boolean table "batteries" place
  }

/-- Reads the `[[lean]]` tables of the configuration. -/
def leanTables (path : FilePath) (table : Table) : IO (Array Table) := do
  match table.find? `lean with
  | none => return #[]
  | some (.array _ entries) => entries.mapIdxM (fun index => leanTable s!"[[lean]] entry {index + 1}")
  | some _ => configError s!"{path}: `lean` must be an array of tables, written `[[lean]]`"

/-- Reads the configuration of the Lake package in `package` from the configuration file. -/
def loadPackageConfig (path package : FilePath) : IO PackageConfig := do
  unless ← path.pathExists do
    configError s!"cannot find the configuration {path}; pass its path with `--config`"
  let (_, table) ← readToml path
  checkKeys table #["python", "lean"] path.toString
  let some repository := (← IO.FS.realPath path).parent
    | configError s!"{path} lies in no directory"
  let packageDirectory ← IO.FS.realPath package
  let tables ← leanTables path table
  let mut selected := #[]
  for (entry, index) in tables.zipIdx do
    let place := s!"[[lean]] entry {index + 1}"
    if (← tableRoot repository place entry) == packageDirectory then
      selected := selected.push (place, entry)
  match selected with
  | #[(place, entry)] => packageConfig repository packageDirectory place entry
  | #[] => configError s!"{path} has no [[lean]] table whose root is {packageDirectory}"
  | _ => configError s!"{path} has several [[lean]] tables whose root is {packageDirectory}"

end ProsysLintDriver
