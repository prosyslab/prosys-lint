import ProsysLintDriver.Baseline
import ProsysLintDriver.Batteries
import ProsysLintDriver.Environment
import ProsysLintDriver.Syntax

/-!
The command line of the Lean linter, which `lake lint` runs as the lint driver of a package:

```
lake lint -- [check | baseline] [--config <file>] [--layers <layers>] [--jobs <n>] [--no-baseline]
```

Three layers report findings:

- `lean`: the `ProsysLint` plugin runs while the driver elaborates each linted module again, and the
  driver checks rule L9 on the Lake targets.
- `environment`: child processes of the driver import the compiled modules and the driver checks the
  whole-program rules.
- `batteries`: Batteries' `runLinter` checks each module of the default targets.

A syntax finding is an exception when its reported line carries `-- prosys-lint: allow <ID> <reason>`,
or `# prosys-lint: allow <ID> <reason>` in `lakefile.toml`. An environment finding is an exception
when the baseline lists it with a reason.
-/

namespace ProsysLintDriver

open Lean ProsysLint
open System (FilePath)

/-- The layers of the Lean linter. -/
def layerNames : Array String :=
  #["lean", "environment", "batteries"]

/-- The Lake target of the plugin library. -/
def pluginTarget : String :=
  "prosys-lint/ProsysLint:shared"

/-- The Lake target of Batteries' linter executable. -/
def runLinterTarget : String :=
  "batteries/runLinter"

/-- What the command line asks for. -/
structure Options where
  /-- `check` compares the findings with the baseline; `baseline` rewrites the baseline. -/
  command : String := "check"
  /-- The configuration file. -/
  config : FilePath := defaultConfigurationFile
  /-- The layers to run, or every layer that the configuration turns on. -/
  layers : Option (Array String) := none
  /-- The number of module processes that run at a time. -/
  jobs : Nat
  /-- Whether the baseline exempts environment findings. -/
  useBaseline : Bool := true

/-- Parses the comma-separated layers of `--layers`. -/
def parseLayers (text : String) : Except String (Array String) := do
  let layers := text.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray
  let unknown := layers.filter (!layerNames.contains ·)
  unless unknown.isEmpty do
    throw s!"unknown layers {unknown}; choose from {layerNames}"
  return layers

/-- Parses a positive number of jobs. -/
def parseJobs (text : String) : Except String Nat := do
  let some jobs := text.toNat? | throw s!"--jobs needs a number, got `{text}`"
  if jobs == 0 then
    throw "--jobs must be positive"
  return jobs

/-- Parses the arguments of the driver. -/
def parseOptions : List String → Options → Except String Options
  | [], options => pure options
  | "check" :: rest, options => parseOptions rest { options with command := "check" }
  | "baseline" :: rest, options => parseOptions rest { options with command := "baseline" }
  | "--config" :: path :: rest, options => parseOptions rest { options with config := path }
  | "--layers" :: text :: rest, options => do
    parseOptions rest { options with layers := some (← parseLayers text) }
  | "--jobs" :: text :: rest, options => do
    parseOptions rest { options with jobs := ← parseJobs text }
  | "--no-baseline" :: rest, options => parseOptions rest { options with useBaseline := false }
  | argument :: _, _ => throw s!"unknown argument `{argument}`"

/-- Returns the layers that the configuration turns on. -/
def configuredLayers (config : PackageConfig) : Array String :=
  #["lean"]
  ++ (if config.environment then #["environment"] else #[])
  ++ (if config.batteries then #["batteries"] else #[])

/-- Returns the layers to run: the requested ones, which the configuration must turn on. -/
def selectedLayers (options : Options) (config : PackageConfig) : IO (Array String) := do
  let enabled := configuredLayers config
  let layers := options.layers.getD enabled
  let off := layers.filter (!enabled.contains ·)
  unless off.isEmpty do
    configError s!"the configuration turns off the layers {off}"
  if options.command == "baseline" && !layers.contains "environment" then
    configError "`baseline` needs the environment layer"
  return layers

/-- Returns the output file of a tool target that `lake query` built. -/
def toolPath (tools : Array (String × FilePath)) (target : String) : IO FilePath := do
  let some (_, path) := tools.find? (·.1 == target)
    | throw <| IO.userError s!"the tool {target} was not built"
  return path

/-- Turns an environment finding into a finding at the source of its module. -/
def environmentPathFinding (modules : Array LintedModule) (repository : FilePath)
    (finding : ModuleFinding) : IO PathFinding := do
  let some module := modules.find? (·.name == finding.module)
    | throw <| IO.userError s!"the environment rules report the unlinted module {finding.module}"
  return {
    rule := finding.rule
    path := relativePath module.source repository
    line := finding.line
    subject := finding.subject
    message := finding.message
  }

/-- The findings of a run, and the modules whose Batteries check failed. -/
structure Results where
  /-- The findings of the rules that the configuration does not ignore. -/
  findings : Array PathFinding
  /-- Modules whose Batteries check failed; these failures take no baseline entry. -/
  batteriesFailures : Array String

/-- Runs the syntax layer: rule L9, then the plugin on every module whose inputs changed. -/
def syntaxLayer (workspace : Lake.Workspace) (config : PackageConfig) (modules : PackageModules)
    (plugin : FilePath) (jobs : Nat) (progress : ProgressOutput) : IO (Array PathFinding) := do
  let package := workspace.root
  let output := package.buildDir / "prosys-lint"
  let lean := { cmd := ← lakeTool "LEAN" }
  elaborateStaleModules lean package.dir output modules.modules plugin jobs progress
  let (findings, missing) ← syntaxFindings config.repository output modules.modules
  unless missing.isEmpty do
    throw <| IO.userError <|
      s!"{missing.size} modules have no findings for their current source, for example " ++
        s!"{missing.extract 0 5}. Build them and run the check again."
  return (← strictTargetFindings package config modules) ++ findings

/-- Runs the environment layer in child processes of the driver. -/
def environmentLayer (workspace : Lake.Workspace) (config : PackageConfig)
    (modules : PackageModules) (jobs : Nat) : IO (Array PathFinding) := do
  let request : Request :=
    {
      executables := modules.executables
      roots := modules.libraryRoots
      modules := modules.modules.map fun module => { name := module.name, scope := module.scope }
    }
  let requestFile := workspace.root.buildDir / "prosys-lint" / "environment-request.json"
  let driver := { cmd := (← IO.appPath).toString }
  let findings ← environmentFindings driver requestFile jobs request
  findings.mapM (environmentPathFinding modules.modules config.repository)

/-- Runs the selected layers on the package. -/
def runLayers (workspace : Lake.Workspace) (config : PackageConfig) (layers : Array String)
    (jobs : Nat) (progress : ProgressOutput) : IO Results := do
  let modules ← packageModules workspace.root config
  discard <| runLake workspace (#["build"] ++ modules.targets)
  let targets :=
    #[("lean", pluginTarget), ("batteries", runLinterTarget)].filter (layers.contains ·.1)
    |>.map (·.2)
  let tools := targets.zip (← queryTargets workspace targets)
  let mut findings := #[]
  if layers.contains "lean" then
    findings := findings ++ (← syntaxLayer workspace config modules (← toolPath tools pluginTarget) jobs progress)
  if layers.contains "environment" then
    findings := findings ++ (← environmentLayer workspace config modules jobs)
  let mut failures := #[]
  if layers.contains "batteries" then
    -- `runLinter --no-build` imports the default targets, so they must be built.
    discard <| runLake workspace #["build"]
    let runLinter := { cmd := (← toolPath tools runLinterTarget).toString }
    failures ←
      runBatteries runLinter workspace.root.dir (← defaultModules workspace.root) jobs progress
  return { findings := findings.filter (!config.ignore.contains ·.rule), batteriesFailures := failures }

/-- Compares the findings with the baseline and returns the exit code. -/
def check (config : PackageConfig) (results : Results) (layers : Array String) (useBaseline : Bool)
    : IO UInt32 := do
  let baseline ←
    if useBaseline then
      loadBaseline config.baseline config.ignore (layers.contains "environment")
    else
      pure {}
  let (new, stale) := compareBaseline results.findings baseline
  reportDifferences results.findings new stale
  if !new.isEmpty || !stale.isEmpty || !results.batteriesFailures.isEmpty then
    return 1
  IO.println s!"prosys-lint: {results.findings.size} findings, all listed in the baseline."
  return 0

/-- Rewrites the baseline from the environment findings and returns the exit code. -/
def updateBaseline (config : PackageConfig) (results : Results) : IO UInt32 := do
  let entries ← writeBaseline config.baseline results.findings
  IO.println s!"Recorded {entries.size} environment entries in {config.baseline}."
  let unrecorded := results.findings.filter (!environmentRules.contains ·.rule)
  for finding in unrecorded.qsort PathFinding.before do
    IO.println finding.format
  let missingReasons := entries.filter (·.reason.isNone)
  for entry in missingReasons do
    IO.println s!"{formatKey entry.key} needs a non-empty reason"
  unless unrecorded.isEmpty do
    IO.println <|
      s!"{unrecorded.size} syntax findings take no baseline entry. Fix them or write an allow " ++
        "comment."
  let failed := !unrecorded.isEmpty || !missingReasons.isEmpty || !results.batteriesFailures.isEmpty
  return if failed then 1 else 0

/-- The number of jobs when `--jobs` is absent: the hardware threads of the machine. -/
def defaultJobs : Nat :=
  max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat

/-- Checks the package of the current directory, or rewrites its baseline. -/
def runCommand (arguments : List String) : IO UInt32 := do
  let options ← IO.ofExcept (parseOptions arguments { jobs := defaultJobs })
  let workspace ← loadLakeWorkspace "."
  let config ← loadPackageConfig options.config workspace.root.dir
  let layers ← selectedLayers options config
  let results ← runLayers workspace config layers options.jobs (← standardProgress)
  if options.command == "baseline" then
    updateBaseline config results
  else
    check config results layers options.useBaseline

/-- Runs the driver, or collects one import group when the driver starts itself as a child. -/
def runDriver (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["collect", requestPath, kindText, module, skippedPath] =>
    let kind ← IO.ofExcept (GroupKind.ofString kindText)
    collectChild requestPath kind module.toName (← readSkipped skippedPath)
    return 0
  | _ => runCommand arguments

end ProsysLintDriver
