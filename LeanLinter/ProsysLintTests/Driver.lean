import ProsysLintTests.SyntaxRules

/-! The configuration, the module resolution, the module processes and `lake lint` on a package. -/

namespace ProsysLintTests

open Lean ProsysLint ProsysLintDriver
open System (FilePath)

/-- A Lake package whose test executable and fixture library lie outside the package. -/
def downstreamLakefile : String :=
  fixture r#"
name = "app"

[[lean_lib]]
name = "App"
globs = ["App.*"]
leanOptions = {warningAsError = true}

[[lean_lib]]
name = "Echo"
srcDir = "../tests/fixtures"

[[lean_exe]]
name = "app"
root = "Main"

[[lean_exe]]
name = "app-tests"
root = "AppTests"
srcDir = "../tests/fixtures"
"#

/-- The configuration of the downstream repository. -/
def downstreamConfiguration : String :=
  fixture r#"
[python]
tests = ["tests"]

[[lean]]
root = "app"
production = ["App", "Main"]
tests = ["AppTests", "Echo"]
"#

/-- Writes the downstream repository and returns its configuration file. -/
def downstreamRepository (directory : FilePath) : IO FilePath := do
  writeFiles directory [
    ("app/lakefile.toml", downstreamLakefile),
    ("app/App.lean", "import App.Core\n"),
    ("app/App/Core.lean", "def core : Nat := 1\n"),
    ("app/Main.lean", "import App\ndef main : IO Unit := pure ()\n"),
    ("tests/fixtures/Echo.lean", "def echo : Nat := 2\n"),
    ("tests/fixtures/AppTests.lean", "import Echo\ndef main : IO Unit := pure ()\n"),
    ("prosys-lint.toml", downstreamConfiguration)
  ]
  return directory / "prosys-lint.toml"

-- A misspelled scope stops the check instead of linting nothing.
def configurationRejectsUnknownKeys (directory : FilePath) : IO Unit := do
  let configuration ← downstreamRepository directory
  IO.FS.writeFile configuration (downstreamConfiguration.replace "production" "prodution")
  expectError "unknown key" "[[lean]] entry 1 has unknown keys: prodution"
    (loadPackageConfig configuration (directory / "app"))

-- `baseline` on a package whose configuration turns the environment layer off fails, instead of
-- writing an empty baseline over the reviewed entries.
def baselineNeedsTheEnvironmentLayer (directory : FilePath) : IO Unit := do
  let configuration := directory / "prosys-lint.toml"
  IO.FS.writeFile configuration "[[lean]]\nroot = \".\"\nproduction = [\"App\"]\nenvironment = false\n"
  let config ← loadPackageConfig configuration directory
  expectError "baseline" "`baseline` needs the environment layer"
    (selectedLayers { command := "baseline", jobs := 1 } config)

-- A downstream package resolves libraries, executable roots and sources outside the package, and
-- only its production executable seeds reachability.
def packageModulesResolveDownstreamLayout (directory : FilePath) : IO Unit := do
  let configuration ← downstreamRepository directory
  let workspace ← loadLakeWorkspace (directory / "app")
  let config ← loadPackageConfig configuration (directory / "app")
  let modules ← packageModules workspace.root config
  let rows := modules.modules.map fun module =>
    (module.name, module.scope.name, relativePath module.source config.repository)
  expectEqual "modules" rows #[
    (`App, "production", "app/App.lean"),
    (`App.Core, "production", "app/App/Core.lean"),
    (`AppTests, "tests", "tests/fixtures/AppTests.lean"),
    (`Echo, "tests", "tests/fixtures/Echo.lean"),
    (`Main, "production", "app/Main.lean")
  ]
  expectEqual "targets" modules.targets #["App", "+Main", "+AppTests", "Echo"]
  expectEqual "library roots" modules.libraryRoots #[`App, `Echo]
  expectEqual "executables" modules.executables #[`Main]

-- L9 reports a production executable without warnings as errors, and an allow comment exempts it.
def strictTargetsRequireWarningsAsErrors (directory : FilePath) : IO Unit := do
  let configuration ← downstreamRepository directory
  let workspace ← loadLakeWorkspace (directory / "app")
  let config ← loadPackageConfig configuration (directory / "app")
  let modules ← packageModules workspace.root config
  let findings ← strictTargetFindings workspace.root config modules
  expectEqual "findings" (findings.map fun located => (located.path, located.finding.line, located.finding.subject))
    #[("app/lakefile.toml", 13, "app|warningAsError")]
  let lakefile := directory / "app" / "lakefile.toml"
  let exempted :=
    downstreamLakefile.replace "name = \"app\"\nroot"
      "name = \"app\" # prosys-lint: allow L9 the CLI prints warnings\nroot"
  IO.FS.writeFile lakefile exempted
  expectEqual "exempted" (← strictTargetFindings workspace.root config modules).size 0

/-- Writes the completion record of a module for a source. -/
def writeCompletion (output : FilePath) (module : Name) (source : String) : IO Unit := do
  let completion : Completion := { build := "1-1", source := hexDigits (fnv1a source.toUTF8), findings := #[] }
  IO.FS.createDirAll (output / module.toString)
  IO.FS.writeFile (output / module.toString / "done.json") (toJson completion).compress

-- A module whose completion record belongs to another source stops the check instead of passing it.
def missingModuleFindingsStopTheCheck (directory : FilePath) : IO Unit := do
  writeFiles directory [("App.lean", "import App.Core\n"), ("App/Core.lean", "def core : Nat := 1\n")]
  let output := directory / ".lake" / "build" / "prosys-lint"
  writeCompletion output `App "import App.Core\n"
  writeCompletion output `App.Core "import App.Core\n"
  let modules : Array LintedModule := #[
    { name := `App, scope := .production, source := directory / "App.lean", trace := "", setup := "" },
    { name := `App.Core, scope := .production, source := directory / "App/Core.lean", trace := "", setup := "" }
  ]
  let (findings, missing) ← syntaxFindings directory output modules
  expectEqual "findings" findings.size 0
  expectEqual "missing" missing #[`App.Core]

/-- Writes the setups, traces and plugin library that Lake leaves for the linted modules. -/
def writeBuildOutputs (root : FilePath) (inputHashes : Array (Name × String)) (pluginHash : String)
    (scope : Scope) : IO (Array LintedModule × FilePath) := do
  let build := root / ".lake" / "build"
  let plugin := build / "lib" / "libprosys_x2dlint_ProsysLint.so"
  IO.FS.createDirAll (build / "lib")
  IO.FS.writeFile plugin ""
  IO.FS.writeFile (plugin.addExtension "hash") pluginHash
  let mut modules := #[]
  for (module, inputHash) in inputHashes do
    let relative := module.toString.replace "." "/"
    let setup := build / "ir" / s!"{relative}.setup.json"
    let trace := build / "lib" / "lean" / s!"{relative}.trace"
    writeFiles root [
      (s!".lake/build/ir/{relative}.setup.json", s!"\{\"name\": \"{module}\", \"plugins\": []}"),
      (s!".lake/build/lib/lean/{relative}.trace", s!"\{\"depHash\": \"{inputHash}\"}")
    ]
    modules := modules.push { name := module, scope, source := root / s!"{relative}.lean", trace, setup }
  return (modules, plugin)

/-- Returns the modules and scopes that the fake `lean` elaborated since the last call, after checking
that every recorded setup loads only the plugin library. -/
def elaboratedModules (root plugin : FilePath) : IO (Array (String × String)) := do
  let calls := root / "calls"
  unless ← calls.pathExists do
    return #[]
  let lines := (← IO.FS.readFile calls).splitOn "\n" |>.filter (!·.isEmpty)
  IO.FS.removeFile calls
  let mut recorded := #[]
  for line in lines do
    match ← IO.ofExcept (Json.parse line >>= fromJson? (α := Array Json)) with
    | #[.str name, .str scope, plugins] =>
      expectEqual "plugins" plugins.compress (Json.arr #[Json.mkObj [("path", toJson plugin.toString)]]).compress
      recorded := recorded.push (name, scope)
    | _ => failTest s!"the fake lean recorded an unexpected call: {line}"
  return recorded.qsort pairBefore

/-- The test executable in its role as a fake `lean`. -/
def fakeLeanProcess : IO IO.Process.SpawnArgs := do
  return { cmd := (← IO.appPath).toString, args := #["fake-lean"] }

/-- A progress output that collects its lines in memory. -/
def captureProgress : IO (IO.Ref IO.FS.Stream.Buffer × ProgressOutput) := do
  let buffer ← IO.mkRef {}
  return (buffer, { stream := IO.FS.Stream.ofBuffer buffer, interactive := false })

/-- Returns the text that a captured progress output received. -/
def capturedText (buffer : IO.Ref IO.FS.Stream.Buffer) : IO String := do
  return (String.fromUTF8? (← buffer.get).data).getD ""

-- The lint pass elaborates a module again only when its build inputs, the plugin or its scope changed.
def elaborationRerunsOnlyChangedModules (directory : FilePath) : IO Unit := do
  let output := directory / ".lake" / "build" / "prosys-lint"
  let runs : Array (Array (Name × String) × String × Scope × Array String) := #[
    (#[(`App, "a1"), (`App.Core, "b1")], "p1", .production, #["App", "App.Core"]),
    (#[(`App, "a1"), (`App.Core, "b1")], "p1", .production, #[]),
    (#[(`App, "a1"), (`App.Core, "b2")], "p1", .production, #["App.Core"]),
    (#[(`App, "a1"), (`App.Core, "b2")], "p2", .production, #["App", "App.Core"]),
    (#[(`App, "a1"), (`App.Core, "b2")], "p2", .tests, #["App", "App.Core"])
  ]
  for (inputHashes, pluginHash, scope, expected) in runs do
    let (modules, plugin) ← writeBuildOutputs directory inputHashes pluginHash scope
    let (_, progress) ← captureProgress
    elaborateStaleModules (← fakeLeanProcess) directory output modules plugin 2 progress
    expectEqual s!"elaborated with {pluginHash} in {scope.name}" (← elaboratedModules directory plugin)
      (expected.map (·, scope.name))

-- A module whose elaboration fails fails the check, and the next run elaborates it again.
def failedElaborationRunsAgain (directory : FilePath) : IO Unit := do
  let output := directory / ".lake" / "build" / "prosys-lint"
  let (modules, plugin) ← writeBuildOutputs directory #[(`App, "a1"), (`App.Core, "b1")] "p1" .production
  IO.FS.writeFile (directory / "fail") "App.Core\n"
  let (buffer, progress) ← captureProgress
  expectError "failed elaboration" "failed to elaborate 1 modules: App.Core"
    (elaborateStaleModules (← fakeLeanProcess) directory output modules plugin 2 progress)
  expectEqual "failure output" ((← capturedText buffer).contains "error: App.Core failed to elaborate") true
  expectEqual "first run" (← elaboratedModules directory plugin) #[("App", "production"), ("App.Core", "production")]
  IO.FS.removeFile (directory / "fail")
  let (_, progress) ← captureProgress
  elaborateStaleModules (← fakeLeanProcess) directory output modules plugin 2 progress
  expectEqual "second run" (← elaboratedModules directory plugin) #[("App.Core", "production")]

/-- The modules that the Batteries tests check. -/
def batteriesModules : Array Name :=
  #[`App, `App.Deep.Unimported, `App.ToolMain]

/-- The test executable in its role as a fake `runLinter` that waits for all checks to start. -/
def fakeRunLinterProcess (directory : FilePath) (failure : String) : IO IO.Process.SpawnArgs := do
  return {
    cmd := (← IO.appPath).toString
    args := #["fake-run-linter"]
    env := #[
      ("PROSYS_LINT_TEST_DIR", some directory.toString),
      ("PROSYS_LINT_TEST_COUNT", some (toString batteriesModules.size)),
      ("PROSYS_LINT_TEST_FAILURE", some failure)
    ]
  }

-- All module checks run at the same time, each prints one progress line, and the summary counts them.
def batteriesRunsModulesTogether (directory : FilePath) : IO Unit := do
  let (buffer, progress) ← captureProgress
  let failed ← runBatteries (← fakeRunLinterProcess directory "") directory batteriesModules 3 progress
  expectEqual "failed" failed #[]
  let lines := (← capturedText buffer).splitOn "\n" |>.filter (!·.isEmpty)
  expectEqual "progress lines" (lines.map (·.take 10 |>.toString) |>.dropLast)
    ["[1/3] ok A", "[2/3] ok A", "[3/3] ok A"]
  expectEqual "summary" ((lines.getLast?.getD "").startsWith s!"batteries: 3 modules of {directory} passed in ") true

-- A failing module fails the layer and shows its linter output, while the other modules finish.
def batteriesReportsModuleFailure (directory : FilePath) : IO Unit := do
  let (buffer, progress) ← captureProgress
  let runLinter ← fakeRunLinterProcess directory "App.Deep.Unimported"
  let failed ← runBatteries runLinter directory batteriesModules 3 progress
  expectEqual "failed" failed #["App.Deep.Unimported"]
  let lines := (← capturedText buffer).splitOn "\n" |>.filter (!·.isEmpty) |>.toArray
  let some index := lines.findIdx? (·.contains "FAILED App.Deep.Unimported")
    | failTest s!"no failure line in {lines}"
  expectEqual "failure output" (lines.extract (index + 1) (index + 3)) #[
    "Running linter on specified modules: [App.Deep.Unimported]",
    "-- Found 1 error in App.Deep.Unimported:"
  ]
  expectEqual "passing output hidden" (lines.any (·.contains "Linting passed")) false
  expectEqual "summary" ((lines.back?.getD "").startsWith "batteries: 1 of 3 modules of ") true

/-- A package whose default targets are a library with an unimported deep module and an executable. -/
def defaultTargetPackage (configuration : String) : List (String × String) :=
  let lakefile :=
    if configuration == "toml" then
      ("lakefile.toml", fixture r#"
name = "lint-fixture"
defaultTargets = ["Example", "example-cli"]

[[lean_lib]]
name = "Example"
globs = ["Example.*"]

[[lean_exe]]
name = "example-cli"
root = "Example.Cli"
"#)
    else
      ("lakefile.lean", fixture r#"
import Lake
open Lake DSL

package «lint-fixture»

@[default_target]
lean_lib Example where
  globs := #[.andSubmodules `Example]

@[default_target]
lean_exe «example-cli» where
  root := `Example.Cli
"#)
  [lakefile, ("Example.lean", ""), ("Example/Root.lean", ""), ("Example/Deep/Unimported.lean", ""),
    ("Example/Cli.lean", "")]

-- The Batteries layer checks every module of the default targets once, in either configuration.
def defaultModulesFollowLakeTargets (directory : FilePath) : IO Unit := do
  for configuration in ["toml", "lean"] do
    let package := directory / configuration
    writeFiles package (defaultTargetPackage configuration)
    let workspace ← loadLakeWorkspace package
    let modules ← defaultModules workspace.root
    expectEqual s!"modules of the {configuration} package" (modules.qsort (·.toString < ·.toString))
      #[`Example, `Example.Cli, `Example.Deep.Unimported, `Example.Root]

/-- The source of a consumer module with a panicking read and an unreachable definition. -/
def consumerCore : String :=
  fixture r#"
namespace Consumer

/-- Returns the first item, which every caller passes. -/
def first (items : Array Nat) : Nat := items[0]!

/-- Formats an item for a report that no command prints. -/
def describe (item : Nat) : String := s!"item {item}"

end Consumer
"#

/-- Writes a repository with one Lake package that requires prosys-lint and runs it in `lake lint`. -/
def consumerRepository (directory root : FilePath) : IO Unit := do
  let lakefile := fixture r#"
name = "consumer"
defaultTargets = ["Consumer", "consumer"]
lintDriver = "«prosys-lint»/«prosys-lint»"

[[require]]
name = "batteries"
path = "BATTERIES"

[[require]]
name = "prosys-lint"
path = "ROOT"

[[lean_lib]]
name = "Consumer"
globs = ["Consumer.*"]
leanOptions = {warningAsError = true}

[[lean_exe]]
name = "consumer"
root = "Main"
leanOptions = {warningAsError = true}
"#
  writeFiles directory [
    ("lakefile.toml",
      lakefile.replace "BATTERIES" (root / ".lake" / "packages" / "batteries").toString
      |>.replace "ROOT" root.toString),
    ("lean-toolchain", ← IO.FS.readFile (root / "lean-toolchain")),
    ("Consumer.lean", "import Consumer.Core\n"),
    ("Consumer/Core.lean", consumerCore),
    ("Main.lean", "import Consumer\n\ndef main : IO Unit := IO.println (Consumer.first #[1])\n"),
    ("prosys-lint.toml", "[[lean]]\nroot = \".\"\nproduction = [\"Consumer\", \"Main\"]\nbatteries = false\n")
  ]

/-- Drops the subject and message of a report line, keeping `path:line: rule`. -/
def reportLocation (line : String) : String :=
  (line.splitOn " [").headD ""

/-- Runs `lake lint` in a directory and returns its exit code and its report lines. -/
def lakeLint (directory : FilePath) (arguments : Array String) : IO (UInt32 × Array String) := do
  let result ← IO.Process.output { cmd := ← lakeTool "LAKE", args := #["lint"] ++ arguments, cwd := directory }
  let lines := result.stdout.splitOn "\n" |>.filter (!·.isEmpty) |>.toArray
  return (result.exitCode, lines)

-- A package that requires prosys-lint gets its syntax and environment findings from `lake lint`,
-- and passes once it marks a reviewed exception and records the dead declaration with a reason.
def lakeLintChecksADownstreamPackage (directory : FilePath) : IO Unit := do
  consumerRepository directory (← IO.currentDir)
  let (exitCode, lines) ← lakeLint directory #[]
  expectEqual "first exit code" exitCode 1
  expectEqual "findings" (lines.filter (·.startsWith "Consumer/") |>.map reportLocation)
    #["Consumer/Core.lean:4: L4", "Consumer/Core.lean:6: D1"]
  IO.FS.writeFile (directory / "Consumer" / "Core.lean") <|
    consumerCore.replace "items[0]!" "items[0]! -- prosys-lint: allow L4 every caller passes a nonempty array"
  let (baselineExit, _) ← lakeLint directory #["--", "baseline"]
  expectEqual "baseline exit code without a reason" baselineExit 1
  let baseline := directory / "prosys-lint-baseline.json"
  let entries ← baselineEntries baseline
  expectEqual "recorded" (entries.map (·.key)) #[("Consumer/Core.lean", "D1", "Consumer.describe|unreachable")]
  IO.FS.writeFile baseline <|
    (← IO.FS.readFile baseline).replace "\"count\": 1" "\"count\": 1,\n      \"reason\": \"the next release prints item reports\""
  let (finalExit, finalLines) ← lakeLint directory #[]
  expectEqual "final exit code" finalExit 0
  expectEqual "final line" finalLines.back? (some "prosys-lint: 1 findings, all listed in the baseline.")

/-- The tests of the driver. -/
def driverTests : Array TestCase :=
  #[
    { name := "configuration rejects unknown keys", run := withScratch "keys" configurationRejectsUnknownKeys },
    { name := "baseline needs the environment layer", run := withScratch "baseline-layer" baselineNeedsTheEnvironmentLayer },
    { name := "package modules resolve a downstream layout", run := withScratch "layout" packageModulesResolveDownstreamLayout },
    { name := "strict targets require warnings as errors", run := withScratch "strict" strictTargetsRequireWarningsAsErrors },
    { name := "missing module findings stop the check", run := withScratch "missing" missingModuleFindingsStopTheCheck },
    { name := "elaboration reruns only changed modules", run := withScratch "reruns" elaborationRerunsOnlyChangedModules },
    { name := "failed elaboration runs again", run := withScratch "failed" failedElaborationRunsAgain },
    { name := "batteries runs modules together", run := withScratch "batteries" batteriesRunsModulesTogether },
    { name := "batteries reports a module failure", run := withScratch "batteries-failure" batteriesReportsModuleFailure },
    { name := "default modules follow the Lake targets", run := withScratch "defaults" defaultModulesFollowLakeTargets },
    { name := "lake lint checks a downstream package", run := withScratch "consumer" lakeLintChecksADownstreamPackage }
  ]

end ProsysLintTests
