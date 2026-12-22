import Lake.CLI.Main
-- Registers the builtin elaborators of `lakefile.lean`, as Lake's own `main` does.
import Lake.DSL
import ProsysLintDriver.Config

/-!
Resolves the configured module roots with the Lake workspace, checks rule L9 on the targets, and
builds what the layers need.
-/

namespace ProsysLintDriver

open Lean ProsysLint
open System (FilePath)

/-- Loads the Lake workspace of a directory; `lake lint` runs the driver in the package directory. -/
def loadLakeWorkspace (directory : FilePath) : IO Lake.Workspace := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← Lake.findInstall?
  let options := { rootDir := directory, elanInstall?, leanInstall?, lakeInstall? }
  let config ← Lake.MonadError.runEIO <| Lake.mkLoadConfig options
  let some workspace ← (Lake.loadWorkspace config).toBaseIO
    | throw <| IO.userError s!"cannot load the Lake workspace of {directory}"
  return workspace

/-- A module that the configuration assigns to a scope. -/
structure LintedModule where
  /-- The module name. -/
  name : Name
  /-- The scope of the module. -/
  scope : Scope
  /-- The real path of the module source, which may lie outside the package directory. -/
  source : FilePath
  /-- The trace that Lake writes with Lake's input hash `depHash` of the module. -/
  trace : FilePath
  /-- The setup that Lake compiles the module with. -/
  setup : FilePath
deriving Inhabited

/-- The linted modules of the package and the Lake targets and roots that the layers use. -/
structure PackageModules where
  /-- The linted modules, sorted by name. -/
  modules : Array LintedModule
  /-- The Lake targets that build every linted module. -/
  targets : Array String
  /-- The root modules of the linted libraries. -/
  libraryRoots : Array Name
  /-- The root modules of the executables whose root module has the production scope. -/
  executables : Array Name

/-- Returns the modules, the Lake target and the library roots of one configured module root. -/
def resolveRoot (package : Lake.Package) (name : Name)
    : IO (Array Lake.Module × String × Array Name) := do
  if let some library := package.findLeanLib? name then
    return (← library.getModuleArray, name.toString (escape := false), library.config.roots)
  match package.leanExes.find? (·.config.root == name) with
  | some executable => return (#[executable.root], s!"+{name}", #[])
  | none => configError s!"{package.configFile} declares no library or executable root module {name}"

/-- Records the module of a configured root, which must have a source and no other scope. -/
def addModule (scope : Scope) (modules : Std.HashMap Name LintedModule) (module : Lake.Module)
    : IO (Std.HashMap Name LintedModule) := do
  unless ← module.leanFile.pathExists do
    configError s!"module {module.name} has no source file {module.leanFile}"
  if modules.contains module.name then
    configError s!"module {module.name} belongs to two lint scopes"
  let linted : LintedModule :=
    {
      name := module.name
      scope
      source := ← IO.FS.realPath module.leanFile
      trace := module.traceFile
      setup := module.setupFile
    }
  return modules.insert module.name linted

/-- Returns the root module of an executable whose root module has the production scope. -/
def productionRoot? (modules : Std.HashMap Name LintedModule) (executable : Lake.LeanExe)
    : Option Name := do
  let root ← modules[executable.config.root]?
  guard (root.scope == .production)
  return root.name

/-- Resolves the configured module roots of the package. -/
def packageModules (package : Lake.Package) (config : PackageConfig) : IO PackageModules := do
  let mut modules : Std.HashMap Name LintedModule := {}
  let mut targets := #[]
  let mut libraryRoots := #[]
  for (scope, names) in config.scopes do
    for name in names do
      let (found, target, roots) ← resolveRoot package name
      modules ← found.foldlM (addModule scope) modules
      targets := targets.push target
      libraryRoots := libraryRoots ++ roots
  return {
    modules := modules.values.toArray.qsort (·.name.toString < ·.name.toString)
    targets
    libraryRoots
    executables := package.leanExes.filterMap (productionRoot? modules)
  }

/-- Reports whether the effective Lean options turn compiler warnings into errors. -/
def warningsAreErrors (options : LeanOptions) : Bool :=
  match options.values.find? `warningAsError with
  | some (.ofBool true) => true
  | _ => false

/-- Returns the line of `name = "<name>"` in a `[[<kind>]]` table of a `lakefile.toml`. -/
def tomlTargetLine (text : String) (table : Lake.Toml.Table) (kind name : String) : Option Nat := do
  let .array _ entries ← table.find? (.mkSimple kind) | none
  let fileMap := FileMap.ofString text
  entries.findSome? fun entry => do
    let .table _ target := entry | none
    let .string reference value ← target.find? `name | none
    guard (value == name)
    return (fileMap.toPosition (← reference.getPos?)).line

/-- Reports whether a line of a `lakefile.lean` declares the target, as `lean_lib Name where`. -/
def declaresTarget (kind name line : String) : Bool :=
  let words := line.splitToList Char.isWhitespace |>.filter (!·.isEmpty)
  (words.zip (words.drop 1)).contains (kind, name) || (words.zip (words.drop 1)).contains (kind, s!"«{name}»")

/-- Returns the line that declares a target in the package configuration. -/
def targetLine (configFile : FilePath) (kind name : String) : IO Nat := do
  let found ←
    if configFile.extension == some "toml" then
      let (text, table) ← readToml configFile
      pure (tomlTargetLine text table kind name)
    else
      let lines := sourceLines (← IO.FS.readFile configFile)
      pure ((lines.findIdx? (declaresTarget kind name)).map (· + 1))
  let some line := found | configError s!"{configFile} declares no {kind} {name}"
  return line

/-- The comment syntax of a Lake configuration file. -/
def configComments (configFile : FilePath) : CommentSyntax :=
  if configFile.extension == some "toml" then hashComments else leanComments

/-- The scopes whose targets must compile with warnings as errors (rule L9). -/
def strictScopes : Array Scope :=
  #[.production, .proofs]

/-- L9: reports production and proof targets that do not compile with warnings as errors. -/
def strictTargetFindings (package : Lake.Package) (config : PackageConfig)
    (modules : PackageModules) : IO (Array PathFinding) := do
  let strictNames := config.scopes.filter (strictScopes.contains ·.1) |>.flatMap (·.2)
  let libraries :=
    package.leanLibs.filter (strictNames.contains ·.name)
    |>.map fun library => ("lean_lib", library.name, library.leanOptions)
  let strictModules := modules.modules.filter (strictScopes.contains ·.scope) |>.map (·.name)
  let executables :=
    package.leanExes.filter (strictModules.contains ·.config.root)
    |>.map fun executable => ("lean_exe", executable.name, executable.root.leanOptions)
  let lines := sourceLines (← IO.FS.readFile package.configFile)
  let mut findings := #[]
  for (kind, name, options) in libraries ++ executables do
    if warningsAreErrors options then
      continue
    let line ← targetLine package.configFile kind (name.toString (escape := false))
    if (configComments package.configFile).allows (lineText lines line) "L9" then
      continue
    findings := findings.push {
      path := relativePath package.configFile config.repository
      finding :=
        {
          rule := "L9"
          line
          subject := s!"{name}|warningAsError"
          message := "Set `leanOptions = {warningAsError = true}` so that compiler warnings fail the build."
        }
    }
  return findings

/-- Returns a tool that `lake lint` names in the environment of its driver, such as `LAKE`. -/
def lakeTool (name : String) : IO String := do
  let some path ← IO.getEnv name
    | throw <| IO.userError s!"{name} is not set; run prosys-lint through `lake lint`"
  return path

/-- Runs Lake in the package and returns its standard output, or stops on a failure. -/
def runLake (workspace : Lake.Workspace) (arguments : Array String) : IO String := do
  let result ←
    IO.Process.output { cmd := ← lakeTool "LAKE", args := arguments, cwd := workspace.root.dir }
  if result.exitCode != 0 then
    throw <| IO.userError <|
      s!"`lake {" ".intercalate arguments.toList}` failed in {workspace.root.dir} with exit code " ++
        s!"{result.exitCode}:\n{result.stdout}{result.stderr}"
  return result.stdout

/-- Builds targets with `lake query` and returns their output files in order. -/
def queryTargets (workspace : Lake.Workspace) (targets : Array String) : IO (Array FilePath) := do
  let paths := (← runLake workspace (#["query"] ++ targets)).splitOn "\n" |>.filter (!·.isEmpty)
  unless paths.length == targets.size do
    throw <| IO.userError s!"`lake query {targets}` printed {paths.length} paths"
  return paths.toArray.map FilePath.mk

/-- Returns the modules of the default targets, which Batteries' linters check. -/
def defaultModules (package : Lake.Package) : IO (Array Name) := do
  let mut modules := #[]
  for target in package.defaultTargets do
    if let some library := package.findLeanLib? target then
      modules := modules ++ (← library.getModuleArray).map (·.name)
    else if let some executable := package.findLeanExe? target then
      modules := modules.push executable.config.root
  return modules.toList.eraseDups.toArray

end ProsysLintDriver
