import Lean.Linter.Basic
import Lean.Parser.Module
import ProsysLint.SyntaxRules
import ProsysLint.CollectionRules

/-! The command linter that applies the syntax rules and writes their findings for each module. -/

namespace ProsysLint

open Lean Elab Command

/-- A syntax rule with the scopes where it applies. -/
structure SyntaxRule where
  /-- The module scopes that the rule checks. -/
  scopes : Array Scope
  /-- The check over one command. -/
  check : CommandView → Array Finding

/-- The syntax rules of the lint catalog. -/
def syntaxRules : Array SyntaxRule :=
  #[
    { scopes := Scope.all, check := partialDefinitions },
    { scopes := Scope.all, check := nestedMatchesAndFunctions },
    { scopes := #[.production], check := panicOperations },
    { scopes := #[.tests], check := systemTemporaryDirectories },
    { scopes := Scope.all, check := identityFunctions },
    { scopes := #[.production], check := discardedExceptErrors },
    { scopes := #[.production], check := tryBlocks },
    { scopes := #[.tests], check := diagnosticFreeFailures },
    { scopes := #[.tests], check := vacuousAllAssertions },
    { scopes := #[.production], check := underscoreParameters }
  ]

/-- Identifies the compile process, which names the directory of its command files. -/
-- Files that an earlier build of the module wrote therefore cannot mix with the current findings.
initialize buildIdentifier : String ← do
  return s!"{← IO.Process.getPID}-{← IO.monoNanosNow}"

/-- Monotonic counter distinguishing commands that share a byte offset (such as synthetic commands). -/
initialize commandSequence : IO.Ref Nat ← IO.mkRef 0

/-- Returns the directory that holds the findings files of a module. -/
def moduleDirectory (module : Name) : IO System.FilePath := do
  let some root ← IO.getEnv "PROSYS_LINT_OUTPUT"
    | throw <| IO.userError "prosys-lint: PROSYS_LINT_OUTPUT names no findings directory"
  return System.FilePath.mk root / module.toString

/-- Writes the findings of one command below the directory of the current build. -/
def writeCommandFindings (module : Name) (offset : Nat) (findings : Array Finding) : IO Unit := do
  let directory := (← moduleDirectory module) / buildIdentifier
  IO.FS.createDirAll directory
  let sequence ← commandSequence.modifyGet fun current => (current, current + 1)
  IO.FS.writeFile (directory / s!"{offset}-{sequence}.json") (toJson findings).compress

/-- Atomically writes the completion record, then removes command directories of earlier builds. -/
def writeCompletion (module : Name) (source : String) (findings : Array Finding) : IO Unit := do
  let directory ← moduleDirectory module
  IO.FS.createDirAll directory
  let completion : Completion :=
    { build := buildIdentifier, source := hexDigits (fnv1a source.toUTF8), findings }
  let tempFile := directory / s!"done.{buildIdentifier}.tmp"
  IO.FS.writeFile tempFile (toJson completion).compress
  IO.FS.rename tempFile (directory / "done.json")
  for entry in ← directory.readDir do
    if entry.fileName != buildIdentifier && (← entry.path.isDir) then
      IO.FS.removeDirAll entry.path

/-- Strips a leading `_root_` component from a declaration identifier if present. -/
def qualifyDeclarationName (currNamespace declName : Name) : Name :=
  match declName.components with
  | `_root_ :: rest => rest.foldl (· ++ ·) .anonymous
  | _ => currNamespace ++ declName

/-- Returns the declaration name of a single declaration command, qualified by the namespace. -/
def declarationName? (stx : Syntax) : CommandElabM (Option Name) := do
  match descendants stx |>.find? (·.isOfKind ``Lean.Parser.Command.declId) with
  | some declId => return some (qualifyDeclarationName (← getCurrNamespace) declId[0].getId)
  | none => return none

/-- Returns the declaration name or the command label that identifies a command in finding subjects. -/
def commandContext (stx : Syntax) (source : String) : CommandElabM String := do
  if let some name ← declarationName? stx then
    return name.toString
  return commandLabel source stx

/-- Applies the syntax rules of the module scope to one declaration or command unit. -/
private def checkUnit (stx : Syntax) (scope : Scope) (fileMap : FileMap) (resolved : Array Resolved)
    (trees : PersistentArray InfoTree)
    : CommandElabM (Array Finding) := do
  let nodes := descendants stx
  let view : CommandView :=
    {
      stx
      nodes
      fileMap
      scope
      context := ← commandContext stx fileMap.source
      resolved := excludeQuotedNames nodes resolved
    }
  let findings := syntaxRules.filter (·.scopes.contains scope) |>.flatMap (·.check view)
  return findings ++ if scope == .production then collectionFindings stx fileMap view.context trees else #[]

/-- Applies the syntax rules of the module scope to one command, splitting `mutual` members. -/
def commandFindings (stx : Syntax) (scope : Scope) : CommandElabM (Array Finding) := do
  let fileMap ← getFileMap
  let trees ← getInfoTrees
  let resolved := resolvedConstants trees
  if stx.isOfKind ``Lean.Parser.Command.mutual then
    let mut all := #[]
    for member in stx[1].getArgs do
      all := all ++ (← checkUnit member scope fileMap resolved trees)
    return all
  checkUnit stx scope fileMap resolved trees

/-- Applies rule L2 to the module header. -/
def headerFindings (scope : Scope) : CommandElabM (Array Finding) := do
  let fileMap ← getFileMap
  let input := Parser.mkInputContext fileMap.source (← getFileName)
  let (header, _, _) ← Parser.parseHeader input
  return importAll fileMap scope "header" header

/-- Returns the scope that the driver assigned to the module, unless the editor runs the plugin. -/
def lintedScope? : CommandElabM (Option Scope) := do
  -- The editor checks each change from the edit point on, so its findings of one file would replace
  -- the complete findings of the build.
  if Elab.inServer.get (← getOptions) then
    return none
  -- Only the driver loads the plugin, and it names the scope of every module that it elaborates.
  let some name ← IO.getEnv "PROSYS_LINT_SCOPE" | return none
  let some scope := Scope.ofString? name
    | throwError "prosys-lint: PROSYS_LINT_SCOPE names the unknown scope `{name}`"
  return some scope

/-- Writes the findings of one command. -/
def lintCommand (stx : Syntax) : CommandElabM Unit := do
  let some scope ← lintedScope? | return
  if stx.isOfKind ``Lean.Parser.Command.eoi then
    return
  let module ← getMainModule
  let offset := (stx.getPos?.getD default).byteIdx
  let findings ← commandFindings stx scope
  unless findings.isEmpty do
    writeCommandFindings module offset findings

/-- Writes the module-level findings and the completion record at the end of the input. -/
def lintModule (commands : Array Syntax) : CommandElabM Unit := do
  let some scope ← lintedScope? | return
  let fileMap ← getFileMap
  let tests := if scope == .tests then uncommentedTests fileMap commands else #[]
  writeCompletion (← getMainModule) fileMap.source ((← headerFindings scope) ++ tests)

/-- The module linter that writes the module-level findings and the completion record. -/
def moduleLinter : ModuleLinter where
  run := lintModule
  name := `ProsysLint.moduleLinter

/-- The command linter that checks the syntax rules of the lint catalog. -/
def commandLinter : Linter where
  -- The rules check a command without its `set_option ... in` and `open ... in` prefixes.
  run := fun stx => lintCommand (withoutInPrefixes stx)
  name := `ProsysLint.commandLinter

initialize addLinter commandLinter

initialize addModuleLinter moduleLinter

end ProsysLint
