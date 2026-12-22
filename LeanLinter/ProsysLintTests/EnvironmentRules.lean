import ProsysLintTests.SyntaxRules

/-! The whole-program rules over compiled fixture modules. -/

namespace ProsysLintTests

open System (FilePath)
open Lean ProsysLint ProsysLintDriver

-- The environment rules report the dead, copied, renaming and trivial declarations of a program, and
-- a test `main` does not keep production code alive.
def environmentRulesReportWholeProgramSlop (directory : FilePath) : IO Unit := do
  compileModule directory `App.LintFixtureLib <| fixture r#"
namespace Fixture

/-- Joins the labels of the selected nodes with commas. -/
def joinLabels (labels : List String) (selected : String → Bool) : String :=
  ", ".intercalate (labels.filter selected |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty))

/-- Joins the labels of the selected nodes with commas. -/
def joinSelected (labels : List String) (selected : String → Bool) : String :=
  ", ".intercalate (labels.filter selected |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty))

/-- Counts the labels. -/
def labelCount (labels : List String) : Nat := labels.length

/-- Renames `labelCount` without changing it. -/
def countLabels (labels : List String) : Nat := labelCount labels

/-- Restates `labelCount` on the empty list. -/
theorem labelCount_nil : labelCount [] = 0 := rfl

/-- Describes the label count for a test report. -/
def describeLabels (labels : List String) : String :=
  s!"{labels.length} labels"

end Fixture
"#
  compileModule directory `App.LintFixtureMain <| fixture r#"
import App.LintFixtureLib

def main : IO Unit :=
  IO.println (Fixture.joinLabels ["a"] (fun _ => true) ++ toString (Fixture.countLabels []))
"#
  compileModule directory `AppTests.LintFixtureRunner <| fixture r#"
import App.LintFixtureLib

def main : IO Unit :=
  IO.println (Fixture.describeLabels ["a"])
"#
  let findings ← runEnvironmentRules directory {
    executables := #[`App.LintFixtureMain]
    roots := #[]
    modules :=
      scopedModules .production #[`App.LintFixtureLib, `App.LintFixtureMain]
      ++ scopedModules .tests #[`AppTests.LintFixtureRunner]
  }
  expectEqual "findings" findings #[
    ("D1", "Fixture.describeLabels|unreachable"),
    ("D1", "Fixture.joinSelected|unreachable"),
    ("D3", "Fixture.joinLabels|same value as Fixture.joinSelected"),
    ("D3", "Fixture.joinSelected|same value as Fixture.joinLabels"),
    ("D4", "Fixture.labelCount_nil|rfl theorem"),
    ("D5", "Fixture.joinLabels|docstring shared with Fixture.joinSelected"),
    ("D5", "Fixture.joinSelected|docstring shared with Fixture.joinLabels"),
    ("E5", "Fixture.countLabels|alias of Fixture.labelCount")
  ]

-- The production rules skip test modules: a test helper that renames another test helper is no E5.
def environmentRulesFollowTheConfiguredScope (directory : FilePath) : IO Unit := do
  compileModule directory `Helpers <| fixture r#"
namespace Helpers

/-- Counts the labels of a test report. -/
def labelCount (labels : List String) : Nat := labels.length

/-- Counts the labels under the name that older tests use. -/
def countLabels (labels : List String) : Nat := labelCount labels

end Helpers

def main : IO Unit := IO.println (Helpers.countLabels [])
"#
  let request : Request := { executables := #[], roots := #[`Helpers], modules := #[] }
  let asTests ← runEnvironmentRules directory { request with modules := scopedModules .tests #[`Helpers] }
  let asProduction ←
    runEnvironmentRules directory { request with modules := scopedModules .production #[`Helpers] }
  expectEqual "as tests" asTests #[]
  expectEqual "E5 as production"
    (asProduction.contains ("E5", "Helpers.countLabels|alias of Helpers.labelCount")) true

/-- A module that defines one entry point with a private helper that another module copies. -/
def privateDuplicate (entry : String) : String :=
  fixture r#"
namespace Shared

/-- Joins labels with commas for duplicate detection. -/
private def helper (labels : List String) (selected : String → Bool) : String :=
  ", ".intercalate (labels.filter selected |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty))

/-- Uses the private helper so D1 does not trigger. -/
def ENTRY (labels : List String) : String := helper labels (fun _ => true)

end Shared
"# |>.replace "ENTRY" entry

-- D3 and D5 report identically-named private duplicates in the same namespace across two modules.
def environmentRulesReportPrivateDuplicates (directory : FilePath) : IO Unit := do
  compileModule directory `App.DupA (privateDuplicate "runA")
  compileModule directory `App.DupB (privateDuplicate "runB")
  compileModule directory `App.DupMain <| fixture r#"
import App.DupA
import App.DupB

def main : IO Unit := IO.println (Shared.runA ["a"] ++ Shared.runB ["b"])
"#
  let findings ← runEnvironmentRules directory {
    executables := #[`App.DupMain]
    roots := #[]
    modules := scopedModules .production #[`App.DupA, `App.DupB, `App.DupMain]
  }
  let expected := #[
    ("D3", "Shared.helper|same value as Shared.helper (App.DupB)"),
    ("D3", "Shared.helper|same value as Shared.helper (App.DupA)"),
    ("D5", "Shared.helper|docstring shared with Shared.helper (App.DupB)"),
    ("D5", "Shared.helper|docstring shared with Shared.helper (App.DupA)")
  ]
  expectEqual "private duplicates" (expected.filter (!findings.contains ·)) #[]

-- D12 reports structures that extend one in use, copy its fields or share five fields with another,
-- and keeps a base that only its extensions use, small structures, classes and propositions.
def environmentRulesReportRepeatedTypes (directory : FilePath) : IO Unit := do
  compileModule directory `App.Records <| fixture r#"
namespace Records

/-- One reported inconsistency. -/
structure Finding where
  claim : String
  passages : Array String
  explanation : String

/-- The model settings that every request needs. -/
structure Provider where
  model : String
deriving Repr, BEq

/-- A request that inspects a text. -/
structure Inspection extends Provider where
  text : String
  lines : Nat
deriving Repr, BEq

/-- A request that translates a text. -/
structure Translation extends Provider where
  text : String
  lines : Nat

/-- A quoted claim. -/
structure Excerpt where
  claim : String
  passages : Array String

/-- What a report must be able to show. -/
class Reported (α : Type) where
  claim : α → String
  passages : α → Array String
  explanation : α → String

/-- A finding whose parts are present. -/
structure IsComplete (finding : Finding) : Prop where
  claim : finding.claim ≠ ""
  passages : finding.passages ≠ #[]
  explanation : finding.explanation ≠ ""

/-- One finished run. -/
structure Execution where
  model : String
  effort : String
  tokens : Nat
  cost : Nat
  commands : Nat
  batch : String

/-- Counts the findings. -/
def count (findings : Array Finding) : Nat := findings.size

end Records
"#
  compileModule directory `App.Report <| fixture r#"
import App.Records

namespace Report

/-- A finding at a line. -/
structure Alarm extends Records.Finding where
  line : Nat

/-- A finding under another name. -/
private structure Issue where
  claim : String
  passages : List String
  explanation : String

/-- One published run. -/
structure Run where
  name : String
  model : String
  effort : String
  tokens : Nat
  cost : Nat
  commands : Nat

/-- Counts the issues. -/
def count (issues : List Nat) : Nat := issues.length

end Report
"#
  let request : Request := { executables := #[], roots := #[`App.Report], modules := #[] }
  let modules := #[`App.Records, `App.Report]
  let findings ←
    runEnvironmentRules directory { request with modules := scopedModules .production modules }
  expectEqual "D12" (findings.filter (·.1 == "D12")) #[
    ("D12", "Report.Alarm|extends Records.Finding"),
    ("D12", "Report.Issue|repeats the fields of Records.Finding"),
    ("D12", "Report.Run|shares 5 fields with Records.Execution")
  ]
  let asTests ← runEnvironmentRules directory { request with modules := scopedModules .tests modules }
  expectEqual "as tests" asTests #[]

/-- The tests of the environment rules. -/
def environmentRuleTests : Array TestCase :=
  #[
    { name := "environment rules report whole-program slop", run := withScratch "environment" environmentRulesReportWholeProgramSlop },
    { name := "environment rules follow the configured scope", run := withScratch "scoped" environmentRulesFollowTheConfiguredScope },
    { name := "environment rules report private duplicates", run := withScratch "private" environmentRulesReportPrivateDuplicates },
    { name := "environment rules report repeated types", run := withScratch "types" environmentRulesReportRepeatedTypes }
  ]

end ProsysLintTests
