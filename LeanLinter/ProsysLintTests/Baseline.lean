import ProsysLintTests.Support

/-! The baseline of reviewed environment exceptions and its comparison with the findings. -/

namespace ProsysLintTests

open System (FilePath)
open Lean ProsysLintDriver

/-- A reviewed baseline entry, as a person writes it. -/
def reviewed : String :=
  r#"{"path": "App/Fixture.lean", "rule": "D1", "subject": "Fixture.api|unreachable", "count": 1, "reason": "spec authors call this function"}"#

/-- A finding in the fixture file. -/
def fixtureFinding (rule subject : String) (line : Nat := 1) : PathFinding :=
  { path := "App/Fixture.lean", finding := { rule, line, subject, message := "message" } }

/-- Writes a baseline with the given entries. -/
def writeEntries (file : System.FilePath) (entries : List String) : IO Unit :=
  IO.FS.writeFile file s!"\{\"entries\": [{", ".intercalate entries}]}"

/-- Lists the differences as (key, expected, found). -/
def differenceRows (differences : Array CountDifference) : Array (FindingKey × Nat × Nat) :=
  differences.map fun difference => (difference.key, difference.expected, difference.found)

-- A finding beyond the baseline count fails, and a baseline entry without a finding is stale.
def baselineRejectsNewAndStaleEntries : IO Unit := do
  let baseline : Std.HashMap FindingKey Nat :=
    ({} : Std.HashMap FindingKey Nat)
    |>.insert ("App/Fixture.lean", "D1", "Fixture.first|unreachable") 1
    |>.insert ("App/Fixture.lean", "E5", "Fixture.range|alias of f") 1
  let findings := #[
    fixtureFinding "D1" "Fixture.first|unreachable" 3,
    fixtureFinding "D1" "Fixture.first|unreachable" 9
  ]
  let (new, stale) := compareBaseline findings baseline
  expectEqual "new" (differenceRows new) #[(("App/Fixture.lean", "D1", "Fixture.first|unreachable"), 1, 2)]
  expectEqual "stale" (differenceRows stale) #[(("App/Fixture.lean", "E5", "Fixture.range|alias of f"), 1, 0)]

-- Two entries for one key, as a merge of two branches leaves them, add up instead of replacing.
def baselineDuplicateEntriesAddUp (directory : FilePath) : IO Unit := do
  let file := directory / "baseline.json"
  writeEntries file [reviewed, reviewed]
  let findings := #[
    fixtureFinding "D1" "Fixture.api|unreachable" 3,
    fixtureFinding "D1" "Fixture.api|unreachable" 9
  ]
  let (new, stale) := compareBaseline findings (← loadBaseline file #[] true)
  expectEqual "differences" (differenceRows (new ++ stale)) #[]

-- A run without the environment layer cannot see environment findings, so their entries stay unused.
def baselineEntriesWaitForTheEnvironmentLayer (directory : FilePath) : IO Unit := do
  let file := directory / "baseline.json"
  writeEntries file [reviewed]
  let (_, withoutEnvironment) := compareBaseline #[] (← loadBaseline file #[] false)
  let (_, withEnvironment) := compareBaseline #[] (← loadBaseline file #[] true)
  expectEqual "without the environment layer" (differenceRows withoutEnvironment) #[]
  expectEqual "with the environment layer" (differenceRows withEnvironment)
    #[(("App/Fixture.lean", "D1", "Fixture.api|unreachable"), 1, 0)]

-- Syntax entries, entries of ignored rules and entries without a string reason break the policy.
def baselineRejectsSyntaxEntriesAndMissingReasons (directory : FilePath) : IO Unit := do
  let file := directory / "baseline.json"
  writeEntries file [
    r#"{"path": "App/Fixture.lean", "rule": "L4", "subject": "Fixture.first|get!", "count": 1}"#,
    r#"{"path": "App/Fixture.lean", "rule": "E5", "subject": "Fixture.alias|alias of f", "count": 1}"#,
    r#"{"path": "App/Fixture.lean", "rule": "D1", "subject": "Fixture.api|unreachable", "count": 1, "reason": null}"#,
    r#"{"path": "App/Fixture.lean", "rule": "D4", "subject": "Fixture.size_nil|rfl theorem", "count": 1, "reason": "kept"}"#
  ]
  let expected :=
    "App/Fixture.lean: L4 [Fixture.first|get!] takes an allow comment on its line, not a baseline entry\n" ++
    "App/Fixture.lean: E5 [Fixture.alias|alias of f] needs a non-empty reason\n" ++
    "App/Fixture.lean: D1 [Fixture.api|unreachable] needs a non-empty reason\n" ++
    "App/Fixture.lean: D4 [Fixture.size_nil|rfl theorem] belongs to a rule that the configuration ignores"
  expectError "policy" expected (loadBaseline file #["D4"] true)

-- Updating the baseline drops fixed entries, keeps reviewed reasons and records no syntax finding.
def baselineUpdateKeepsReasons (directory : FilePath) : IO Unit := do
  let file := directory / "baseline.json"
  let removed := reviewed.replace "Fixture.api" "Fixture.old" |>.replace "spec authors call this function" "removed since"
  writeEntries file [reviewed, removed]
  let written ← writeBaseline file #[
    fixtureFinding "D1" "Fixture.api|unreachable",
    fixtureFinding "E5" "Fixture.alias|alias of f",
    fixtureFinding "E1" "Fixture.new|.error _"
  ]
  let rows := written.map fun entry => (entry.key, entry.count, entry.reason)
  expectEqual "written entries" rows #[
    (("App/Fixture.lean", "D1", "Fixture.api|unreachable"), 1, some "spec authors call this function"),
    (("App/Fixture.lean", "E5", "Fixture.alias|alias of f"), 1, none)
  ]
  let reread ← baselineEntries file
  expectEqual "entries read back" (reread.map fun entry => (entry.key, entry.count, entry.reason)) rows
  expectError "missing reason" "App/Fixture.lean: E5 [Fixture.alias|alias of f] needs a non-empty reason"
    (loadBaseline file #[] true)

/-- The tests of the baseline. -/
def baselineTests : Array TestCase :=
  #[
    { name := "baseline rejects new and stale entries", run := baselineRejectsNewAndStaleEntries },
    { name := "baseline duplicate entries add up", run := withScratch "duplicates" baselineDuplicateEntriesAddUp },
    { name := "baseline entries wait for the environment layer", run := withScratch "layers" baselineEntriesWaitForTheEnvironmentLayer },
    { name := "baseline policy", run := withScratch "policy" baselineRejectsSyntaxEntriesAndMissingReasons },
    { name := "baseline update keeps reasons", run := withScratch "update" baselineUpdateKeepsReasons }
  ]

end ProsysLintTests
