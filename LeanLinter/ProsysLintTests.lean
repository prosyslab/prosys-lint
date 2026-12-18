import ProsysLintTests.Baseline
import ProsysLintTests.Driver
import ProsysLintTests.EnvironmentRules
import ProsysLintTests.Fakes
import ProsysLintTests.CollectionRules

/-! The tests of the Lean linter, which `lake test` runs. -/

open ProsysLintTests

/-- Every test of the Lean linter. -/
def allTests : Array TestCase :=
  syntaxRuleTests ++ collectionRuleTests ++ environmentRuleTests ++ driverTests ++ baselineTests

/-- Runs one test and reports whether it passed. -/
def runTest (test : TestCase) : IO Bool := do
  let start ← IO.monoMsNow
  match ← test.run.toBaseIO with
  | .ok () =>
    IO.println s!"ok {test.name} ({(← IO.monoMsNow) - start} ms)"
    return true
  | .error error =>
    IO.println s!"FAILED {test.name}: {error}"
    return false

/-- Selects a test whose name contains one of the filters, or every test without filters. -/
def selectedBy (filters : List String) (test : TestCase) : Bool :=
  filters.isEmpty || filters.any (test.name.contains ·)

/-- Runs the tests whose names contain one of the arguments, or every test without arguments. -/
def runTests (filters : List String) : IO UInt32 := do
  let selected := allTests.filter (selectedBy filters)
  let mut failed := 0
  for test in selected do
    unless ← runTest test do
      failed := failed + 1
  IO.println s!"{selected.size - failed} of {selected.size} tests passed"
  return if failed == 0 then 0 else 1

/-- Runs the tests, or acts as the fake `lean` or `runLinter` that the tests start. -/
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | "fake-lean" :: rest => fakeLean rest
  | "fake-run-linter" :: rest => fakeRunLinter rest
  | filters => runTests filters
