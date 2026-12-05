import ProsysLintTests.Support

/-! The syntax rules of the plugin, their scopes and their allow comments. -/

namespace ProsysLintTests

open System (FilePath)
open Lean ProsysLint

/-- Drops the line break after the opening quote of a fixture, so that line 1 is its first line. -/
def fixture (text : String) : String :=
  if text.startsWith "\n" then (text.drop 1).toString else text

-- The configured scope decides the rules of a module, whatever the root of its name is.
def configuredScopeSelectsTheRules (directory : FilePath) : IO Unit := do
  let source := fixture r#"
/-- Returns the first item of a list that callers fill. -/
def firstItem (items : Array Nat) : Nat := items[0]!

#guard firstItem #[3] == 3
"#
  let production ← lintLean directory .production source `Downstream.Check
  let tests ← lintLean directory .tests source `DownstreamTests.Check
  expectEqual "production" production #[("L4", 2, "xs[i]!")]
  expectEqual "tests" tests #[("L7", 4, "missing intent comment")]

-- Each production rule reports the slop that the 2026-11 cleanup removed, and its fixed form passes.
def productionRulesReportCleanupPatterns (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .production <| fixture r#"
namespace Fixture

partial def countdown (n : Nat) : Nat := if n == 0 then 0 else countdown (n - 1)

def firstItem (items : Array Nat) : Nat := items[0]!

def firstItemOr (items : Array Nat) (fallback : Nat) : Nat := items[0]?.getD fallback

def sumBoth (x y : Option Nat) : Nat :=
  match x with
  | some a =>
    match y with
    | some b => a + b
    | none => a
  | none => 0

def pairs (xs : List Nat) : List (List Nat) :=
  xs.map fun x => [x].map fun y => y + x

def identity (xs : List Nat) : List Nat := xs.map fun x => x

def siteRange (range : Except String Nat) : Option Nat := range.toOption

def lookupOr (found : Except String Nat) : Nat :=
  match found with
  | .ok value => value
  | .error _ => 0

def readOr (action : IO Nat) : IO Nat := do
  try action catch _ => pure 0

def checkExplicitReference (_state : Nat) (name : String) : Bool := name.isEmpty

def readOrZero (action : IO Nat) : IO Nat :=
  try action catch _ => pure 0

mutual
  def evenSteps (_budget : Nat) : Nat → Bool
    | 0 => true
    | n + 1 => oddSteps 0 n
  def oddSteps (budget : Nat) : Nat → Bool
    | 0 => false
    | n + 1 => evenSteps budget n
end

end Fixture
"#
  expectEqual "findings" findings #[
    ("E1", 22, "Except.toOption"),
    ("E1", 27, ".error _"),
    ("E2", 30, "try"),
    ("E2", 35, "try"),
    ("E6", 32, "_state"),
    ("E6", 38, "_budget"),
    ("L1", 3, "partial"),
    ("L3", 12, "nested match"),
    ("L3", 18, "nested fun"),
    ("L4", 5, "xs[i]!"),
    ("L8", 20, "fun x => x")
  ]

-- Each test rule reports the weak tests that the cleanup rewrote, and the rewritten forms pass.
def testRulesReportCleanupPatterns (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .tests <| fixture r#"
import Lean.Elab.Command

def parse (input : String) : Except String Nat :=
  if input.isEmpty then .error "empty input" else .ok input.length

def items : Array Nat := #[1, 2]

run_cmd do
  unless !(parse "").isOk do throwError "expected failure"

-- Reject empty input whatever the diagnostic says.
run_cmd do
  match parse "" with
  | .error _ => pure ()
  | .ok _ => throwError "expected failure"

-- Reject empty input with its diagnostic.
run_cmd do
  match parse "" with
  | .error message => unless message == "empty input" do throwError "wrong diagnostic"
  | .ok _ => throwError "expected failure"

-- Check every item, which also passes for no items.
#guard items.all (· > 0)

-- Check the item count together with every item.
#guard items.size == 2 && items.all (· > 0)

/-- Writes a scratch file in the system temporary directory. -/
def writeScratch : IO Unit := do
  let directory ← IO.FS.createTempDir
  IO.FS.writeFile (directory / "scratch") ""
  IO.FS.writeFile "/tmp/scratch" ""

def cachedLength (input : String) : Nat :=
  if let .ok length := parse input then length else 0
"#
  expectEqual "findings" findings #[
    ("E3", 9, "negated isOk"),
    ("E3", 14, ".error _"),
    ("E4", 24, "Array.all"),
    ("L5", 31, "IO.FS.createTempDir"),
    ("L5", 33, "/tmp"), -- prosys-lint: allow L5 the expected finding detail names the path
    ("L7", 8, "missing intent comment")
  ]

-- A `#guard_msgs` wrapper carries the intent comment, and the rules check its inner command once.
def guardMsgsWrapperIsCheckedOnce (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .tests <| fixture r#"
def parse (input : String) : Except String Nat :=
  if input.isEmpty then .error "empty input" else .ok input.length

-- Reject empty input and show no diagnostic.
/-- info: true -/
#guard_msgs in
#eval !(parse "").isOk

/-- info: 3 -/
#guard_msgs in
#eval (parse "abc").toOption.getD 0
"#
  expectEqual "findings" findings #[("E3", 7, "negated isOk"), ("L7", 9, "missing intent comment")]

-- An allow comment with a reason on the reported line exempts that finding of its rule only.
def allowCommentNeedsItsRuleAndAReason (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .production <| fixture r#"
module

import all Init.Data.Array.Basic -- prosys-lint: allow L2 the fixture reads private lemmas

/-- Reads the first element after every caller checks the size. -/
public def first (items : Array Nat) : Nat := items[0]! -- prosys-lint: allow L4 size checked

/-- Reads the second element. -/
public def second (items : Array Nat) : Nat := items[1]! -- prosys-lint: allow L4

/-- Reads the last element. -/
public def last (items : Array Nat) : Nat := items[0]! -- prosys-lint: allow L1 wrong rule
"#
  expectEqual "findings" findings #[("L4", 9, "xs[i]!"), ("L4", 12, "xs[i]!")]

-- An allow comment on the first line of a test case exempts it from the intent comment rule.
def allowCommentExemptsATestCase (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .tests <| fixture r#"
def parse (input : String) : Except String Nat :=
  if input.isEmpty then .error "empty input" else .ok input.length

#guard (parse "abc").toOption == some 3 -- prosys-lint: allow L7 one row of a generated table

#guard (parse "abc").toOption == some 3
"#
  expectEqual "findings" findings #[("L7", 6, "missing intent comment")]

-- Tightened rules catch doLetElse, cdot inside fun, positive isOk, toOption.isNone, and E4 bypasses,
-- while exempting dependent indices and combinator attributes from E6.
def tightenedRulesAndE6Exemptions (directory : FilePath) : IO Unit := do
  let production ← lintLean directory .production <| fixture r#"
def dropLetElse (e : Except String Nat) : IO Nat := do
  let .ok x := e | return 0
  return x

def cdotInFun (xs : List Nat) : List (List Nat) :=
  xs.map fun x => [x].map (· + x)

def dependentIndex (_n : Nat) (i : Fin _n) : Nat := i.val

def multiAllow (items : Array Nat) : Nat :=
  (items.map fun x => x)[0]! -- prosys-lint: allow L8 ok -- prosys-lint: allow L4 ok

def stringFakeAllow (items : Array Nat) : String :=
  let _ := "-- prosys-lint: allow L4 fake"
  toString items[0]!
"#
  expectEqual "production findings" production #[
    ("E1", 2, "let .ok |"),
    ("L3", 6, "nested fun"),
    ("L4", 15, "xs[i]!")
  ]
  let tests ← lintLean directory .tests <| fixture r#"
import Lean.Elab.Command

def parse (input : String) : Except String Nat :=
  if input.isEmpty then .error "empty input" else .ok input.length

-- Check positive isOk throw without inspecting the error.
run_cmd do
  if (parse "").isOk then
    throwError "expected failure"

-- Check toOption.isNone and toOption == none without inspecting the error.
#guard (parse "").toOption.isNone && (parse "").toOption == none

-- Check E4 does not accept isEmpty inside the all predicate itself.
#guard (#[] : Array (Array Nat)).all (·.isEmpty) && true
"#
  expectEqual "test findings" tests #[
    ("E3", 8, "positive isOk"),
    ("E3", 12, "toOption.isNone"),
    ("E3", 12, "toOption.isNone"),
    ("E4", 15, "Array.all")
  ]

/-- The tests of the syntax rules. -/
def syntaxRuleTests : Array TestCase :=
  #[
    { name := "configured scope selects the rules", run := withScratch "scope" configuredScopeSelectsTheRules },
    { name := "production rules", run := withScratch "production" productionRulesReportCleanupPatterns },
    { name := "test rules", run := withScratch "tests" testRulesReportCleanupPatterns },
    { name := "guard_msgs wrapper", run := withScratch "guard" guardMsgsWrapperIsCheckedOnce },
    { name := "allow comment needs its rule and a reason", run := withScratch "allow" allowCommentNeedsItsRuleAndAReason },
    { name := "allow comment exempts a test case", run := withScratch "allow-test" allowCommentExemptsATestCase },
    { name := "tightened rules and E6 exemptions", run := withScratch "tightened" tightenedRulesAndE6Exemptions }
  ]

end ProsysLintTests
