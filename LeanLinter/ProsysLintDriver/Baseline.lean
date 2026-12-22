import Lean.Data.Json
import Std.Data.HashMap
import ProsysLintDriver.Report

/-!
Compares findings with the baseline of reviewed environment exceptions.

The baseline lists environment findings that a person reviewed, each with a `reason`. A finding that
the baseline does not list fails the check. A baseline entry without a matching finding also fails
the check, so that the baseline only shrinks. Updating the baseline rewrites it from the current
environment findings and keeps the reasons.
-/

namespace ProsysLintDriver

open Lean
open System (FilePath)

/-- One reviewed exception in the baseline. -/
structure BaselineEntry where
  /-- The source path, relative to the directory of the configuration file. -/
  path : String
  /-- The rule of the exempted findings. -/
  rule : String
  /-- The subject of the exempted findings. -/
  subject : String
  /-- How many findings with this key the entry exempts. -/
  count : Nat
  /-- Why the findings are acceptable; every entry needs one. -/
  reason : Option String := none
deriving FromJson, Inhabited

/-- The content of a baseline file. -/
structure BaselineFile where
  /-- The reviewed exceptions. -/
  entries : Array BaselineEntry
deriving FromJson

/-- Returns the path, rule and subject of an entry. -/
def BaselineEntry.key (entry : BaselineEntry) : FindingKey :=
  (entry.path, entry.rule, entry.subject)

/-- Formats a key as the report shows it. -/
def formatKey (key : FindingKey) : String :=
  s!"{key.1}: {key.2.1} [{key.2.2}]"

/-- Orders keys by path, rule and subject. -/
def keyBefore (left right : FindingKey) : Bool :=
  left.1 < right.1
  || (left.1 == right.1
    && (left.2.1 < right.2.1 || (left.2.1 == right.2.1 && left.2.2 < right.2.2)))

/-- Reads the baseline entries; a missing file has none. -/
def baselineEntries (file : FilePath) : IO (Array BaselineEntry) := do
  unless ← file.pathExists do
    return #[]
  let parsed : Except String BaselineFile := Json.parse (← IO.FS.readFile file) >>= fromJson?
  match parsed with
  | .ok baseline => return baseline.entries
  | .error message => throw <| IO.userError s!"cannot read the baseline {file}: {message}"

/-- Names the policy violation of an entry: an ignored rule, a rule that takes an allow comment, or
a missing reason. -/
def policyViolation? (ignore : Array String) (entry : BaselineEntry) : Option String :=
  if ignore.contains entry.rule then
    some s!"{formatKey entry.key} belongs to a rule that the configuration ignores"
  else if !environmentRules.contains entry.rule then
    some s!"{formatKey entry.key} takes an allow comment on its line, not a baseline entry"
  else if (entry.reason.map (·.trimAscii.isEmpty)).getD true then
    some s!"{formatKey entry.key} needs a non-empty reason"
  else
    none

/-- Counts the findings or entries of each key. -/
def addCount (counts : Std.HashMap FindingKey Nat) (key : FindingKey) (count : Nat)
    : Std.HashMap FindingKey Nat :=
  counts.insert key (counts.getD key 0 + count)

/-- Reads the baseline; without the environment layer, its entries take no part in the check. -/
def loadBaseline (file : FilePath) (ignore : Array String) (environment : Bool)
    : IO (Std.HashMap FindingKey Nat) := do
  let entries ← baselineEntries file
  let violations := entries.filterMap (policyViolation? ignore)
  unless violations.isEmpty do
    throw <| IO.userError s!"{file} breaks the baseline policy:\n{"\n".intercalate violations.toList}"
  if !environment then
    return {}
  return entries.foldl (fun counts entry => addCount counts entry.key entry.count) {}

/-- A key that the findings and the baseline count differently. -/
structure CountDifference where
  /-- The key. -/
  key : FindingKey
  /-- The count that the baseline lists. -/
  expected : Nat
  /-- The count of the findings. -/
  found : Nat

/-- Returns the keys found more often than the baseline lists, and the keys found less often. -/
def compareBaseline (findings : Array PathFinding) (baseline : Std.HashMap FindingKey Nat)
    : Array CountDifference × Array CountDifference :=
  let counts := findings.foldl (fun counts finding => addCount counts finding.key 1) {}
  let new :=
    counts.toArray.filter (fun (key, found) => found > baseline.getD key 0)
    |>.map (fun (key, found) => { key, expected := baseline.getD key 0, found : CountDifference })
  let stale :=
    baseline.toArray.filter (fun (key, expected) => counts.getD key 0 < expected)
    |>.map (fun (key, expected) => { key, expected, found := counts.getD key 0 : CountDifference })
  (new.qsort (keyBefore ·.key ·.key), stale.qsort (keyBefore ·.key ·.key))

/-- Prints the new findings and the stale entries. -/
def reportDifferences (findings : Array PathFinding) (new stale : Array CountDifference)
    : IO Unit := do
  let newKeys := new.map (·.key)
  for finding in findings.qsort PathFinding.before do
    if newKeys.contains finding.key then
      IO.println finding.format
  for difference in new.filter (·.expected > 0) ++ stale do
    IO.println <|
      s!"{formatKey difference.key} baseline lists {difference.expected}, found {difference.found}"
  unless new.isEmpty do
    let excess := new.foldl (fun total difference => total + difference.found - difference.expected) 0
    IO.println s!"{excess} findings are new. Fix them or write the exception of their rule."
  unless stale.isEmpty do
    IO.println <|
      s!"{stale.size} baseline entries no longer match. Run `lake lint -- baseline` to remove them."

/-- Writes a string as a JSON string literal. -/
def jsonString (text : String) : String :=
  (toJson text).compress

/-- Formats one entry as the indented JSON object of the baseline file. -/
def formatEntry (entry : BaselineEntry) : String :=
  let fields :=
    [("path", jsonString entry.path), ("rule", jsonString entry.rule),
      ("subject", jsonString entry.subject), ("count", toString entry.count)]
    ++ (entry.reason.map (fun reason => [("reason", jsonString reason)])).getD []
  let lines := fields.map (fun (key, value) => s!"      {jsonString key}: {value}")
  "    {\n" ++ ",\n".intercalate lines ++ "\n    }"

/-- Builds the entry of a key, with the reason that the previous baseline gave it. -/
def recordedEntry (previous : Array BaselineEntry) (counts : Std.HashMap FindingKey Nat)
    (key : FindingKey) : BaselineEntry :=
  {
    path := key.1
    rule := key.2.1
    subject := key.2.2
    count := counts.getD key 0
    reason := (previous.find? (·.key == key)).bind (·.reason)
  }

/-- Records the environment findings with their kept reasons and returns the written entries. -/
def writeBaseline (file : FilePath) (findings : Array PathFinding) : IO (Array BaselineEntry) := do
  let previous ← baselineEntries file
  let environmentFindings := findings.filter (environmentRules.contains ·.finding.rule)
  let counts := environmentFindings.foldl (fun counts finding => addCount counts finding.key 1) {}
  let entries := counts.keys.toArray.qsort keyBefore |>.map (recordedEntry previous counts)
  let body := ",\n".intercalate (entries.map formatEntry).toList
  let text := if entries.isEmpty then "{\n  \"entries\": []\n}\n" else s!"\{\n  \"entries\": [\n{body}\n  ]\n}\n"
  IO.FS.writeFile file text
  return entries

end ProsysLintDriver
