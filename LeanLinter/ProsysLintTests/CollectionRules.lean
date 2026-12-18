import ProsysLintTests.SyntaxRules

/-! Collection rules check exact operations, their operands, scopes and source positions. -/

namespace ProsysLintTests

open Lean ProsysLint System

-- Counts of filtered or deduplicated arrays report once across field, function and pipe syntax.
def collectionCountsReportAllocations (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .production <| fixture r#"
import Std
def active (xs : Array Nat) : Nat := (xs.filter (· > 0)).size
def activePipe (xs : Array Nat) : Nat := xs.filter (· > 0) |>.size
def activeExplicit (xs : Array Nat) : Nat := Array.size (Array.filter (· > 0) xs)
def activeMultiline (xs : Array Nat) : Nat :=
  (xs.filter (· > 0))
    |>.size
def distinct (xs : Array Nat) : Nat := xs.toList.eraseDups.length
def distinctPipe (xs : Array Nat) : Nat := xs.toList |>.eraseDups |>.length
def distinctExplicit (xs : Array Nat) : Nat := List.length (List.eraseDups (Array.toList xs))
def activeDirect (xs : Array Nat) : Nat := xs.countP (· > 0)
def distinctDirect (xs : Array Nat) : Nat := (Std.HashSet.ofArray xs).size
def orderedDistinct (xs : Array Nat) : List Nat := xs.toList.eraseDups
def keepActive (xs : Array Nat) : Array Nat := xs.filter (· > 0)
def sumActive (xs : Array Nat) : Nat := (xs.filter (· > 0)).foldl (· + ·) 0
def listDistinct (xs : List Nat) : Nat := xs.eraseDups.length
"#
  expectEqual "allocation counts" findings #[
    ("D11", 8, "Array.toList.eraseDups.length"),
    ("D11", 9, "Array.toList.eraseDups.length"),
    ("D11", 10, "Array.toList.eraseDups.length"),
    ("D9", 2, "Array.filter.size"),
    ("D9", 3, "Array.filter.size"),
    ("D9", 4, "Array.filter.size"),
    ("D9", 6, "Array.filter.size")
  ]

-- Bucket updates report only when insertion reads the same map and key with an empty default.
def bucketUpdatesReportRepeatedLookups (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .production <| fixture r#"
import Std
abbrev Buckets := Std.HashMap Nat (Array Nat)
def append (m : Buckets) (k v : Nat) := m.insert k ((m.getD k #[]).push v)
def appendOptional (m : Buckets) (k v : Nat) := m.insert k ((m[k]?.getD #[]).push v)
def appendPipe (m : Buckets) (k v : Nat) := m.insert k (m.getD k #[] |>.push v)
def appendOptionalPipe (m : Buckets) (k v : Nat) := m.insert k (m[k]? |>.getD #[] |>.push v)
def appendExplicit (m : Buckets) (k v : Nat) :=
  Std.HashMap.insert m k (Array.push (Std.HashMap.getD m k #[]) v)
def appendOtherKey (m : Buckets) (k j v : Nat) := m.insert k ((m.getD j #[]).push v)
def appendOtherMap (m other : Buckets) (k v : Nat) := m.insert k ((other.getD k #[]).push v)
def appendSeed (m : Buckets) (k v : Nat) := m.insert k ((m.getD k #[1]).push v)
def appendOptionalSeed (m : Buckets) (k v : Nat) := m.insert k ((m[k]?.getD #[1]).push v)
def appendDirect (m : Buckets) (k v : Nat) := m.alter k (fun bucket => some ((bucket.getD #[]).push v))
def appendMapPipe (m : Buckets) (k v : Nat) := m |>.insert k ((m.getD k #[]).push v)
def appendGetOptional (m : Buckets) (k v : Nat) := m.insert k (((m.get? k).getD #[]).push v)
def appendOptionalOtherKey (m : Buckets) (k j v : Nat) := m.insert k ((m[j]?.getD #[]).push v)
def appendOptionalOtherMap (m other : Buckets) (k v : Nat) := m.insert k ((other[k]?.getD #[]).push v)
"#
  expectEqual "bucket updates" findings #[
    ("D10", 3, "HashMap.insert.getD.push"),
    ("D10", 4, "HashMap.insert.getD.push"),
    ("D10", 5, "HashMap.insert.getD.push"),
    ("D10", 6, "HashMap.insert.getD.push"),
    ("D10", 8, "HashMap.insert.getD.push"),
    ("D10", 14, "HashMap.insert.getD.push"),
    ("D10", 15, "HashMap.insert.getD.push")
  ]

-- Functions with collection method names and a custom hash map lookup keep their own semantics.
def collectionRulesResolveExactOperations (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .production <| fixture r#"
import Std
structure Rows where
  values : Array Nat
def Rows.filter (rows : Rows) (p : Nat → Bool) : Rows := ⟨rows.values.filter p⟩
def Rows.size (rows : Rows) : Nat := rows.values.size
def rowCount (rows : Rows) : Nat := (rows.filter (· > 0)).size
def convertedCount (xs : Array Nat) : Nat := (xs.filter (· > 0)).toList.length
def independentSize (xs : Array Nat) : Array Nat × Nat := (xs.filter (· > 0), xs.size)
def mappedCount (xs : Array Nat) : Nat := ((xs.filter (· > 0)).map (· + 1)).size
local instance : GetElem? (Std.HashMap Nat (Array Nat)) Nat (Array Nat) (fun _ _ => True) where
  getElem _ _ _ := #[42]
  getElem? _ _ := some #[42]
  getElem! _ _ := #[42] -- prosys-lint: allow L4 the required instance field returns a fixed array
def appendCustom (m : Std.HashMap Nat (Array Nat)) (k v : Nat) :=
  m.insert k ((m[k]?.getD #[]).push v)
"#
  expectEqual "unrelated operations" findings #[]

-- Nested filtered counts and bounded filters retain every allocation at its actual source line.
def collectionRulesKeepNestedUses (directory : FilePath) : IO Unit := do
  let findings ← lintLean directory .production <| fixture r#"
def active (x : Nat) : Bool := x > 0
def activeGroups (groups : Array (Array Nat)) : Nat :=
  (groups.filter (fun group => (group.filter active).size > 0)).size
def activeWindow (xs : Array Nat) : Nat := (xs.filter active 1 3).size
mutual
  def activeCount (xs : Array Nat) : Nat := (xs.filter active).size
  def distinctCount (xs : Array Nat) : Nat := xs.toList.eraseDups.length
end
"#
  expectEqual "nested and bounded counts" findings #[
    ("D11", 7, "Array.toList.eraseDups.length"),
    ("D9", 3, "Array.filter.size"),
    ("D9", 3, "Array.filter.size"),
    ("D9", 4, "Array.filter.size"),
    ("D9", 6, "Array.filter.size")
  ]

-- Production scope enforces collection rules while tests and proofs may retain comparison idioms.
def collectionRulesRespectScopesAndAllowComments (directory : FilePath) : IO Unit := do
  let source := fixture r#"
import Std
def active (xs : Array Nat) : Nat := (xs.filter (· > 0)).size
def append (m : Std.HashMap Nat (Array Nat)) (k v : Nat) := m.insert k ((m.getD k #[]).push v)
def distinct (xs : Array Nat) : Nat := xs.toList.eraseDups.length
def reviewedCount (xs : Array Nat) : Nat := (xs.filter (· > 0)).size -- prosys-lint: allow D9 compare filter allocation
def reviewedAppend (m : Std.HashMap Nat (Array Nat)) (k v : Nat) := m.insert k ((m.getD k #[]).push v) -- prosys-lint: allow D10 compare bucket insertion
def reviewedDistinct (xs : Array Nat) : Nat := xs.toList.eraseDups.length -- prosys-lint: allow D11 preserve the measured comparison
"#
  let production ← lintLean directory .production source
  expectEqual "production collection rules" production #[
    ("D10", 3, "HashMap.insert.getD.push"),
    ("D11", 4, "Array.toList.eraseDups.length"),
    ("D9", 2, "Array.filter.size")
  ]
  let tests ← lintLean directory .tests source
  expectEqual "test collection idioms" tests #[]
  let proofs ← lintLean directory .proofs source
  expectEqual "proof collection idioms" proofs #[]

/-- The tests of the production collection rules. -/
def collectionRuleTests : Array TestCase := #[
  { name := "collection counts", run := withScratch "collection-counts" collectionCountsReportAllocations },
  { name := "collection bucket updates", run := withScratch "collection-buckets" bucketUpdatesReportRepeatedLookups },
  { name := "collection exact operations", run := withScratch "collection-exact" collectionRulesResolveExactOperations },
  { name := "collection nested uses", run := withScratch "collection-nested" collectionRulesKeepNestedUses },
  { name := "collection scopes and allow comments", run := withScratch "collection-scopes" collectionRulesRespectScopesAndAllowComments }
]

end ProsysLintTests
