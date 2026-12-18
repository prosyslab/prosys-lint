import Lean.Server.InfoUtils
import ProsysLint.Finding

/-! Production rules for collection expressions that repeat lookups or allocate only to count. -/

namespace ProsysLint

open Lean Elab

/-- Reports an array filter whose result is used only for its size. -/
private def isFilteredCount (expr : Expr) : Bool := Id.run do
  let expr := expr.consumeMData
  let #[_, values] := expr.getAppArgs | return false
  return expr.isAppOf ``Array.size && values.consumeMData.isAppOfArity ``Array.filter 5

/-- Recognizes the empty array literal that elaboration represents as `List.toArray []`. -/
private def isEmptyArrayLiteral (expr : Expr) : Bool := Id.run do
  let expr := expr.consumeMData
  let #[_, values] := expr.getAppArgs | return false
  return expr.isAppOf ``List.toArray && values.consumeMData.isAppOfArity ``List.nil 1

/-- Checks that a lookup uses the inserted map and key, with the standard hash map instance. -/
private def isBucketLookup (map key : Expr) (expr : Expr) : Bool := Id.run do
  let expr := expr.consumeMData
  if expr.isAppOf ``Std.HashMap.getD then
    let #[_, _, _, _, lookupMap, lookupKey, fallback] := expr.getAppArgs | return false
    return lookupMap.consumeMData == map.consumeMData && lookupKey.consumeMData == key.consumeMData
      && isEmptyArrayLiteral fallback
  else if expr.isAppOf ``Std.HashMap.get? then
    let #[_, _, _, _, lookupMap, lookupKey] := expr.getAppArgs | return false
    return lookupMap.consumeMData == map.consumeMData && lookupKey.consumeMData == key.consumeMData
  else
    let #[_, _, _, _, lookupInstance, lookupMap, lookupKey] := expr.getAppArgs | return false
    return expr.isAppOf ``GetElem?.getElem?
      && lookupInstance.consumeMData.isAppOfArity ``Std.HashMap.instGetElem?Mem 4
      && lookupMap.consumeMData == map.consumeMData && lookupKey.consumeMData == key.consumeMData

/-- Checks a bucket read that supplies an empty array when the key is absent. -/
private def isBucketDefault (map key : Expr) (expr : Expr) : Bool := Id.run do
  let expr := expr.consumeMData
  if expr.isAppOf ``Std.HashMap.getD then
    return isBucketLookup map key expr
  else
    let #[_, lookup, fallback] := expr.getAppArgs | return false
    return expr.isAppOf ``Option.getD && isEmptyArrayLiteral fallback && isBucketLookup map key lookup

/-- Reports insertion after a read and push of the same map bucket. -/
private def isRepeatedBucketLookup (expr : Expr) : Bool := Id.run do
  let expr := expr.consumeMData
  let #[_, _, _, _, map, key, value] := expr.getAppArgs | return false
  if !expr.isAppOf ``Std.HashMap.insert then
    return false
  else
    let value := value.consumeMData
    let #[_, bucket, _] := value.getAppArgs | return false
    return value.isAppOf ``Array.push && isBucketDefault map key bucket

/-- Reports conversion to a deduplicated list solely to count distinct array entries. -/
private def isDistinctListCount (expr : Expr) : Bool := Id.run do
  let expr := expr.consumeMData
  let #[_, values] := expr.getAppArgs | return false
  if !expr.isAppOf ``List.length then
    return false
  else
    let values := values.consumeMData
    let #[_, _, source] := values.getAppArgs | return false
    return values.isAppOf ``List.eraseDups && source.consumeMData.isAppOfArity ``Array.toList 2

/-- A collection rule and the explanation that its finding reports. -/
private def collectionRule? (expr : Expr) : Option (String × String × String) :=
  if isFilteredCount expr then
    some ("D9", "Array.filter.size",
      "Count matching elements directly. Use `Array.countP` for the full array.")
  else if isRepeatedBucketLookup expr then
    some ("D10", "HashMap.insert.getD.push",
      "Update the bucket with `Std.HashMap.alter` instead of looking up the same map key twice.")
  else if isDistinctListCount expr then
    some ("D11", "Array.toList.eraseDups.length",
      "Count distinct entries with a set, such as `Std.HashSet.ofArray`, when hashing agrees with equality.")
  else
    none

/-- A matching elaborated expression and the source range that owns it. -/
private structure CollectionUse where
  /-- The source range of the whole collection expression. -/
  range : Syntax.Range
  /-- The complete expression, for distinguishing nested operations from repeated info records. -/
  expr : Expr
  /-- The catalog rule, subject detail and explanation. -/
  rule : String × String × String

/-- Records matching terms within the command after assigning their elaboration metavariables. -/
private def recordCollectionUse (commandRange : Syntax.Range) (ctx : ContextInfo) (info : Info)
    (uses : Array CollectionUse) : Array CollectionUse := Id.run do
  let .ofTermInfo term := info | return uses
  let some range := term.stx.getRange? (canonicalOnly := true) | return uses
  unless commandRange.includes range do return uses
  let expr := term.expr.consumeMData
  unless expr.isAppOf ``Array.size || expr.isAppOf ``Std.HashMap.insert || expr.isAppOf ``List.length do
    return uses
  let expr := (instantiateMVarsCore ctx.mctx expr).1
  let some rule := collectionRule? expr | return uses
  return uses.push { range, expr, rule }

/-- Checks elaborated collection expressions and reports each use once at its narrowest source range. -/
def collectionFindings (stx : Syntax) (fileMap : FileMap) (context : String)
    (trees : PersistentArray InfoTree) : Array Finding := Id.run do
  let some commandRange := stx.getRange? | return #[]
  let uses := trees.foldl (fun acc tree => tree.foldInfo (recordCollectionUse commandRange) acc) #[]
  let mut findings := #[]
  let mut seen : Std.HashSet (String × Nat × Nat) := {}
  for use in uses do
    let (rule, detail, message) := use.rule
    let key := (rule, use.range.start.byteIdx, use.range.stop.byteIdx)
    let containsOther := uses.any fun other =>
      other.rule.1 == rule && other.expr == use.expr && use.range.includes other.range
        && (other.range.start != use.range.start || other.range.stop != use.range.stop)
    unless containsOther || seen.contains key do
      seen := seen.insert key
      findings := findings.push {
        rule, line := (fileMap.toPosition use.range.start).line,
        subject := s!"{context}|{detail}", message
      }
  return findings

end ProsysLint
