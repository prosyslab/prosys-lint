import Lean.Server.InfoUtils
import ProsysLint.Finding

/-! Syntax rules that check one elaborated command against the lint catalog. -/

namespace ProsysLint

open Lean Elab

/-- The rule set that applies to a module, as the lint configuration of its repository assigns it. -/
inductive Scope where
  /-- Code that the product runs: libraries, executables and tools. -/
  | production
  /-- Test code. -/
  | tests
  /-- Proofs about the production code. -/
  | proofs
deriving BEq, Hashable, Inhabited, Repr

/-- Every scope, in the order that reports list them. -/
def Scope.all : Array Scope :=
  #[.production, .tests, .proofs]

/-- Names a scope as the configuration and the `prosys-lint` driver write it. -/
def Scope.name : Scope → String
  | .production => "production"
  | .tests => "tests"
  | .proofs => "proofs"

/-- Parses the name of a scope as the configuration and the `prosys-lint` driver write it. -/
def Scope.ofString? : String → Option Scope
  | "production" => some .production
  | "tests" => some .tests
  | "proofs" => some .proofs
  | _ => none

/-- Writes a scope as its configuration name. -/
instance : ToJson Scope where
  toJson scope := scope.name

/-- Reads a scope from its configuration name. -/
instance : FromJson Scope where
  fromJson? json := do
    let text ← json.getStr?
    (Scope.ofString? text).elim (.error s!"unknown lint scope `{text}`") .ok

/-- A constant at the head of a term that elaboration recorded for a source range. -/
structure Resolved where
  /-- The source range of the elaborated syntax. -/
  range : Syntax.Range
  /-- The constant at the head of the elaborated term. -/
  const : Name
deriving Inhabited

/-- Lists the syntax and all of its nodes and tokens in pre-order. -/
def descendants (stx : Syntax) : Array Syntax :=
  Id.run do
    let mut nodes := #[]
    for node in stx.topDown do
      nodes := nodes.push node
    return nodes

/-- The parts of one command that the syntax rules read. -/
structure CommandView where
  /-- The command syntax after its `set_option ... in` prefixes. -/
  stx : Syntax
  /-- Pre-order list of every syntax node and token in `stx`, cached once per command. -/
  nodes : Array Syntax := descendants stx
  /-- The file map of the module source. -/
  fileMap : FileMap
  /-- The rule set of the module. -/
  scope : Scope
  /-- The declaration name or command label that findings report as their context. -/
  context : String
  /-- The head constants of the terms that elaboration recorded inside the command. -/
  resolved : Array Resolved

/-- Records the head constant of an elaborated term with its source range. -/
private def pushTermConstant (term : TermInfo) (acc : Array Resolved) : Array Resolved :=
  match term.expr.getAppFn.constName?, term.stx.getRange? (canonicalOnly := true) with
  | some const, some range => acc.push { range, const }
  | _, _ => acc

/-- Records the head constant of an info node when the node describes an elaborated term. -/
private def pushInfoConstant (_ : ContextInfo) (info : Info) (acc : Array Resolved)
    : Array Resolved :=
  match info with
  | .ofTermInfo term => pushTermConstant term acc
  | _ => acc

/-- Records the head constants of all elaborated terms in one info tree. -/
private def pushTreeConstants (acc : Array Resolved) (tree : InfoTree) : Array Resolved :=
  tree.foldInfo pushInfoConstant acc

/-- Collects the head constants of all elaborated terms in the info trees of a command. -/
def resolvedConstants (trees : PersistentArray InfoTree) : Array Resolved :=
  trees.foldl pushTreeConstants #[]

/-- Reports whether a syntax node is a name quotation (` ``Foo` or `` `Foo``). -/
def isQuotedNameNode (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.doubleQuotedName || stx.isOfKind ``Lean.Parser.Term.quotedName

/-- Reports whether `range` lies inside any of `quoted` ranges. -/
def isWithinAnyRange (quoted : Array Syntax.Range) (range : Syntax.Range) : Bool :=
  quoted.any fun outer => outer.start ≤ range.start && range.stop ≤ outer.stop

/-- Filters out resolved constants that occur inside name quotations rather than executable terms. -/
def excludeQuotedNames (nodes : Array Syntax) (resolved : Array Resolved) : Array Resolved :=
  let quoted := nodes.filter isQuotedNameNode |>.filterMap (·.getRange?)
  if quoted.isEmpty then
    resolved
  else
    resolved.filter fun entry => !isWithinAnyRange quoted entry.range

/-- Reports whether the first range lies inside the second. -/
def rangeWithin (inner outer : Syntax.Range) : Bool :=
  outer.start ≤ inner.start && inner.stop ≤ outer.stop

/-- Reports whether two ranges cover the same bytes. -/
def sameByteRange (left right : Syntax.Range) : Bool :=
  decide (left.start = right.start ∧ left.stop = right.stop)

/-- Lists the resolved constants inside the syntax. -/
def constantsWithin (view : CommandView) (stx : Syntax) : Array Name :=
  match stx.getRange? with
  | some range => view.resolved.filter (rangeWithin ·.range range) |>.map (·.const)
  | none => #[]

/-- Reports whether elaboration resolved exactly this syntax to one of the constants. -/
def resolvesTo (view : CommandView) (stx : Syntax) (consts : Array Name) : Bool :=
  match stx.getRange? with
  | some range =>
      view.resolved.any
        fun entry =>
          sameByteRange entry.range range && consts.contains entry.const
  | none => false

/-- Reports whether the first entry covers a different range that contains the second entry. -/
def coversOther (outer inner : Resolved) : Bool :=
  !sameByteRange outer.range inner.range && rangeWithin inner.range outer.range

/-- Lists the uses of the constants, keeping only the narrowest recorded range of each use. -/
def occurrences (view : CommandView) (consts : Array Name) : Array Resolved :=
  -- Elaboration records one use under several ranges, such as the field `all` and the application
  -- `xs.all p`. An entry that contains another entry of the same constant is dropped, and equal
  -- ranges count once.
  Id.run do
    let entries := view.resolved.filter (consts.contains ·.const)
    let mut kept : Array Resolved := #[]
    for entry in entries do
      let narrowest := !(entries.any (coversOther entry ·))
      if narrowest && !(kept.any (sameByteRange ·.range entry.range)) then
        kept := kept.push entry
    return kept

/-- Returns the one-based line of a source position. -/
def lineAt (view : CommandView) (pos : String.Pos.Raw) : Nat :=
  (view.fileMap.toPosition pos).line

/-- Returns the one-based line where the syntax starts. -/
def lineOf (view : CommandView) (stx : Syntax) : Nat :=
  lineAt view (stx.getPos?.getD default)

/-- Builds a finding whose subject joins the command context and the violating detail. -/
def finding (view : CommandView) (rule : String) (line : Nat) (detail message : String) : Finding :=
  { rule, line, subject := s!"{view.context}|{detail}", message }

/-- Reports whether a `fun` syntax node uses pattern-matching alternatives (`fun | ... => ...`). -/
def isMatchFun (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.fun && stx[1].isOfKind ``Lean.Parser.Term.matchAlts

/-- Reports whether the syntax is a term-level, `do`-level, or tactic-level pattern match. -/
def isMatch (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.match
  || stx.isOfKind ``Lean.Parser.Term.doMatch
  || stx.isOfKind `Lean.Parser.Tactic.match
  || isMatchFun stx

/-- Reports whether the syntax is an anonymous function (excluding pattern-matching `fun | ...`). -/
def isFun (stx : Syntax) : Bool :=
  (stx.isOfKind ``Lean.Parser.Term.fun && !isMatchFun stx) || stx.isOfKind ``Lean.Parser.Term.cdot

/-- Walks `stx` in a single pass and collects matching nodes nested strictly below another match. -/
private def collectInnerNested (predicate : Syntax → Bool) (inside : Bool)
    : Syntax → Array Syntax → Array Syntax
  | stx@(.node _ _ args), acc =>
      let matched := predicate stx
      let acc := if inside && matched then acc.push stx else acc
      let nextInside := inside || matched
      Id.run do
        let mut out := acc
        for child in args do
          out := collectInnerNested predicate nextInside child out
        return out
  | stx, acc =>
      if inside && predicate stx then acc.push stx else acc

/-- Lists the inner nodes of nested pairs in one pass, one per source start position. -/
def innerNested (predicate : Syntax → Bool) (stx : Syntax) : Array Syntax :=
  Id.run do
    let mut starts : Std.HashSet Nat := {}
    let mut inner := #[]
    for node in collectInnerNested predicate false stx #[] do
      let start := (node.getPos?.getD default).byteIdx
      unless starts.contains start do
        starts := starts.insert start
        inner := inner.push node
    return inner

/-- L1: reports `partial` definitions. -/
def partialDefinitions (view : CommandView) : Array Finding :=
  view.nodes
  |>.filter (·.isOfKind ``Lean.Parser.Command.partial)
  |>.map
      fun node =>
        finding view "L1" (lineOf view node) "partial"
          "Replace `partial def` with structural or well-founded recursion."

/-- Reports whether an import node carries the `all` keyword. -/
def importsAll (node : Syntax) : Bool :=
  descendants node |>.any (·.isOfKind ``Lean.Parser.Module.all)

/-- Extracts the first imported module identifier from an import syntax node. -/
def importedModuleName (node : Syntax) : Name :=
  (descendants node |>.find? (·.isIdent)).map (·.getId) |>.getD .anonymous

/-- L2: reports `import all` in a module header. -/
def importAll (fileMap : FileMap) (scope : Scope) (context : String) (header : Syntax)
    : Array Finding :=
  let view : CommandView := { stx := header, fileMap, scope, context, resolved := #[] }
  view.nodes
  |>.filter (·.isOfKind ``Lean.Parser.Module.import)
  |>.filter importsAll
  |>.map
      fun node =>
        finding view "L2" (lineOf view node) s!"import all {importedModuleName node}"
          "Import the public interface instead of `import all`."

/-- L3: reports pattern matches inside pattern matches and functions inside functions. -/
def nestedMatchesAndFunctions (view : CommandView) : Array Finding :=
  let nestedMatches :=
    innerNested isMatch view.stx
    |>.map
        fun node =>
          finding view "L3" (lineOf view node) "nested match"
            "Move the inner pattern match into a named helper or a flat pipeline."
  let functions :=
    innerNested isFun view.stx
    |>.map
        fun node =>
          finding view "L3" (lineOf view node) "nested fun"
            "Move the inner anonymous function into a named helper or a `let` binding."
  nestedMatches ++ functions

/-- Non-panicking `Cli.Extension` DSL constructors whose library names end in `!`. -/
def nonPanickingOperations : Array Name :=
  #[`Cli.require!, `Cli.defaultValues!]

/-- Returns the panicking operation that a syntax node spells, if any. -/
def panicOperation? (stx : Syntax) : Option String :=
  if stx.isOfKind `«term__[_]_!» then
    some "xs[i]!"
  else if stx.isOfKind ``Lean.Parser.Term.panic then
    some "panic!"
  else if stx.isOfKind ``Lean.Parser.Term.unreachable then
    some "unreachable!"
  else if stx.isOfKind ``Lean.Parser.Term.assert then
    some "assert!"
  else
    match stx.getId with
    | .str _ field => if field.endsWith "!" then some field else none
    | _ => none

/-- L4: reports panicking operations in production code. -/
def panicOperations (view : CommandView) : Array Finding :=
  view.nodes
  |>.filterMap
      fun node => do
        let operation ← panicOperation? node
        if resolvesTo view node nonPanickingOperations then
          none
        return finding view "L4" (lineOf view node) operation
          "Return an error or use a total operation instead of a panicking one."

/-- The library operations that create files or directories in the system temporary directory. -/
def systemTemporaryOperations : Array Name :=
  #[``IO.FS.createTempDir, ``IO.FS.withTempDir, ``IO.FS.createTempFile, ``IO.FS.withTempFile]

/-- L5: reports tests that use the system temporary directory. -/
def systemTemporaryDirectories (view : CommandView) : Array Finding :=
  let calls :=
    occurrences view systemTemporaryOperations
    |>.map
        fun entry =>
          finding view "L5" (lineAt view entry.range.start) entry.const.toString
            "Create temporary files below the repository `tmp/` directory."
  let paths :=
    view.nodes
    |>.filter (·.isAtom)
    |>.filter (·.getAtomVal.startsWith "\"/tmp")
    |>.map
        fun node =>
          finding view "L5" (lineOf view node) "/tmp"
            "Create temporary files below the repository `tmp/` directory."
  calls ++ paths

/-- The command kinds that test libraries use as test cases. -/
def testCommandKinds : Array SyntaxNodeKind :=
  #[
    `Lean.runCmd,
    `Lean.runElab,
    `Lean.runMeta,
    `Lean.guardMsgsCmd,
    ``Lean.Parser.Command.guardCmd,
    ``Lean.Parser.Command.eval
  ]

/-- Strips any number of `set_option ... in` or `open ... in` prefixes from a command. -/
def withoutInPrefixes : Syntax → Syntax
  | .node info kind args =>
      if kind == ``Lean.Parser.Command.in then
        if h : 2 < args.size then withoutInPrefixes args[2] else .node info kind args
      else
        .node info kind args
  | stx => stx

/-- Reports whether a command is a test case. -/
def isTestCommand (stx : Syntax) : Bool :=
  let command := withoutInPrefixes stx
  testCommandKinds.contains command.getKind
  || (command.isOfKind ``Lean.Parser.Command.declaration
      && command[1].isOfKind ``Lean.Parser.Command.example)

/-- Returns the text of a one-based source line without its line break. -/
def lineText (fileMap : FileMap) (line : Nat) : String :=
  String.Pos.Raw.extract fileMap.source (fileMap.lineStart line) (fileMap.lineStart (line + 1))
  |>.trimAsciiEnd
  |>.copy

/-- Reports whether the source line above a one-based line is a `--` comment. -/
def hasCommentAbove (fileMap : FileMap) (line : Nat) : Bool :=
  line > 1 && (lineText fileMap (line - 1)).trimAsciiStart.startsWith "--"

/-- Returns the label that identifies a command without a declaration name in finding subjects. -/
def commandLabel (source : String) (stx : Syntax) : String :=
  let text :=
    match stx.getRange? with
    | some range => String.Pos.Raw.extract source range.start range.stop
    | none => ""
  s!"{stx.getKind.components.getLast?.getD .anonymous}#{(hexDigits (fnv1a text.toUTF8)).take 8}"

/-- L7: lists the top-level test cases without a one-line comment immediately above them. -/
def uncommentedTests (fileMap : FileMap) (commands : Array Syntax) : Array Finding :=
  commands.filter isTestCommand
  |>.filterMap
      fun command => do
        let line := (fileMap.toPosition (command.getPos?.getD default)).line
        if hasCommentAbove fileMap line then
          none
        return {
          rule := "L7"
          line
          subject := s!"{commandLabel fileMap.source command}|missing intent comment"
          message :=
            "Write a one-line `--` comment immediately above the test that states its intention."
        }

/-- Reports whether a function binds one variable and returns it unchanged. -/
def isIdentityFunction (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.fun
  && stx[1].isOfKind ``Lean.Parser.Term.basicFun
  && stx[1][0].getNumArgs == 1
  && stx[1][0][0].isIdent
  && stx[1][3].isIdent
  && stx[1][0][0].getId == stx[1][3].getId

/-- L8: reports identity functions written as `fun x => x`. -/
def identityFunctions (view : CommandView) : Array Finding :=
  view.nodes
  |>.filter isIdentityFunction
  |>.map
      fun node =>
        finding view "L8" (lineOf view node) "fun x => x" "Use `id` or remove the identity mapping."

/-- The `Except` operations that drop the error value. -/
def exceptDiscards : Array Name :=
  #[``Except.toOption, ``Except.toBool, ``Except.isOk]

/-- Reports whether a pattern argument is a wildcard (`_` or `_name`). -/
def isIgnoredBinder (arg : Syntax) : Bool :=
  arg.isOfKind ``Lean.Parser.Term.hole || (arg.isIdent && arg.getId.toString.startsWith "_")

/-- Reports whether a pattern is an `Except.error` constructor with an ignored argument. -/
def isIgnoredErrorPattern (view : CommandView) (pattern : Syntax) : Bool :=
  pattern.isOfKind ``Lean.Parser.Term.app
  && resolvesTo view pattern[0] #[``Except.error]
  && pattern[1].getNumArgs == 1
  && isIgnoredBinder pattern[1][0]

/-- Lists the patterns of the match alternatives inside the command. -/
def alternativePatterns (view : CommandView) : Array Syntax :=
  view.nodes
  |>.filter (·.isOfKind ``Lean.Parser.Term.matchAlt)
  |>.flatMap (·[1].getSepArgs)
  |>.flatMap (·.getSepArgs)

/-- Lists `(detail, pattern)` pairs for `if let` and `let ... |` forms inside the command. -/
def guardedLetPatterns (view : CommandView) : Array (String × Syntax) :=
  view.nodes.filterMap
    fun node =>
      if node.isOfKind `termIfLet then
        some ("if let .ok", node[2])
      else if node.isOfKind ``Lean.Parser.Term.doIfLet then
        some ("if let .ok", node[1])
      else if node.isOfKind ``Lean.Parser.Term.doLetElse then
        some ("let .ok |", node[3])
      else
        none

/-- Reports whether a pattern is an `Except.ok` constructor. -/
def isSuccessPattern (view : CommandView) (pattern : Syntax) : Bool :=
  pattern.isOfKind ``Lean.Parser.Term.app && resolvesTo view pattern[0] #[``Except.ok]

/-- Lists the match alternatives inside the command that accept any `Except.error`. -/
def ignoredErrorAlternatives (view : CommandView) (rule message : String) : Array Finding :=
  alternativePatterns view
  |>.filter (isIgnoredErrorPattern view)
  |>.map fun node => finding view rule (lineOf view node) ".error _" message

/-- Lists `if let .ok` and `let .ok ... |` patterns inside the command that discard errors. -/
def successLetPatterns (view : CommandView) (message : String) : Array Finding :=
  guardedLetPatterns view
  |>.filterMap
      fun (detail, pattern) =>
        if isSuccessPattern view pattern then
          some (finding view "E1" (lineOf view pattern) detail message)
        else
          none

/-- E1: reports production code that drops `Except` errors. -/
def discardedExceptErrors (view : CommandView) : Array Finding :=
  let message := "Propagate or report the error instead of dropping it."
  let calls :=
    occurrences view exceptDiscards
    |>.map
        fun entry =>
          finding view "E1" (lineAt view entry.range.start) entry.const.toString message
  calls ++ ignoredErrorAlternatives view "E1" message ++ successLetPatterns view message

/-- The `try` forms of `do` blocks and of terms. -/
def tryKinds : Array SyntaxNodeKind :=
  #[``Lean.Parser.Term.doTry, ``Lean.Parser.Term.termTry]

/-- E2: reports `try` blocks in production code. -/
def tryBlocks (view : CommandView) : Array Finding :=
  view.nodes
  |>.filter (tryKinds.contains ·.getKind)
  |>.map
      fun node =>
        finding view "E2" (lineOf view node) "try"
          "Handle exceptions only at reviewed boundaries; mark the boundary with `-- prosys-lint: allow E2 <reason>`."

/-- The operations that turn an `Except` value into a success flag. -/
def successFlags : Array Name :=
  #[``Except.isOk, ``Except.toBool]

/-- Unwraps surrounding parentheses from a term syntax node. -/
def unwrapParen : Syntax → Syntax
  | stx@(.node _ kind args) =>
      if h : kind == ``Lean.Parser.Term.paren && args.size == 3 then
        unwrapParen (args[1]'(by grind))
      else
        stx
  | stx => stx

/-- Reports whether the expression directly evaluates to one of `consts`. -/
def expressionResolvesTo (view : CommandView) (stx : Syntax) (consts : Array Name) : Bool :=
  resolvesTo view (unwrapParen stx) consts

/-- Reports whether the syntax negates a success flag or compares one with `false`. -/
def isNegatedSuccess (view : CommandView) (stx : Syntax) : Bool :=
  if stx.isOfKind `«term!_» then
    expressionResolvesTo view stx[1] successFlags
  else if stx.isOfKind ``Lean.Parser.Term.app && resolvesTo view stx[0] #[``not, ``Bool.not] then
    stx[1].getNumArgs == 1 && expressionResolvesTo view stx[1][0] successFlags
  else if stx.isOfKind `«term_==_» || stx.isOfKind `«term_=_» then
    (stx[0].getId == `false && expressionResolvesTo view stx[2] successFlags)
    || (stx[2].getId == `false && expressionResolvesTo view stx[0] successFlags)
  else
    false

/-- Error-throwing constants checked in positive `if e.isOk then throw ...` guards. -/
def throwConstants : Array Name :=
  #[``throw, ``MonadExceptOf.throw, ``Lean.throwError, ``Lean.throwErrorAt]

/-- Reports whether a `doIf` checks `isOk`/`toBool` positively and throws in its `then` branch. -/
def isPositiveSuccessThrow (view : CommandView) (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.doIf
  && stx[1].isOfKind ``Lean.Parser.Term.doIfProp
  && expressionResolvesTo view stx[1][1] successFlags
  && (constantsWithin view stx[3]).any throwConstants.contains

/-- Reports whether a syntax node compares `Except.toOption` directly with `none`. -/
def isToOptionNoneEq (view : CommandView) (stx : Syntax) : Bool :=
  if stx.isOfKind `«term_==_» || stx.isOfKind `«term_=_» then
    (resolvesTo view (unwrapParen stx[0]) #[``Option.none]
      && expressionResolvesTo view stx[2] #[``Except.toOption])
    || (resolvesTo view (unwrapParen stx[2]) #[``Option.none]
        && expressionResolvesTo view stx[0] #[``Except.toOption])
  else
    false

/-- Reports whether any range in `ranges` lies inside `outer`. -/
def enclosesAnyRange (ranges : Array Syntax.Range) (outer : Syntax.Range) : Bool :=
  ranges.any (rangeWithin · outer)

/-- Reports whether an `Option.isNone` occurrence wraps an `Except.toOption` expression. -/
def isToOptionIsNone (view : CommandView) (entry : Resolved) : Bool :=
  let toOptionRanges := view.resolved.filter (·.const == ``Except.toOption) |>.map (·.range)
  -- The full `e.toOption.isNone` range recorded for `Option.isNone` encloses `e.toOption`.
  let enclosing :=
    view.resolved.filter
      fun other =>
        other.const == ``Option.isNone && rangeWithin entry.range other.range
  enclosing.any fun outer => enclosesAnyRange toOptionRanges outer.range

/-- E3: reports test assertions that accept any failure without checking its diagnostic. -/
def diagnosticFreeFailures (view : CommandView) : Array Finding :=
  let message :=
    "Check the diagnostic of the expected failure, for example with `requireErrorContains`."
  let negated :=
    view.nodes
    |>.filter (isNegatedSuccess view)
    |>.map fun node => finding view "E3" (lineOf view node) "negated isOk" message
  let positiveThrows :=
    view.nodes
    |>.filter (isPositiveSuccessThrow view)
    |>.map fun node => finding view "E3" (lineOf view node) "positive isOk" message
  let toOptionIsNone :=
    occurrences view #[``Option.isNone]
    |>.filter (isToOptionIsNone view)
    |>.map fun entry => finding view "E3" (lineAt view entry.range.start) "toOption.isNone" message
  let toOptionNoneEq :=
    view.nodes
    |>.filter (isToOptionNoneEq view)
    |>.map fun node => finding view "E3" (lineOf view node) "toOption.isNone" message
  negated
  ++ positiveThrows
  ++ toOptionIsNone
  ++ toOptionNoneEq
  ++ ignoredErrorAlternatives view "E3" message

/-- The collection predicates that hold for empty collections. -/
def allPredicates : Array Name :=
  #[``Array.all, ``List.all]

/-- Size queries that directly show a collection's element count. -/
def countQueries : Array Name :=
  #[``Array.size, ``List.length]

/-- Emptiness queries that only show non-emptiness when negated. -/
def emptinessQueries : Array Name :=
  #[``Array.isEmpty, ``List.isEmpty]

/-- Reports whether the syntax contains the source range. -/
def containsRange (range : Syntax.Range) (stx : Syntax) : Bool :=
  match stx.getRange? with
  | some outer => rangeWithin range outer
  | none => false

/-- Reports whether a syntax node negates an emptiness query (`!xs.isEmpty`, `xs.isEmpty == false`). -/
def isNegatedEmptiness (view : CommandView) (stx : Syntax) : Bool :=
  if stx.isOfKind `«term!_» then
    expressionResolvesTo view stx[1] emptinessQueries
  else if stx.isOfKind ``Lean.Parser.Term.app && resolvesTo view stx[0] #[``not, ``Bool.not] then
    stx[1].getNumArgs == 1 && expressionResolvesTo view stx[1][0] emptinessQueries
  else if stx.isOfKind `«term_==_» || stx.isOfKind `«term_=_» then
    (stx[0].getId == `false && expressionResolvesTo view stx[2] emptinessQueries)
    || (stx[2].getId == `false && expressionResolvesTo view stx[0] emptinessQueries)
  else
    false

/-- Reports whether a sibling conjunct checks a collection size or negated emptiness. -/
def conjunctChecksSize (view : CommandView) (conjunct : Syntax) : Bool :=
  (constantsWithin view conjunct).any countQueries.contains
  || (descendants conjunct).any (isNegatedEmptiness view)

/-- Reports whether an `all` use sits in a conjunction whose sibling conjunct checks size. -/
def hasSizeCheck (view : CommandView) (entry : Resolved) : Bool :=
  let conjunctions :=
    view.nodes |>.filter (·.isOfKind `«term_&&_») |>.filter (containsRange entry.range)
  conjunctions.any
    fun node =>
      let left := node[0]
      let right := node[2]
      if containsRange entry.range left then
        conjunctChecksSize view right
      else if containsRange entry.range right then
        conjunctChecksSize view left
      else
        false

/-- E4: reports `all` assertions in tests that also pass for empty collections. -/
def vacuousAllAssertions (view : CommandView) : Array Finding :=
  occurrences view allPredicates
  |>.filter (!hasSizeCheck view ·)
  |>.map
      fun entry =>
        finding view "E4" (lineAt view entry.range.start) entry.const.toString
          "Check that the collection is not empty in the same assertion."

/-- The bracketed binder kinds, whose second child lists the bound names. -/
def bracketedBinderKinds : Array SyntaxNodeKind :=
  #[
    ``Lean.Parser.Term.explicitBinder,
    ``Lean.Parser.Term.implicitBinder,
    ``Lean.Parser.Term.strictImplicitBinder,
    ``Lean.Parser.Term.instBinder
  ]

/-- Lists the names that one signature binder binds, without the identifiers of its type. -/
def binderNames (binder : Syntax) : Array Syntax :=
  if bracketedBinderKinds.contains binder.getKind then
    binder[1].getArgs.filter (·.isIdent)
  else if binder.isIdent then
    #[binder]
  else
    #[]

/-- Attributes whose required combinator arity forces unused named parameters. -/
def combinatorAttributes : Array Name :=
  #[`combinator_formatter, `combinator_parenthesizer]

/-- Reports whether a declaration carries a combinator formatter or parenthesizer attribute. -/
def hasCombinatorAttribute (decl : Syntax) : Bool :=
  descendants decl[0]
  |>.any
      fun node =>
        node.isOfKind ``Lean.Parser.Attr.simple && combinatorAttributes.contains node[0].getId

/-- Reports whether an identifier name occurs anywhere inside `stx`. -/
def syntaxMentionsName (name : Name) (stx : Syntax) : Bool :=
  descendants stx |>.any fun node => node.isIdent && node.getId == name

/-- Lists unused `_x` binder names of a definition signature, skipping dependent indices. -/
def signatureUnderscoreBinders (stx : Syntax) : Array Syntax :=
  if !stx.isOfKind ``Lean.Parser.Command.declaration || hasCombinatorAttribute stx then
    #[]
  else
    let declaration := stx[1]
    let definitional :=
      declaration.isOfKind ``Lean.Parser.Command.definition
      || declaration.isOfKind ``Lean.Parser.Command.abbrev
      || declaration.isOfKind ``Lean.Parser.Command.opaque
    if !definitional then
      #[]
    else
      let binders := declaration[2][0].getArgs
      let returnType := declaration[2][1]
      Id.run do
        let mut found := #[]
        for h : index in [0:binders.size] do
          let binder := binders[index]
          let later := binders.extract (index + 1) binders.size
          for nameNode in binderNames binder do
            let id := nameNode.getId
            let text := id.toString
            if text.startsWith "_" && text.length > 1 then
              let usedInSig := syntaxMentionsName id returnType || later.any (syntaxMentionsName id)
              unless usedInSig do
                found := found.push nameNode
        return found

/-- Lists the declarations of a command, including the members of a `mutual` block. -/
def declarationsOf (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.mutual then stx[1].getArgs else #[stx]

/-- E6: reports definitions with unused named parameters that start with `_`. -/
def underscoreParameters (view : CommandView) : Array Finding :=
  declarationsOf view.stx
  |>.flatMap signatureUnderscoreBinders
  |>.map
      fun node =>
        finding view "E6" (lineOf view node) node.getId.toString
          "Remove the unused parameter or use it."

end ProsysLint
