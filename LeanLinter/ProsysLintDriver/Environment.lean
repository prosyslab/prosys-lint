import Batteries.Tactic.Lint.Basic
import Lean.Compiler.ExportAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Elab.Command
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns
import Lean.Elab.PreDefinition.Structural.Eqns
import Lean.Elab.PreDefinition.WF.Eqns
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Simp.Attr
import Lean.PrettyPrinter.Formatter
import Lean.PrettyPrinter.Parenthesizer
import Lean.Util.NumObjs
import ProsysLint.SyntaxRules

/-!
The environment rules of the lint catalog. The driver imports the compiled modules in groups whose
`main` definitions do not clash, each in a child process, records facts about every declaration of
the linted modules, and then checks rules D1, D3, D4, D5, D12 and E5 over the facts of all groups.
-/

namespace ProsysLintDriver

open Lean ProsysLint

/-- One environment finding after the module that defines its declaration. -/
abbrev ModuleFinding := Name × Finding

/-- Lists the components of a name from the root, as JSON strings and numbers. -/
def nameComponents : Name → Array Json
  | .anonymous => #[]
  | .str prefixName component => (nameComponents prefixName).push (.str component)
  | .num prefixName index => (nameComponents prefixName).push (toJson index)

/-- Adds one JSON component to a name. -/
def addNameComponent (name : Name) (component : Json) : Except String Name :=
  match component with
  | .str text => pure (name.str text)
  | json => (name.num ·) <$> json.getNat?

/-- Decodes a name from the JSON array of its components. -/
def nameOfComponents (json : Json) : Except String Name := do
  (← json.getArr?).foldlM addNameComponent .anonymous

/-- Encodes the names that the child processes report as their components. -/
-- Lean's instance goes through `toString` and `String.toName`, which turns the numeric component of
-- a private name into a string. The types below derive their JSON instances with these.
local instance (priority := high) nameComponentsToJson : ToJson Name :=
  ⟨fun name => .arr (nameComponents name)⟩

/-- Decodes the names that `nameComponentsToJson` encodes. -/
local instance (priority := high) nameComponentsFromJson : FromJson Name :=
  ⟨nameOfComponents⟩

/-- A linted module with the scope that the lint configuration assigns to it. -/
structure RequestModule where
  /-- The name of the module. -/
  name : Name
  /-- The rule set of the module. -/
  scope : Scope
deriving ToJson, FromJson

/-- The modules to check, which the driver passes to the child processes in a request file. -/
structure Request where
  /-- The root modules of the production executables, whose `main` definitions start reachability. -/
  executables : Array Name
  /-- The root modules of the linted libraries. -/
  roots : Array Name
  /-- Every linted module with its scope. -/
  modules : Array RequestModule
deriving ToJson, FromJson

/-- Returns the names of the linted modules. -/
def Request.moduleNames (request : Request) : Array Name :=
  request.modules.map (·.name)

/-- Maps each linted module to its scope. -/
def Request.scopes (request : Request) : Std.HashMap Name Scope :=
  request.modules.foldl (fun scopes entry => scopes.insert entry.name entry.scope) {}

/-- The kinds of declarations that the environment rules distinguish. -/
inductive DeclKind where
  /-- A definition or an opaque constant with a value. -/
  | definition
  /-- A theorem. -/
  | theorem
  /-- An inductive type or structure. -/
  | inductive
  /-- A constructor, recursor, axiom or quotient declaration. -/
  | other
deriving BEq, Inhabited, ToJson, FromJson

/-- What the rules need to know about one declaration of a linted module. -/
structure DeclFacts where
  /-- The declaration name. -/
  name : Name
  /-- The module that defines the declaration. -/
  module : Name
  /-- The kind of the declaration. -/
  kind : DeclKind
  /-- Whether Lean generated the declaration, for example a matcher or an equation lemma. -/
  auto : Bool
  /-- Whether the declaration is a structure projection or a constructor. -/
  projectionOrConstructor : Bool
  /-- Whether the declaration is an instance. -/
  isInstance : Bool
  /-- Whether Lean finds the declaration at run time as a parser, elaborator, initializer or export. -/
  registration : Bool
  /-- Whether the declaration states or proves a proposition. -/
  proposition : Bool
  /-- Whether the declaration is a type or a type constructor. -/
  typeLevel : Bool
  /-- The constants and name literals that the type and value mention. -/
  uses : Array Name
  /-- The hash and object count of the normalized value of a definition. -/
  valueKey : Option (UInt64 × Nat)
  /-- Whether a theorem is proved by reflexivity. -/
  reflexivity : Bool
  /-- Whether a theorem is a `simp` lemma. -/
  simpLemma : Bool
  /-- The constant that the value eta-reduces to, when the definition only renames it. -/
  aliasOf : Option Name
  /-- The docstring with whitespace collapsed. -/
  doc : Option String
  /-- The one-based line where the declaration starts. -/
  line : Nat
  /-- The fields that a structure itself declares; empty for a class and any other declaration. -/
  fields : Array Name
  /-- The structures that a structure directly extends; empty for a class. -/
  parents : Array Name
deriving ToJson, FromJson

/-- The types of declarations that Lean looks up at run time by attribute or syntax kind. -/
def registrationTypes : Array Name :=
  #[
    ``ParserDescr,
    ``TrailingParserDescr,
    ``Parser.Parser,
    ``Parser.TrailingParser,
    ``Elab.Command.CommandElab,
    ``Elab.Term.TermElab,
    ``Macro,
    ``Elab.Tactic.Tactic,
    ``PrettyPrinter.Parenthesizer,
    ``PrettyPrinter.Formatter,
    ``PrettyPrinter.Delaborator.Delab,
    ``PrettyPrinter.Unexpander,
    ``Parser.Category
  ]

/-- The proof terms that prove an equation or equivalence by reflexivity. -/
def reflexivityProofs : Array Name :=
  #[``Eq.refl, ``rfl, ``Iff.refl, ``Iff.rfl, ``HEq.refl, ``HEq.rfl]

/-- The `Name` builders that compiled code uses for name literals with one to eight components. -/
def nameBuilders : Array Name :=
  #[
    ``Name.mkStr1,
    ``Name.mkStr2,
    ``Name.mkStr3,
    ``Name.mkStr4,
    ``Name.mkStr5,
    ``Name.mkStr6,
    ``Name.mkStr7,
    ``Name.mkStr8
  ]

/-- The smallest object count of a definition value that rule D3 compares. -/
def duplicateMinimumObjects : Nat := 30

/-- Returns the string of a string literal. -/
def stringLiteral? : Expr → Option String
  | .lit (.strVal value) => some value
  | _ => none

/-- Reconstructs a name from a `Name.str` chain in compiled code. -/
def nameChain? : Expr → Option Name
  | .const ``Name.anonymous _ => some .anonymous
  | .app (.app (.const ``Name.str _) prefixExpr) (.lit (.strVal component)) =>
      (nameChain? prefixExpr).map (·.str component)
  | .app (.app (.const ``Name.mkStr _) prefixExpr) (.lit (.strVal component)) =>
      (nameChain? prefixExpr).map (·.str component)
  | _ => none

/-- Reconstructs a name from a name literal in compiled code, such as a quotation or a ``` ``name ```. -/
def nameLiteral? (expr : Expr) : Option Name := do
  let builder ← expr.getAppFn.constName?
  if nameBuilders.contains builder then
    let components ← expr.getAppArgs.mapM stringLiteral?
    return components.foldl Name.str .anonymous
  nameChain? expr

/-- Records the name that a subterm spells as a name literal. -/
def recordNameLiteral (found : IO.Ref (Array Name)) (sub : Expr) : IO Unit := do
  if let some name := nameLiteral? sub then
    found.modify (·.push name)

/-- Lists the names that a term spells as name literals. -/
def nameLiterals (expr : Expr) : IO (Array Name) := do
  let found ← IO.mkRef #[]
  expr.forEach (recordNameLiteral found)
  found.get

/-- Reports whether a constant is an auxiliary declaration of the owner, such as its matcher. -/
def isAuxiliaryOf (owner constant : Name) : Bool :=
  constant != owner && owner.isPrefixOf constant

/-- Replaces a use of an auxiliary declaration of the owner by its value at the use's levels. -/
def inlineAuxiliary (env : Environment) (owner : Name) (expr : Expr) : Option Expr := do
  let .const constant levels := expr | none
  unless isAuxiliaryOf owner constant do
    none
  let info ← env.find? constant
  let value ← info.value?
  return value.instantiateLevelParams info.levelParams levels

/-- Names the universe parameter at a position. -/
def positionalLevel (index : Nat) : Level :=
  .param (Name.mkSimple s!"u{index}")

/-- Normalizes the value of a definition for duplicate detection. -/
def normalizedValue (env : Environment) (info : ConstantInfo) : Option Expr := do
  -- Universe parameters get positional names. The values of the owner's auxiliary declarations
  -- replace their uses, three levels deep, because two copies of one helper have differently named
  -- matchers.
  let value ← info.value?
  let levels := (List.range info.levelParams.length).map positionalLevel
  let mut normalized := value.instantiateLevelParams info.levelParams levels
  for _ in [0:3] do
    normalized := normalized.replace (inlineAuxiliary env info.name)
  return normalized

/-- Strips leading lambdas and metadata from a term. -/
def lambdaBody : Expr → Expr
  | .lam _ _ body _ => lambdaBody body
  | .mdata _ body => lambdaBody body
  | expr => expr

/-- Returns the kind of a declaration. -/
def declKind : ConstantInfo → DeclKind
  | .defnInfo _ => .definition
  | .opaqueInfo _ => .definition
  | .thmInfo _ => .theorem
  | .inductInfo _ => .inductive
  | _ => .other

/-- Returns the constants of a constructor type. -/
def constructorUses (env : Environment) (constructor : Name) : Array Name :=
  (env.find? constructor).map (·.type.getUsedConstants) |>.getD #[]

/-- Lists the other members of the recursive group of a declaration. -/
def recursiveGroup (env : Environment) (name : Name) : Array Name :=
  -- Lean compiles a group of mutually recursive definitions into one functional, so the value of
  -- each member contains the bodies of the others instead of references to them. Each group is one
  -- strongly connected component, so every member reaches every other member.
  ((Elab.Structural.eqnInfoExt.find? env name).map (·.declNames)).getD #[]
  ++ ((Elab.WF.eqnInfoExt.find? env name).map (·.declNames)).getD #[]
  ++ ((Elab.PartialFixpoint.eqnInfoExt.find? env name).map (·.declNames)).getD #[]

/-- Lists the declarations that run or compile together with a declaration. -/
def companions (env : Environment) (name : Name) : Array Name :=
  (Compiler.implementedByAttr.getParam? env name).toArray
  ++ (getInitFnNameFor? env name).toArray
  ++ (getBuiltinInitFnNameFor? env name).toArray
  ++ recursiveGroup env name

/-- Lists the default value functions of the fields of a structure. -/
def fieldDefaults (env : Environment) (structName : Name) : Array Name :=
  -- A construction that omits a field uses the default, so the defaults belong to the structure even
  -- when no reachable construction omits the field.
  ((getStructureInfo? env structName).map (·.fieldNames)).getD #[]
  |>.filterMap (getDefaultFnForField? env structName)

/-- Lists the constants and name literals that a declaration mentions. -/
def declarationUses (env : Environment) (info : ConstantInfo) : IO (Array Name) := do
  let literals ←
    match info.value? (allowOpaque := true) with
    | some value => nameLiterals value
    | none => pure #[]
  let constructors :=
    match info with
    | .inductInfo induct =>
        induct.ctors.toArray.flatMap (constructorUses env) ++ fieldDefaults env info.name
    | _ => #[]
  return info.getUsedConstantsAsSet.toArray ++ constructors ++ literals ++ companions env info.name

/-- Reports whether Lean finds the declaration at run time without a constant reference. -/
def isRegistration (env : Environment) (info : ConstantInfo) : Bool :=
  let typeHead := info.type.getForallBody.getAppFn.constName?
  (typeHead.map registrationTypes.contains).getD false
  || isIOUnitInitFn env info.name
  || isIOUnitBuiltinInitFn env info.name
  || (getInitFnNameFor? env info.name).isSome
  || (getBuiltinInitFnNameFor? env info.name).isSome
  || (getExportNameFor? env info.name).isSome

/-- Returns the constant that a definition value eta-reduces to, when it only renames it. -/
def aliasTarget? (info : ConstantInfo) : Option Name := do
  let .defnInfo definition := info | none
  let .const target _ := definition.value.eta | none
  if isAuxiliaryOf info.name target || target == info.name then
    none
  else
    some target

/-- Collapses runs of whitespace in a docstring. -/
def collapseWhitespace (text : String) : String :=
  " ".intercalate ((text.split Char.isWhitespace).toStringList.filter (!·.isEmpty))

/-- Returns the source ranges that Lean recorded for a declaration. -/
def declarationRanges? (env : Environment) (name : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .exported) env name
  <|> declRangeExt.find? (level := .server) env name

/-- Returns the one-based line where a declaration starts. -/
def declarationLine (env : Environment) (name : Name) : Nat :=
  ((declarationRanges? env name).map (·.range.pos.line)).getD 0

/-- Reports whether Lean generated a declaration instead of a source command. -/
-- Batteries' `isAutoDecl` treats every private name as generated, so the driver applies it to the
-- user name. For a private type, the user name of a generated `casesOn`, `noConfusion` or `ctorIdx`
-- names a parent that the environment does not contain, so `isAutoDecl` misses it. Lean records
-- declaration ranges for source commands and not for these declarations.
def isGenerated (env : Environment) (name : Name) : Bool :=
  env.isAutoDecl (privateToUserName name) || (declarationRanges? env name).isNone

/-- Returns the hash and object count of a normalized definition value. -/
def valueKey (env : Environment) (info : ConstantInfo) : IO (Option (UInt64 × Nat)) := do
  let .defnInfo _ := info | return none
  let some value := normalizedValue env info | return none
  return some (value.hash, ← value.numObjs)

/-- Reports whether a type has a sort other than `Prop` as its final codomain. -/
def isTypeLevel (type : Expr) : Bool :=
  match type.getForallBody with
  | .sort level => level != .zero
  | _ => false

/-- Adds the declarations that a combinator attribute registers for parser combinators. -/
def addCombinatorTargets (env : Environment) (targets : NameSet)
    (combinator : ParserCompiler.CombinatorAttribute)
    : NameSet :=
  (combinator.ext.getState env).foldl (fun targets _ target => targets.insert target) targets

/-- Lists the formatters and parenthesizers that the combinator attributes register. -/
-- Their types end in a monad application, not in `Formatter` or `Parenthesizer`, so
-- `isRegistration` does not see them.
def combinatorTargets (env : Environment) : NameSet :=
  let attributes :=
    #[
      unsafe PrettyPrinter.combinatorFormatterAttribute,
      unsafe PrettyPrinter.combinatorParenthesizerAttribute
    ]
  attributes.foldl (addCombinatorTargets env) {}

/-- Returns the structure information of a declaration that is a structure and not a class. -/
def plainStructure? (env : Environment) (name : Name) : Option StructureInfo :=
  if isClass env name then none else getStructureInfo? env name

/-- Lists the fields that a structure itself declares, without the fields that hold its parents. -/
def declaredFields (env : Environment) (info : StructureInfo) : Array Name :=
  info.fieldNames.filter fun field => (isSubobjectField? env info.structName field).isNone

/-- Records the facts of one declaration. -/
def declarationFacts (env : Environment) (combinators : NameSet) (module : Name)
    (info : ConstantInfo)
    : IO DeclFacts := do
  let name := info.name
  let body := info.type.getForallBody
  let proof := (info.value? (allowOpaque := true)).map lambdaBody
  let doc ← findDocString? env name
  let structure? := plainStructure? env name
  return {
    name
    module
    kind := declKind info
    auto := isGenerated env name
    projectionOrConstructor := env.isProjectionFn name || env.isConstructor name
    isInstance := Meta.isInstanceCore env name
    registration := isRegistration env info || combinators.contains name
    proposition := info.isTheorem || body == .sort .zero
    typeLevel := isTypeLevel info.type
    uses := ← declarationUses env info
    valueKey := ← valueKey env info
    reflexivity :=
      info.isTheorem
      && ((proof.bind (·.getAppFn.constName?)).map reflexivityProofs.contains).getD false
    simpLemma := (Meta.simpExtension.getState env).lemmaNames.contains (.decl name)
    aliasOf := aliasTarget? info
    doc := doc.map collapseWhitespace
    line := declarationLine env name
    fields := (structure?.map (declaredFields env)).getD #[]
    parents := (structure?.map (·.parentInfo.map (·.structName))).getD #[]
  }

/-- The facts that one import group produces in its child process. -/
structure GroupFacts where
  /-- The facts of the declarations of the linted modules that earlier phases left out. -/
  facts : Array DeclFacts
  /-- The linted modules that the group imports. -/
  covered : Array Name
  /-- The linted modules that the group loads at run time, if it is an executable or a production
  library root. -/
  runtime : Array Name
  /-- The constants that the `main` definition of an executable root mentions. -/
  seeds : Array Name
deriving ToJson, FromJson

/-- The facts that the import groups have produced so far. -/
structure Collection where
  /-- The facts of each declaration of a linted module. -/
  facts : Std.HashMap Name DeclFacts := {}
  /-- The linted modules that some group has imported. -/
  covered : Std.HashSet Name := {}
  /-- The linted modules that an executable or the production library loads at run time. -/
  runtime : Std.HashSet Name := {}
  /-- The constants that the executable `main` definitions mention. -/
  seeds : Array Name := #[]
  /-- The scope of each linted module. -/
  scopes : Std.HashMap Name Scope := {}

/-- Adds the facts of one group to the collection and keeps the facts that earlier groups recorded. -/
def Collection.merge (collection : Collection) (group : GroupFacts) : Collection :=
  {
    -- Attributes such as `simp` or `instance` can come from later modules, so the facts of a
    -- declaration depend on the group; the first group that imports its module decides them.
    facts :=
      group.facts.foldl (fun facts entry => facts.insertIfNew entry.name entry) collection.facts
    covered := group.covered.foldl Std.HashSet.insert collection.covered
    runtime := group.runtime.foldl Std.HashSet.insert collection.runtime
    seeds := collection.seeds ++ group.seeds
    scopes := collection.scopes
  }

/-- Returns the module that defines a declaration. -/
def declarationModule? (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index.toNat]?

/-- Returns the uses of the `main` definition of the module, if the module is an executable root. -/
def executableSeeds (env : Environment) (module : Name) (executable : Bool) : IO (Array Name) := do
  -- Test modules also define `main`, which must not make production code reachable.
  let some main := env.find? `main | return #[]
  if executable && declarationModule? env `main == some module then
    declarationUses env main
  else
    return #[]

/-- Imports one module and records the facts of the linted modules that earlier phases left out. -/
def collectGroup (linted skipped : Std.HashSet Name) (module : Name) (executable runtime : Bool)
    : IO GroupFacts := do
  -- `importModules` clears this flag when it finishes.
  unsafe enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  let combinators := combinatorTargets env
  let mut facts := #[]
  for (name, info) in env.constants.map₁ do
    let some owner := declarationModule? env name | continue
    if name == `main || !linted.contains owner || skipped.contains owner then
      continue
    facts := facts.push (← declarationFacts env combinators owner info)
  let covered := env.header.moduleNames.filter linted.contains
  return {
    facts
    covered
    runtime := if runtime then covered else #[]
    seeds := ← executableSeeds env module executable
  }

/-- The role of an import group when collecting environment facts. -/
inductive GroupKind where
  /-- An executable root whose `main` seeds reachability and whose modules load at run time. -/
  | executable
  /-- A production library root whose modules load at run time. -/
  | runtime
  /-- Any other module imported only to collect declaration facts. -/
  | other
deriving BEq, Inhabited, Repr

/-- Encodes a `GroupKind` as the CLI token passed to a child process. -/
def GroupKind.toString : GroupKind → String
  | .executable => "executable"
  | .runtime => "runtime"
  | .other => "other"

/-- Parses a CLI `GroupKind` token, failing explicitly on invalid inputs. -/
def GroupKind.ofString : String → Except String GroupKind
  | "executable" => .ok .executable
  | "runtime" => .ok .runtime
  | "other" => .ok .other
  | raw => .error s!"unknown import group kind `{raw}`"

/-- Reads the request that the driver writes for its child processes. -/
def readRequest (requestPath : System.FilePath) : IO Request := do
  IO.ofExcept <| Json.parse (← IO.FS.readFile requestPath) >>= fromJson? (α := Request)

/-- Collects one import group for the parent process and prints its facts as JSON. -/
def collectChild (requestPath : System.FilePath) (kind : GroupKind) (module : Name)
    (skipped : Array Name)
    : IO Unit := do
  initSearchPath (← findSysroot)
  let request ← readRequest requestPath
  let linted := request.moduleNames.foldl Std.HashSet.insert {}
  let skippedSet := skipped.foldl Std.HashSet.insert {}
  let group ← collectGroup linted skippedSet module (kind == .executable) (kind != .other)
  IO.println (toJson group).compress

/-- Imports one group, given as its kind and module, in a child process that frees the imported
environment when it exits. The child is the driver: `prosys-lint collect <request> <kind> <module>
<skipped>`. -/
def collectInChild (driver : IO.Process.SpawnArgs) (requestPath : System.FilePath)
    (skippedPath : System.FilePath) (group : GroupKind × Name)
    : IO GroupFacts := do
  -- One process holds about 2 GB per imported environment, and freeing the imported regions is
  -- unsafe after initializers ran, so each group runs in its own process.
  let (kind, module) := group
  let arguments :=
    #["collect", requestPath.toString, kind.toString, module.toString, skippedPath.toString]
  let child ← IO.Process.output { driver with args := driver.args ++ arguments }
  if child.exitCode != 0 then
    throw
    <| IO.userError s!"collecting {module} failed with exit code {child.exitCode}:\n{child.stderr}"
  IO.ofExcept <| Json.parse child.stdout >>= fromJson? (α := GroupFacts)

/-- Starts the child process of one group on a dedicated thread, because the thread waits for it. -/
def startChild (driver : IO.Process.SpawnArgs) (requestPath : System.FilePath)
    (skippedPath : System.FilePath) (group : GroupKind × Name)
    : IO (Task (Except IO.Error GroupFacts)) :=
  IO.asTask (collectInChild driver requestPath skippedPath group) .dedicated

/-- Waits for the child process of one group and returns its facts or rethrows its error. -/
def waitChild (task : Task (Except IO.Error GroupFacts)) : IO GroupFacts := do
  IO.ofExcept (← IO.wait task)

/-- Splits an array into consecutive chunks of at most `chunkSize` elements. -/
def chunkGroups (chunkSize : Nat) (groups : Array (GroupKind × Name))
    : Array (Array (GroupKind × Name)) :=
  let size := max 1 chunkSize
  Id.run do
    let mut chunks := #[]
    let mut start := 0
    while start < groups.size do
      let stop := min (start + size) groups.size
      chunks := chunks.push (groups.extract start stop)
      start := stop
    return chunks

/-- Collects the groups of one phase in bounded concurrent child processes and merges them in order,
so that each declaration keeps the facts of the first group that imports its module. -/
def collectPhase (driver : IO.Process.SpawnArgs) (requestPath : System.FilePath) (jobs : Nat)
    (collection : Collection) (groups : Array (GroupKind × Name))
    : IO Collection := do
  if groups.isEmpty then
    return collection
  let skippedPath :=
    requestPath.withFileName s!"skipped-{← IO.Process.getPID}-{← IO.monoNanosNow}.json"
  IO.FS.writeFile skippedPath (toJson collection.covered.toArray).compress
  let collected ←
    try -- prosys-lint: allow E2 try-finally removes the skipped-module file without catching errors
      let mut collected : Array GroupFacts := #[]
      for batch in chunkGroups jobs groups do
        let tasks ← batch.mapM (startChild driver requestPath skippedPath)
        for task in tasks do
          collected := collected.push (← waitChild task)
      pure collected
    finally IO.FS.removeFile skippedPath
  return collected.foldl Collection.merge collection

/-- Pairs a library root with its kind: a production root loads its modules at run time. -/
def rootGroup (scopes : Std.HashMap Name Scope) (root : Name) : GroupKind × Name :=
  (if scopes[root]? == some .production then .runtime else .other, root)

/-- Imports the executable roots and the library roots, then every module that they leave out. -/
def collect (driver : IO.Process.SpawnArgs) (requestPath : System.FilePath) (jobs : Nat)
    (request : Request) : IO Collection := do
  let scopes := request.scopes
  let roots := request.executables.map (.executable, ·) ++ request.roots.map (rootGroup scopes)
  let collection ← collectPhase driver requestPath jobs { scopes } roots
  let rest := request.moduleNames.filter (!collection.covered.contains ·) |>.map (.other, ·)
  collectPhase driver requestPath jobs collection rest

/-- Returns the names that the start names reach through the facts of the linted declarations. -/
def closure (collection : Collection) (next : DeclFacts → Array Name) (start : Array Name)
    : Std.HashSet Name :=
  Id.run do
    let mut pending := start
    let mut seen : Std.HashSet Name := {}
    while !pending.isEmpty do
      let name := pending.back?.getD .anonymous
      pending := pending.pop
      if seen.contains name then
        continue
      seen := seen.insert name
      if let some facts := collection.facts[name]? then
        pending := pending ++ (next facts).filter (!seen.contains ·)
    return seen

/-- Returns the declarations that the executables and the runtime registrations reach. -/
def reachable (collection : Collection) : Std.HashSet Name :=
  let roots :=
    collection.facts.values.filter
      fun facts =>
        collection.runtime.contains facts.module && (facts.registration || facts.isInstance)
  closure collection (·.uses) (collection.seeds ++ (roots.map (·.name)).toArray)

/-- Returns the name that findings show for a declaration. -/
def displayName (name : Name) : String :=
  (privateToUserName name).toString

/-- Builds a finding for a declaration. -/
def finding (facts : DeclFacts) (rule detail message : String) : ModuleFinding :=
  (facts.module,
    { rule, line := facts.line, subject := s!"{displayName facts.name}|{detail}", message })

/-- Reports whether the configuration assigns the scope to the module that defines a declaration. -/
def Collection.inScope (collection : Collection) (scope : Scope) (facts : DeclFacts) : Bool :=
  collection.scopes[facts.module]? == some scope

/-- Reports whether a declaration is code that a person wrote, not a generated or registered one. -/
def isWritten (facts : DeclFacts) : Bool :=
  !facts.auto && !facts.projectionOrConstructor && !facts.isInstance && !facts.registration

/-- D1: reports production declarations that no executable or runtime registration reaches. -/
def unreachableDeclarations (collection : Collection) : Array ModuleFinding :=
  let reached := reachable collection
  collection.facts.values.toArray.filter
    (fun facts =>
      collection.inScope .production facts
      && isWritten facts
      && !facts.proposition
      && (facts.kind == .definition || facts.kind == .inductive)
      && !reached.contains facts.name)
  |>.map
      fun facts =>
        finding facts "D1" "unreachable"
          "No executable `main` or runtime registration reaches this declaration; remove it."

/-- Formats a partner declaration name, qualifying with module if display names collide. -/
def partnerLabel (own other : DeclFacts) : String :=
  let ownDisplay := displayName own.name
  let otherDisplay := displayName other.name
  if ownDisplay == otherDisplay then s!"{otherDisplay} ({other.module})" else otherDisplay

/-- Compares two declarations by display name, breaking ties by module and full name. -/
def memberBefore (left right : DeclFacts) : Bool :=
  let leftDisplay := displayName left.name
  let rightDisplay := displayName right.name
  if leftDisplay != rightDisplay then
    leftDisplay < rightDisplay
  else if left.module != right.module then
    left.module.toString < right.module.toString
  else
    left.name.toString < right.name.toString

/-- Pairs a group member with the smallest distinct declaration among the other members. -/
def withPartner (sorted : Array DeclFacts) (facts : DeclFacts) : Option (DeclFacts × String) :=
  (sorted.find? (·.name != facts.name)).map fun other => (facts, partnerLabel facts other)

/-- Lists, for each member of a group with at least two members, the smallest other member. -/
def partners (members : Array DeclFacts) : Array (DeclFacts × String) :=
  let sorted := members.qsort memberBefore
  members.filterMap (withPartner sorted)

/-- Adds a declaration to the group of its key. -/
def addToGroup {κ : Type} [BEq κ] [Hashable κ] (key : DeclFacts → Option κ)
    (groups : Std.HashMap κ (Array DeclFacts)) (facts : DeclFacts)
    : Std.HashMap κ (Array DeclFacts) :=
  match key facts with
  | some value => groups.alter value (fun bucket => some ((bucket.getD #[]).push facts))
  | none => groups

/-- Groups declarations by a key and keeps the groups with at least two members. -/
def groupsBy {κ : Type} [BEq κ] [Hashable κ] (key : DeclFacts → Option κ) (facts : Array DeclFacts)
    : Array (Array DeclFacts) :=
  let groups := facts.foldl (addToGroup key) {}
  groups.values.toArray.filter (·.size > 1)

/-- Returns the value hash of a definition that rule D3 compares. -/
def duplicateKey (facts : DeclFacts) : Option UInt64 := do
  let (hash, objects) ← facts.valueKey
  if objects < duplicateMinimumObjects || facts.aliasOf.isSome then
    none
  else
    some hash

/-- D3: reports definitions whose normalized values are equal. -/
def duplicateDefinitions (collection : Collection) : Array ModuleFinding :=
  let candidates :=
    collection.facts.values.toArray.filter
      fun facts =>
        (collection.inScope .production facts || collection.inScope .tests facts)
        && isWritten facts
        && facts.kind == .definition
  groupsBy duplicateKey candidates
  |>.flatMap partners
  |>.map
      fun (facts, partner) =>
        finding facts "D3" s!"same value as {partner}"
          "Reuse one definition instead of keeping copies with the same value."

/-- Adds the constants that a declaration uses, except itself and the structures it extends. -/
def addUses (used : Std.HashSet Name) (facts : DeclFacts) : Std.HashSet Name :=
  facts.uses.filter (fun use => use != facts.name && !facts.parents.contains use)
  |>.foldl Std.HashSet.insert used

/-- D4: reports reflexivity theorems that no other declaration uses. -/
def unusedReflexivityTheorems (collection : Collection) : Array ModuleFinding :=
  let used := collection.facts.values.foldl addUses {}
  collection.facts.values.toArray.filter
    (fun facts =>
      (collection.inScope .production facts || collection.inScope .proofs facts)
      && !facts.auto
      && facts.reflexivity
      && !facts.simpLemma
      && !used.contains facts.name)
  |>.map
      fun facts =>
        finding facts "D4" "rfl theorem"
          "Remove the theorem that restates a definition, or use it in a proof."

/-- D5: reports production declarations that share one docstring. -/
def sharedDocstrings (collection : Collection) : Array ModuleFinding :=
  let candidates :=
    collection.facts.values.toArray.filter
      fun facts =>
        collection.inScope .production facts && !facts.auto && !facts.projectionOrConstructor
  groupsBy (·.doc) candidates
  |>.flatMap partners
  |>.map
      fun (facts, partner) =>
        finding facts "D5" s!"docstring shared with {partner}"
          "Write a docstring that describes this declaration instead of copying another one."

/-- E5: reports production definitions that only rename another constant. -/
def aliasDefinitions (collection : Collection) : Array ModuleFinding :=
  collection.facts.values.toArray.filterMap
    fun facts => do
      let target ← facts.aliasOf
      unless collection.inScope .production facts && isWritten facts && !facts.typeLevel do
        none
      return finding facts "E5" s!"alias of {displayName target}"
        "Call the target directly instead of adding a wrapper with the same behavior."

/-- The number of fields from which a structure repeats another one that has all of them. -/
def repeatedFields : Nat := 3

/-- The number of shared fields from which two structures repeat each other. -/
def sharedFields : Nat := 5

/-- A structure with the fields and ancestors that rule D12 compares. -/
structure DataType where
  /-- The facts of the structure. -/
  facts : DeclFacts
  /-- The facts of the structure and of every linted structure that it extends. -/
  lineage : Array DeclFacts
  /-- The field names, including the inherited ones. -/
  fields : Std.HashSet Name

/-- Collects the ancestors and the inherited fields of a structure. -/
def dataType (collection : Collection) (facts : DeclFacts) : DataType :=
  let names := closure collection (·.parents) #[facts.name]
  let lineage := names.toArray.filterMap (collection.facts[·]?) |>.filter (!·.fields.isEmpty)
  { facts, lineage, fields := Std.HashSet.ofArray (lineage.flatMap (·.fields)) }

/-- Reports whether a declaration is the data type or one of its ancestors. -/
def DataType.descendsFrom (type : DataType) (facts : DeclFacts) : Bool :=
  type.lineage.any (·.name == facts.name)

/-- Describes how a data type extends a structure that other declarations use. -/
def extension? (used : Std.HashSet Name) (type : DataType) : Option String := do
  let isUsedAncestor := fun (facts : DeclFacts) =>
    facts.name != type.facts.name && used.contains facts.name
  let ancestor ← (type.lineage.qsort memberBefore).find? isUsedAncestor
  return s!"extends {partnerLabel type.facts ancestor}"

/-- Describes how a data type repeats an unrelated one, unless the other one is reported. -/
def repetition? (type other : DataType) (earlier : Bool) : Option String := do
  let shared := type.fields.toArray.countP other.fields.contains
  if other.lineage.any type.descendsFrom then
    none
  else if shared >= repeatedFields && shared == type.fields.size
      && (earlier || shared < other.fields.size) then
    some s!"repeats the fields of {partnerLabel type.facts other.facts}"
  else if earlier && shared >= sharedFields && shared < type.fields.size
      && shared < other.fields.size then
    some s!"shares {shared} fields with {partnerLabel type.facts other.facts}"
  else
    none

/-- Reports whether a declaration implements an instance, such as a function that `deriving` adds. -/
def implementsInstance (collection : Collection) (facts : DeclFacts) : Bool :=
  (collection.facts[facts.name.getPrefix]?).any (·.isInstance)

/-- Reports the first way in which the data type at a position repeats another one. -/
def repeatedType? (types : Array DataType) (used : Std.HashSet Name) (entry : DataType × Nat)
    : Option ModuleFinding := do
  let (type, position) := entry
  let others := types.zipIdx.filter (·.2 != position)
  let detail ←
    extension? used type
    <|> others.findSome? fun (other, index) => repetition? type other (index < position)
  return finding type.facts "D12" detail
    "Use the existing structure, or merge the two, instead of declaring another one."

/-- D12: reports production structures that extend, repeat or largely share the fields of others. -/
def repeatedTypes (collection : Collection) : Array ModuleFinding :=
  let written :=
    collection.facts.values.toArray.filter
      fun facts => collection.inScope .production facts && isWritten facts
  let types :=
    written.filter (fun facts => !facts.proposition && !facts.fields.isEmpty)
    |>.qsort memberBefore
    |>.map (dataType collection)
  -- The functions of a derived instance mention its type even if no other code uses the type.
  let used := written.filter (!implementsInstance collection ·) |>.foldl addUses {}
  types.zipIdx.filterMap (repeatedType? types used)

/-- Reads the skipped module list written by the parent process. -/
def readSkipped (skippedPath : System.FilePath) : IO (Array Name) := do
  IO.ofExcept <| Json.parse (← IO.FS.readFile skippedPath) >>= fromJson? (α := Array Name)

/-- Writes the request for the child processes, then checks the environment rules. -/
def environmentFindings (driver : IO.Process.SpawnArgs) (requestPath : System.FilePath)
    (jobs : Nat) (request : Request) : IO (Array ModuleFinding) := do
  if let some directory := requestPath.parent then
    IO.FS.createDirAll directory
  IO.FS.writeFile requestPath (toJson request).compress
  let collection ← collect driver requestPath jobs request
  return unreachableDeclarations collection
    ++ duplicateDefinitions collection
    ++ unusedReflexivityTheorems collection
    ++ sharedDocstrings collection
    ++ repeatedTypes collection
    ++ aliasDefinitions collection

end ProsysLintDriver
