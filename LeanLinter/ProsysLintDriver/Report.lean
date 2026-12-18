import Lean.Data.Json

/-! The findings that the driver reports, and the allow comments that exempt a syntax finding. -/

namespace ProsysLintDriver

open System (FilePath)

/-- The rules that the Lean driver checks. -/
def leanRules : Array String :=
  #[
    "L1", "L2", "L3", "L4", "L5", "L7", "L8", "L9",
    "E1", "E2", "E3", "E4", "E5", "E6",
    "D1", "D3", "D4", "D5", "D9", "D10", "D11"
  ]

/-- The whole-program rules, the only rules whose exceptions are baseline entries. -/
def environmentRules : Array String :=
  #["D1", "D3", "D4", "D5", "E5"]

/-- One finding with the path of its source file. -/
structure PathFinding where
  /-- The catalog rule identifier, such as `L4`. -/
  rule : String
  /-- The source path, relative to the directory of the configuration file. -/
  path : String
  /-- The one-based source line. -/
  line : Nat
  /-- The containing declaration or command, then `|`, then the violating detail. -/
  subject : String
  /-- The explanation that the report shows. -/
  message : String
deriving BEq, Inhabited, Repr

/-- Identifies the findings that one baseline entry counts. -/
abbrev FindingKey := String × String × String

/-- Returns the path, rule and subject of a finding. -/
def PathFinding.key (finding : PathFinding) : FindingKey :=
  (finding.path, finding.rule, finding.subject)

/-- Formats a finding as one report line. -/
def PathFinding.format (finding : PathFinding) : String :=
  s!"{finding.path}:{finding.line}: {finding.rule} [{finding.subject}] {finding.message}"

/-- Orders findings by path, line and rule, as reports list them. -/
def PathFinding.before (left right : PathFinding) : Bool :=
  left.path < right.path
  || (left.path == right.path
    && (left.line < right.line || (left.line == right.line && left.rule < right.rule)))

/-- Replaces string literal contents with spaces, from the state inside or outside a literal. -/
def blankQuoted (quotes : List Char) : List Char → Option Char → Bool → List Char
  | [], _, _ => []
  | character :: rest, none, _ =>
    if quotes.contains character then
      ' ' :: blankQuoted quotes rest (some character) false
    else
      character :: blankQuoted quotes rest none false
  | character :: rest, some quote, escaped =>
    if escaped then
      ' ' :: blankQuoted quotes rest (some quote) false
    else if character == '\\' then
      ' ' :: blankQuoted quotes rest (some quote) true
    else if character == quote then
      ' ' :: blankQuoted quotes rest none false
    else
      ' ' :: blankQuoted quotes rest (some quote) false

/-- Lists every suffix of a list, longest first. -/
def suffixes : List Char → List (List Char)
  | [] => []
  | character :: rest => (character :: rest) :: suffixes rest

/-- Removes a prefix from a list, if the list starts with it. -/
def dropPrefix? (pre text : List Char) : Option (List Char) :=
  if pre.isPrefixOf text then some (text.drop pre.length) else none

/-- Removes a run of at least one whitespace character. -/
def dropSpaces? (text : List Char) : Option (List Char) :=
  if text.head?.any Char.isWhitespace then some (text.dropWhile Char.isWhitespace) else none

/-- Reads `prosys-lint: allow <ID> <reason>` after a comment marker and returns the rule. -/
def allowedRule? (afterMarker : List Char) : Option String := do
  let rest ← dropPrefix? "prosys-lint:".toList (afterMarker.dropWhile Char.isWhitespace)
  let rest ← dropPrefix? "allow".toList (rest.dropWhile Char.isWhitespace)
  let rest ← dropSpaces? rest
  let letter ← rest.head?
  guard (letter.isUpper)
  let digits := (rest.drop 1).takeWhile Char.isDigit
  guard (!digits.isEmpty)
  -- The reason must follow the rule, separated by whitespace.
  let reason ← dropSpaces? (rest.drop (1 + digits.length))
  guard (!reason.isEmpty)
  return String.ofList (letter :: digits)

/-- A comment syntax: the comment marker and the quote characters of its string literals. -/
structure CommentSyntax where
  /-- The characters that start a line comment. -/
  marker : List Char
  /-- The characters that open and close string literals, inside which no comment starts. -/
  quotes : List Char

/-- Lean comments: `--`, outside `"` string literals. -/
def leanComments : CommentSyntax :=
  { marker := "--".toList, quotes := ['"'] }

/-- TOML and Python comments: `#`, outside `"` and `'` string literals. -/
def hashComments : CommentSyntax :=
  { marker := "#".toList, quotes := ['"', '\''] }

/-- Reads the allow comment that a suffix of a line starts with. -/
def CommentSyntax.allowAt? (comments : CommentSyntax) (suffix : List Char) : Option String :=
  dropPrefix? comments.marker suffix >>= allowedRule?

/-- Reports whether the line carries an allow comment with a reason for the rule. -/
def CommentSyntax.allows (comments : CommentSyntax) (line rule : String) : Bool :=
  let code := blankQuoted comments.quotes line.toList none false
  (suffixes code).filterMap comments.allowAt? |>.contains rule

/-- Returns the one-based line, or an empty string when the number lies outside the source. -/
def lineText (lines : Array String) (number : Nat) : String :=
  if number == 0 then "" else lines[number - 1]?.getD ""

/-- Splits a source into lines, after replacing Windows line endings. -/
def sourceLines (source : String) : Array String :=
  (source.replace "\r\n" "\n").splitOn "\n" |>.toArray

/-- Returns the path relative to a directory, with `..` for the parts outside it. -/
def relativePath (path directory : FilePath) : String :=
  let target := path.normalize.components
  let origin := directory.normalize.components
  let common := (target.zip origin).takeWhile (fun pair => pair.1 == pair.2) |>.length
  "/".intercalate (List.replicate (origin.length - common) ".." ++ target.drop common)

end ProsysLintDriver
