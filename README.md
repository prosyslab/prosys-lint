# prosys-lint

prosys-lint checks Lean 4 and Python repositories.
The rules target code that hides failures, dead or copied code, and weak tests.

This repository holds linters for each language:

- `LeanLinter/` holds the Lean linter, a Lake package written in Lean. `lake lint` runs its
  `prosys-lint` executable as the lint driver of a package. The driver loads the `ProsysLint` plugin
  into `lean`, checks the whole program and runs Batteries' linters.
- `PythonLinter/` holds the Python linter, a Python package written in Python. Its `prosys-lint`
  command parses the Python files of a repository with `ast`.

## Use in a project

### Lean

1. Require the Lake package and set it as the lint driver in `lakefile.toml`:

   ```toml
   lintDriver = "«prosys-lint»/«prosys-lint»"

   [[require]]
   name = "prosys-lint"
   git = "https://github.com/prosyslab/prosys-lint"
   rev = "<commit>"
   subDir = "LeanLinter"
   ```

   In `lakefile.lean`, write `lintDriver := "«prosys-lint»/«prosys-lint»"` in the `package`
   declaration. Lake reads the value as a Lean name, so the guillemets must enclose each part that
   contains `-`. Without them, Lake reports an unknown executable.
2. If the package lies in a subdirectory of the repository, pass the configuration at the repository
   root to the driver:

   ```toml
   lintDriverArgs = ["--config", "../prosys-lint.toml"]
   ```

3. Run `lake lint` in the package directory.

| Command | Effect |
| --- | --- |
| `lake lint` | Runs the configured layers and compares the findings with the baseline |
| `lake lint -- --layers lean,environment` | Runs only the named layers; baseline entries count only when the environment layer runs |
| `lake lint -- --no-baseline` | Requires zero findings |
| `lake lint -- baseline` | Rewrites the baseline from the current environment findings |

`--jobs` sets the number of module processes that run at a time. The default is the number of
hardware threads. `lake lint` exits with these codes:

- 1 on a finding that the baseline does not list, on a stale baseline entry or on a failed Batteries
  module;
- 2 on an invalid configuration or a failed build.

### Python

1. Install the Python package from the `PythonLinter/` directory as a development dependency. With
   uv, add `prosys-lint` to a dependency group and name its source in `pyproject.toml`:

   ```toml
   [tool.uv.sources]
   prosys-lint = { git = "https://github.com/prosyslab/prosys-lint", rev = "<commit>", subdirectory = "PythonLinter" }
   ```

   With pip, write the direct reference
   `prosys-lint @ git+https://github.com/prosyslab/prosys-lint@<commit>#subdirectory=PythonLinter`.
2. Run `prosys-lint` in the repository root. `--config` names another configuration file.

The Python linter checks the tracked and untracked Python files that Git does not ignore. It exits
with 1 on a finding and with 2 on an invalid configuration or a Python file that it cannot parse.

### pre-commit

A repository runs both linters in local hooks of its `.pre-commit-config.yaml`, with the tools that
its development environment installs. For example:

```yaml
- repo: local
  hooks:
    - id: prosys-lint-python
      name: prosys-lint (Python rules)
      entry: uv run --locked prosys-lint
      language: system
      pass_filenames: false
      always_run: true
    - id: prosys-lint-lean
      name: prosys-lint (Lean rules)
      entry: bash -c 'cd <package directory> && exec lake lint'
      language: system
      pass_filenames: false
      always_run: true
```


## Rules

The configuration assigns each Lean module to one scope: `production`, `tests` or `proofs`. Python
files below the configured test directories are tests; the other Python files are production code.

The Lean linter checks the rules in three layers:

- `lean`: the plugin checks each command while the driver elaborates the module again, and the
  driver checks L9 on the Lake targets;
- `environment`: the driver imports the compiled modules and checks the whole program;
- `batteries`: Batteries' `runLinter` checks each module of the default targets.

| ID | Rule | Linter | Scope | Exception |
| --- | --- | --- | --- | --- |
| L1 | No `partial def` | Lean (`lean`) | all | allow comment |
| L2 | No `import all` | Lean (`lean`) | all | allow comment |
| L3 | No term or tactic `match` inside a `match`, no `fun` or `·` function inside a `fun` | Lean (`lean`) | all | allow comment |
| L4 | No panicking operation: identifiers ending in `!`, `xs[i]!`, `panic!`, `unreachable!`, `assert!` | Lean (`lean`) | production | allow comment |
| L5 | Tests do not use the system temporary directory | Lean (`lean`), Python | tests | allow comment |
| L6 | `pytest.raises` names the expected message with `match=` | Python | tests | allow comment |
| L7 | A one-line `--` or `#` comment stands immediately above each test | Lean (`lean`), Python | tests | allow comment |
| L8 | No `fun x => x` | Lean (`lean`) | all | allow comment |
| L9 | Production and proof libraries, and executables whose root module has one of these scopes, set `leanOptions = {warningAsError = true}` | Lean (`lean`) | production, proofs | allow comment in the Lake configuration |
| L10 | No complexity-evasion expressions: nested or callable ternaries, ternary augmented assignment with an empty collection/string branch, conditional empty-dict `**{}` unpacking, single-element tuple comprehension binding, nested lambdas, multi-call tuple lambdas, identity or bare-name zero-arg eta-reducible lambdas, or lambda default arguments | Python | production | allow comment |
| L11 | No nested `def` inside a loop, nested at function depth 2+ (excluding returned decorator factories), or mutating outer locals with `nonlocal` | Python | production | allow comment |
| L12 | No bare `# noqa`, unreasoned `# noqa`, `# noqa` for complexity/import-cycle rules (`PLR0911`–`PLR0915`, `PLC0415`), or trailing comment-only EOF section banners | Python | production | allow comment |
| L13 | No access to a private member (`_name`) outside the class that declares or inherits it, except through `self`, `cls`, `super()` or `type(...)` and for documented names such as `os._exit`. Imports of private names are not checked | Python | production | allow comment |
| E1 | No `Except.toOption`, `Except.toBool`, `Except.isOk`, `.error _` alternatives, `if let .ok` or `let .ok ... \|` | Lean (`lean`) | production | allow comment |
| E2 | `try` (in `do` blocks and as a term) and broad Python `except` only at reviewed boundaries | Lean (`lean`), Python | production (Lean), all (Python) | allow comment |
| E3 | Lean failure assertions check the diagnostic: no negated `isOk` or `toBool`, no `.error _` alternative, no `if e.isOk then throw`, no `e.toOption.isNone` | Lean (`lean`) | tests | allow comment |
| E4 | `Array.all` and `List.all` sit in a conjunction with a size query or a negated emptiness query | Lean (`lean`) | tests | allow comment |
| E5 | No definition whose value eta-reduces to another constant | Lean (`environment`) | production | baseline entry with `reason` |
| E6 | No definition parameter named `_x` | Lean (`lean`) | production | allow comment |
| E7 | No silent exception swallowing: no `except ...: pass`/`continue`/`...`, `contextlib.suppress`, or `shutil.rmtree(..., ignore_errors=True)` | Python | production | allow comment |
| E8 | No redundant, shadowed, duplicate, no-op re-raising, or catch-and-filter `except` handlers | Python | production | allow comment |
| E9 | No speculative 3-arg constant `getattr`, `object.__setattr__`/`object.__new__` outside object lifecycle dunders, `**x.__dict__` unpacking, or `isinstance(x, (int, float))` without a `bool` guard | Python | production | allow comment |
| E10 | No `assert` statements in production code (outside `if TYPE_CHECKING:`) | Python | production | allow comment |
| D1 | Every definition and type that is not a proposition is reachable from a production executable's `main` or a runtime registration | Lean (`environment`) | production | baseline entry with `reason` |
| D3 | No two definitions with the same normalized value | Lean (`environment`) | production, tests | baseline entry with `reason` |
| D4 | No `rfl` theorem that no declaration uses | Lean (`environment`) | production, proofs | baseline entry with `reason` |
| D5 | No docstring shared by two declarations | Lean (`environment`) | production | baseline entry with `reason` |
| D6 | No duplicate normalized function/method bodies, duplicate non-trivial docstrings across distinct declarations, or duplicate `Protocol` definitions | Python | production | allow comment |
| D7 | No unused `TypeVar`/`ParamSpec`/`TypeVarTuple`, zero-arg constant-returning functions, public-as-private import aliases, mixed or split imports, class fields after methods, uninitialized `self.x: T` in `__init__`, undeclared dataclass attributes assigned in methods, empty `Field()`, or legacy `(str, Enum)` | Python | production | allow comment |
| D8 | No tautological or redundant idioms: `a == b or a.is_relative_to(b)`, `.decode().encode()` round-trips, `x = y if c else x`, `x if x else y`, `json.dumps` on plain string literals, redundant collection wraps (`*tuple(gen)`, `join(tuple(gen))`, `len([...])`, `set(frozenset(...))`), `model_validate_json(json.dumps(...))`, comprehension shadowing a parameter, assign-then-return, tautological `next(...).attr`, unused `enumerate` element on sized sequences, or exhaustive `Enum` membership checks on typed enum values | Python | production | allow comment |
| D9 | No `Array.size` of `Array.filter`, including field and pipe notation | Lean (`lean`) | production | allow comment |
| D10 | No `Std.HashMap.insert m k ((m.getD k #[]).push v)`, including `m[k]?.getD #[]` and pipe notation | Lean (`lean`) | production | allow comment |
| D11 | No `Array.toList` followed by `List.eraseDups` and `List.length` solely to count distinct entries | Lean (`lean`) | production | allow comment |
| D12 | No data type that repeats another one: it extends a type in use and adds fields, another type has all of its three or more field names, or it shares five or more field names with another type | Lean (`environment`), Python | production | baseline entry with `reason` (Lean), allow comment (Python) |
| D13 | Every function, class and constant at the top level of a module is used: code that runs reaches it by name, or `api` names it. A use in a test does not count | Python | production | allow comment |
| D14 | Production code reads every field of a dataclass, unless it reads the objects as a whole, for example with `asdict` | Python | production | allow comment |
| D15 | Some production call passes each optional parameter, and some call, in production or in a test, relies on each default | Python | production | allow comment |

For D9, use `xs.countP predicate` when the filter covers the full array. If the filter supplies
`start` or `stop`, count directly over that same range. For D10, update the bucket once with
`m.alter k (fun bucket => some ((bucket.getD #[]).push v))`. For D11, use
`(Std.HashSet.ofArray xs).size` when hashing agrees with equality. Keep `eraseDups` when callers
need the ordered elements.

The collection rules inspect elaborated expressions and their source ranges. D10 checks the exact
map and key expressions and the standard `Std.HashMap` instance for bracket notation. Unrelated
methods with the same names do not trigger these rules. Tools that already collect Lean information
trees can import `ProsysLint.CollectionRules` and call
`ProsysLint.collectionFindings stx fileMap context trees` to apply these checks to production commands.

D12 compares field names, including inherited ones, and not field types. Its data types are the Lean
structures that are neither classes nor propositions, and the Python classes that declare annotated
fields and neither define `__init__` nor derive from `Protocol`. A type is in use if production code
mentions it outside base lists and instances; an imported Python type always is. D12 does not
compare the fields of a type with those of its ancestors or of types with a common ancestor. The
Lean linter compares the production modules of one Lake package. The Python linter also compares
with the packages that `dependencies` names, and reports only the types of the repository.

To fix a D12 finding, add the fields to the existing type, merge the two types or hold the existing
type in a field. Write an exception if both types must exist, for example because one of them is a
file format.

D6 compares the text of two bodies and what the names of the module stand for in them. Two functions
that read different constants of the same name, or the `__file__` of different modules, are not
duplicates.

D13, D14 and D15 compare names and not types, so D13 and D14 miss an unused name that equals a used
one.

- D13 starts from the statements at the top level of the production modules and follows names through
  the declarations that they reach. Names in annotations count, and so do strings that are a dotted
  name or contain Python code with an import. A plain import does not count, but a re-export does:
  one in an `__init__.py` or an `api` module, or one of the form `import name as name`. D13 skips
  names such as `__version__` and `pytest_configure`, definitions with a decorator that can register
  them, and classes that a base class registers.
- D14 skips the types whose objects code may read as a whole. A module does so if it uses `asdict`,
  `astuple`, `fields`, `vars`, `TypeAdapter`, `__dict__` or a function that passes its parameter on to
  one of these. Then D14 skips the types that the module mentions and the types that these names lead
  to: results of functions, values of constants, fields, bases and subclasses. A function without an
  annotation of its result leads to every type that it mentions. D14 also skips classes with a base
  outside the repository, such as Pydantic models, and dataclasses with `order=True` or with a
  decorator that can read the fields.
- D15 checks a function or method only if its name has one definition and every mention of it is a
  call with visible arguments. It skips functions that a module calls when it runs as a script,
  methods of classes with a base outside the repository, functions with a decorator that can register
  them, and names with two leading underscores such as `__init__`. A method that calls its own name on
  another object, such as `child.render(depth + 1)`, may call itself or an object that it wraps. Such
  a call prevents a finding, but D15 needs another call to report the method.

To fix a D13 finding, delete the declaration together with the tests that only test it. To fix a D14
finding, delete the field and the code that fills it. Write an exception if the field decides whether
two objects are equal or if only their `repr` shows it. To fix a D15 finding, replace the parameter by
its default value, or let the caller that owns the value pass it; if every call passes it, remove the
default.

### Exceptions

- An allow comment on the reported line exempts the findings of one rule on that line. Its reason
  must not be empty:
  - `-- prosys-lint: allow <ID> <reason>` in Lean and in `lakefile.lean`;
  - `# prosys-lint: allow <ID> <reason>` in Python and in `lakefile.toml`.
- The reported line is the line that the linter prints:
  - for L2, the `import` line;
  - for L7, the first line of the test case: the first decorator in Python, and the docstring line
    of a `#guard_msgs` in Lean;
  - for L9, the `name = "..."` line of the target in `lakefile.toml`, or the line that declares the
    target in `lakefile.lean`.
- An environment finding takes a baseline entry with a non-empty `reason` instead. The baseline
  accepts no other rule.
- Batteries linters take Batteries' own exceptions, such as the `nolint` attribute.
- The plugin registers no options, so `set_option` cannot switch a rule off. A repository turns a rule
  off with `ignore` in the configuration.

## Configuration

Both linters read `prosys-lint.toml` in the working directory, or the file that `--config` names.
Paths in the file are relative to its directory. So are the paths in the findings and in the
baseline entries.

```toml
# Read by the Python linter. Omit the table in a repository without Python code.
[python]
# Directories whose Python files are tests.
tests = ["tests"]
# Optional: fnmatch patterns of Python files that no rule checks.
exclude = ["tests/data/*"]
# Optional: source directories of imported packages, such as Git submodules, for rule D12.
dependencies = ["benchmark/src"]
# Optional: modules and declarations that other repositories use, for rules D13, D14 and D15. The
# name of a module, as imports write it, covers all its declarations and those that it imports from
# other modules.
api = ["package.api", "package.records.Record"]
# Optional: Python rules that this repository does not check.
ignore = []

# Read by the Lean linter: one table per Lake package.
[[lean]]
# The directory of the package's Lake configuration.
root = "."
# Module roots per scope.
production = ["App", "Main"]
tests = ["AppTests"]
proofs = ["AppProof"]
# Optional: the baseline file. The default is prosys-lint-baseline.json in the package directory.
baseline = "prosys-lint-baseline.json"
# Optional: Lean rules that this package does not check.
ignore = []
# Optional, true by default: run the environment layer on this package.
environment = true
# Optional, true by default: run Batteries' linters on this package.
batteries = true
```

The Lean driver uses the `[[lean]]` table whose `root` is the directory of the package that runs
`lake lint`. A module root is one of the following:

- a `lean_lib` with `globs = ["NAME.*"]`. It adds the module `NAME` and every module below `NAME/`;
- a `lean_lib` without `globs` and `roots`. It adds the module `NAME`;
- the `root` of a `lean_exe`. It adds that module, whose source may lie outside the package directory
  through `srcDir`.

The driver supports `lakefile.toml` and `lakefile.lean`. D1 starts from the production executables,
whose root module has the production scope. The `main` of a test executable keeps no code alive.

## Baseline workflow

The baseline holds the reviewed exceptions of the environment rules of one Lake package.

- A new finding fails `lake lint`. Fix it, or write the exception of its rule.
- A baseline entry without a finding also fails the check. Run `lake lint -- baseline` to remove it.
- `lake lint -- baseline` rewrites the baseline from the current environment findings and keeps each
  `reason`. It records no syntax finding. It fails in these cases:
  - a finding still needs a fix or an allow comment;
  - a new entry still needs a `reason`;
  - the configuration turns the environment layer off.
- Write the reason into each new entry, then review the diff of the baseline like code.
- The key of an entry is the path, the rule and the subject. The subject contains the declaration
  name or, for other commands, the command kind and a hash of the command text. Line numbers are not
  part of the key, and two entries with one key add up.

## How the Lean linter runs

`lake lint` builds the driver and runs it in the package directory. Lake passes its own environment:
`LAKE` and `LEAN` name the tools, and `LEAN_PATH` names the build outputs of the workspace. The driver
does these steps:

1. It loads the Lake workspace and resolves the configured module roots.
2. It builds the targets of the linted modules with `$LAKE build`.
3. It builds and locates the plugin and `runLinter` with `$LAKE query`.
4. It runs the layers.

### Plugin

- For each linted module, the driver copies Lake's setup `.lake/build/ir/<module>.setup.json` to
  `.lake/build/prosys-lint/<module>/setup.json` and adds the plugin. Then it runs
  `$LEAN <file> --setup <copy>`, which writes no build output. Up to `--jobs` modules run at a time,
  with one progress line per module.
- The driver passes the scope of the module in `PROSYS_LINT_SCOPE` and the findings directory in
  `PROSYS_LINT_OUTPUT`. The plugin lints nothing without a scope.
- A module runs again only when its key changes. The key consists of Lake's input hash `depHash`, the
  hash of the plugin library and the scope of the module. `.lake/build/prosys-lint/<module>/inputs.key`
  stores the key of the last successful run. The first run elaborates every linted module, so it also
  runs `#eval` tests again.
- Lean lints commands on separate tasks, so each command with findings writes its own file. At the end
  of the input, the module linter writes `done.json` with these contents:
  - the FNV-1a hash of the source;
  - the findings of the module header (L2);
  - the test cases without an intent comment (L7).
- The driver accepts a module only when the hash in `done.json` matches the current source.
- Lean runs command linters on the inner command of `#guard_msgs in`, never on the wrapper. So the
  module linter checks L7 over the top-level commands, where the wrapper carries the comment.
- The plugin writes nothing in the editor (`Elab.inServer`). The editor checks a file again from the
  edit point on, so its findings would replace the complete findings of a lint run.

### Environment layer

- The driver starts copies of itself as child processes, which import the compiled modules with the
  `LEAN_PATH` of `lake lint`.
- Executables with clashing `main` definitions cannot share one environment. So each child imports
  one executable root or one library root, and a last child imports the modules that these groups
  leave out. One imported environment can take gigabytes, so no process imports two groups.
- D1 starts from the `main` definitions of the production executables, and from declarations in the
  modules that a production executable or library loads at run time:
  - parsers, elaborators, macros, formatters, parenthesizers and syntax categories;
  - the targets of `@[combinator_formatter]` and `@[combinator_parenthesizer]`;
  - initializers, exports and instances.
- D3 compares hashes of values whose universe parameters are renamed by position and whose own
  matchers and helpers are inlined three levels deep. It ignores values with fewer than 30 Lean
  objects.

### Batteries layer

The driver builds the default targets, then runs `runLinter --no-build <module>` for each module of
the default targets. Up to `--jobs` modules run at a time.

## Limits

- D1 cannot see names that code builds from strings at run time.
- Instances are D1 roots, so a dead type with a derived instance stays reachable.
- D13 does not see a console script that only the package metadata names, a constant that only a
  framework reads, a name that code builds at run time, or a use in a file that `exclude` names. List
  such declarations in `api`. It does not check names that a tuple assignment binds or that are
  declared below `if`, `try` or `with`.
- D14 does not see that code outside the repository reads an object as a whole, for example `print`, a
  JSON encoder such as `orjson` or a web framework that gets the object as a result. It also loses an
  object that code stores in an attribute without an annotation, or that a function passes to a
  callback, if another module reads it as a whole and does not mention its type.
- D15 does not see a call by code outside the repository, for example `contextlib.closing` calling
  `close()`. Write an exception for a parameter that such a protocol needs.
- E4 accepts a size query of any collection in the conjunction, not only of the receiver of `all`.

## Development

This repository must pass its own rules, which `prosys-lint.toml` at the repository root
configures. `make check` runs these commands:

- `lake test` in `LeanLinter/`: the Lean tests in `LeanLinter/ProsysLintTests/`. `lake test -- <text>`
  runs the tests whose names contain the text.
- `uv run pytest` in `PythonLinter/`: the Python tests in `PythonLinter/tests/`.
- `lake lint` in `LeanLinter/`, ruff, and `uv run prosys-lint --config ../prosys-lint.toml` in
  `PythonLinter/`: the checks of this repository.

The tests create their temporary files below the `tmp/` directory of their linter.
