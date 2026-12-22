# Repository Agent Instructions

## Purpose

prosys-lint checks Lean 4 and Python repositories against one rule catalog. `README.md` describes the
rules, the configuration and how each linter runs. Keep it consistent with the implementation.

The repository holds two independent packages, each with its sources and tests in its own directory:

- `LeanLinter/` is the Lake package of the Lean linter, written in Lean:
  - `ProsysLint/` is the plugin with the syntax rules. It imports only Lean core and Batteries.
  - `ProsysLintDriver/` and `ProsysLintMain.lean` are the `prosys-lint` executable, which `lake lint`
    runs as the lint driver. It resolves the modules with Lake, runs the plugin, checks the
    whole-program rules and compares the findings with the baseline.
  - `ProsysLintTests/` holds the Lean tests, which `lake test` runs.
- `PythonLinter/` is the Python package of the Python linter, written in Python. Its sources live in
  `src/prosys_lint/` and its tests in `tests/`.

The repository root holds only the documentation and the shared settings: `README.md`, this file,
`.gitignore`, `.pre-commit-config.yaml`, the `Makefile` and `prosys-lint.toml`, which configures the
check of this repository.

Each package reads only its own section of `prosys-lint.toml`: `[[lean]]` for the Lake package and
`[python]` for the Python package. Neither package calls the other.

## Rules for changes

1. This repository must pass its own rules. `make check` runs the Lean and Python tests, `lake lint`,
   ruff and the Python linter.
2. A rule that both linters check (L5, L7, E2, D12) changes in both packages in one commit, together with
   the catalog in `README.md`.
3. Never duplicate a helper, type or rule. Search the repository first.
4. Use `try` and `try`/`except` only at external boundaries (files, processes, parsing), around the
   smallest operation, and catch specific exceptions. Do not add fallbacks that hide a root cause.
5. Add no behavioral heuristic without the user's approval.
6. Use the repository `tmp/` directory for temporary files, never `/tmp`.

## Tests

1. Tests are realistic and able to catch a bug. Do not add contrived tests.
2. A one-line comment above each test states its intention.
3. `pytest.raises` names the expected message with `match=`.

## Commits

Use `[Subject] <verb-first description>`. `Subject` is one short word starting with an uppercase
letter; the description starts with a lowercase verb. Write the message in English, with a body of 3–4
sentences about the problem and its resolution. Create commits only when the user asks.
