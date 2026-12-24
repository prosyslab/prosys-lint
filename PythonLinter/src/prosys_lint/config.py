"""Reads the `[python]` table of `prosys-lint.toml`; `lake lint` reads its `[[lean]]` tables."""

from __future__ import annotations

import tomllib
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

from prosys_lint.findings import PYTHON_RULES, LintError

CONFIGURATION_FILE = "prosys-lint.toml"


@dataclass(frozen=True)
class PythonCode:
    # Directories, relative to the repository, whose Python files are tests.
    tests: tuple[PurePosixPath, ...]
    # Glob patterns, relative to the repository, of Python files that no rule checks.
    exclude: tuple[str, ...]
    # Directories, relative to the repository, that hold the sources of imported packages.
    dependencies: tuple[PurePosixPath, ...] = ()
    # Dotted names of the modules and declarations that other repositories use.
    api: tuple[str, ...] = ()


@dataclass(frozen=True)
class Configuration:
    # The directory of the configuration file; finding paths are relative to it.
    root: Path
    code: PythonCode
    # Python rules that the repository does not check.
    ignore: frozenset[str]


def check_keys(table: dict[str, object], allowed: set[str], where: str) -> None:
    unknown = sorted(set(table) - allowed)
    if unknown:
        raise LintError(f"{where} has unknown keys: {', '.join(unknown)}")


def string_list(table: dict[str, object], key: str, where: str) -> tuple[str, ...]:
    value = table.get(key, [])
    if not isinstance(value, list) or not all(isinstance(item, str) and item for item in value):
        raise LintError(f"{where}: `{key}` must be a list of non-empty strings")
    return tuple(value)


def load_configuration(path: Path) -> Configuration:
    try:
        data = tomllib.loads(path.read_text())
    except (OSError, tomllib.TOMLDecodeError) as error:
        raise LintError(f"cannot read {path}: {error}") from error
    check_keys(data, {"python", "lean"}, str(path))
    table = data.get("python")
    if not isinstance(table, dict):
        raise LintError(f"{path} has no [python] table")
    check_keys(table, {"tests", "exclude", "dependencies", "api", "ignore"}, "[python]")
    tests = string_list(table, "tests", "[python]")
    if not tests:
        raise LintError("[python]: `tests` must name at least one test directory")
    ignore = frozenset(string_list(table, "ignore", "[python]"))
    unknown = sorted(ignore - PYTHON_RULES)
    if unknown:
        raise LintError(
            f"[python]: `ignore` names rules that the Python linter does not report: "
            f"{', '.join(unknown)}"
        )
    code = PythonCode(
        tuple(PurePosixPath(directory) for directory in tests),
        string_list(table, "exclude", "[python]"),
        tuple(
            PurePosixPath(directory) for directory in string_list(table, "dependencies", "[python]")
        ),
        string_list(table, "api", "[python]"),
    )
    return Configuration(path.resolve().parent, code, ignore)
