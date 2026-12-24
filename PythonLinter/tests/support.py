"""Helpers that write Python fixtures and run the rules on them."""

from __future__ import annotations

from pathlib import Path, PurePosixPath
from textwrap import dedent

from prosys_lint.config import PythonCode
from prosys_lint.python_rules import python_findings

ROOT = Path(__file__).resolve().parents[1]
# Rules about code that nothing uses. A fixture holds only the code under test, so nothing uses it.
USAGE_RULES = frozenset({"D13", "D14", "D15"})


def python_rule_findings(
    directory: Path, relative: str, source: str, tests: tuple[str, ...] = ("tests",)
) -> list[tuple[str, int, str]]:
    """Writes one Python file and returns its findings as (rule, line, subject)."""
    path = directory / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(dedent(source))
    code = PythonCode(tuple(PurePosixPath(test) for test in tests), ())
    findings = python_findings(directory, code, [PurePosixPath(relative)])
    return sorted(
        (item.rule, item.line, item.subject) for item in findings if item.rule not in USAGE_RULES
    )


def multi_file_findings(
    directory: Path,
    files: dict[str, str],
    tests: tuple[str, ...] = ("tests",),
) -> list[tuple[str, str, int, str]]:
    """Writes multiple Python files and returns findings as (path, rule, line, subject)."""
    findings = repository_findings(directory, files, tests)
    return [item for item in findings if item[1] not in USAGE_RULES]


def repository_findings(
    directory: Path,
    files: dict[str, str],
    tests: tuple[str, ...] = ("tests",),
    api: tuple[str, ...] = (),
) -> list[tuple[str, str, int, str]]:
    """Writes the files of a whole repository and returns the findings of every rule."""
    paths: list[PurePosixPath] = []
    for relative, source in sorted(files.items()):
        path = directory / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(dedent(source))
        paths.append(PurePosixPath(relative))
    code = PythonCode(tuple(PurePosixPath(test) for test in tests), (), api=api)
    findings = python_findings(directory, code, paths)
    return sorted((item.path, item.rule, item.line, item.subject) for item in findings)
