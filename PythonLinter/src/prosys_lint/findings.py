"""Python rule findings and the allow comments that exempt one of them."""

from __future__ import annotations

import ast
import re
from collections.abc import Callable
from dataclasses import dataclass

ReportCallback = Callable[[str, ast.AST | None, str, str, int | None], None]

# The rules of the catalog that the Python linter reports; `lake lint` reports the Lean rules.
PYTHON_RULES = frozenset(
    {
        "L5",
        "L6",
        "L7",
        "L10",
        "L11",
        "L12",
        "E2",
        "E7",
        "E8",
        "E9",
        "E10",
        "D6",
        "D7",
        "D8",
        "D12",
        "D13",
        "D14",
        "D15",
        "L13",
    }
)
ALLOW_COMMENT = re.compile(r"#\s*prosys-lint:\s*allow\s+([A-Z][0-9]+)\s+\S")


class LintError(Exception):
    """The configuration or a Python file cannot be read, so no check is possible."""


@dataclass(frozen=True)
class Finding:
    rule: str
    # The path relative to the directory of the configuration file.
    path: str
    line: int
    subject: str
    message: str

    def format(self) -> str:
        return f"{self.path}:{self.line}: {self.rule} [{self.subject}] {self.message}"


def strip_quoted_strings(line: str) -> str:
    """Replaces string literal contents with spaces so allow comments inside strings are ignored."""
    result: list[str] = []
    quote: str | None = None
    escaped = False
    for character in line:
        if quote is not None:
            if escaped:
                escaped = False
            elif character == "\\":
                escaped = True
            elif character == quote:
                quote = None
            result.append(" ")
        elif character in "\"'":
            quote = character
            result.append(" ")
        else:
            result.append(character)
    return "".join(result)


def allowed(line: str, rule: str) -> bool:
    """Reports whether the line carries an allow comment with a reason for the rule."""
    return rule in ALLOW_COMMENT.findall(strip_quoted_strings(line))


def line_text(lines: list[str], number: int) -> str:
    """Returns the one-based line, or an empty string when the number lies outside the source."""
    return lines[number - 1] if 1 <= number <= len(lines) else ""
