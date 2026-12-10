"""The Python rules, which parse the tracked and untracked Python files of a repository with `ast`.

They follow the import names of `tempfile` and `pytest.raises`, such as `import tempfile as scratch`.
"""

from __future__ import annotations

import ast
import fnmatch
import re
import subprocess
from pathlib import Path, PurePosixPath

from prosys_lint.config import PythonCode
from prosys_lint.findings import Finding, LintError, allowed, line_text

NON_INTENT_COMMENT = re.compile(r"^#\s*(?:$|noqa\b|type:\s*ignore\b|pragma:\s*no\s+cover\b)")
TEMPORARY_FUNCTIONS = {
    "mkdtemp",
    "mkstemp",
    "TemporaryDirectory",
    "NamedTemporaryFile",
    "TemporaryFile",
    "SpooledTemporaryFile",
    "gettempdir",
}
TEMPORARY_FIXTURES = {"tmp_path", "tmp_path_factory", "tmpdir", "tmpdir_factory"}
BROAD_EXCEPTIONS = {"Exception", "BaseException"}


def python_files(repository: Path, code: PythonCode) -> list[PurePosixPath]:
    """Lists the tracked and untracked Python files that Git does not ignore, minus the excluded."""
    try:
        listed = subprocess.run(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.py"],
            cwd=repository,
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError) as error:
        raise LintError(f"cannot list Python files with git in {repository}: {error}") from error
    return sorted(
        PurePosixPath(line)
        for line in listed.stdout.splitlines()
        if (repository / line).is_file()
        and not any(fnmatch.fnmatchcase(line, pattern) for pattern in code.exclude)
    )


def keyword_value(call: ast.Call, name: str) -> ast.expr | None:
    for keyword in call.keywords:
        if keyword.arg == name:
            return keyword.value
    return None


def is_none_or_empty_string(expr: ast.expr | None) -> bool:
    if expr is None:
        return True
    if isinstance(expr, ast.Constant):
        return expr.value is None or expr.value == ""
    return False


def caught_names(handler: ast.ExceptHandler) -> list[str]:
    if handler.type is None:
        return ["bare except"]
    types = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
    names: list[str] = []
    for node in types:
        if isinstance(node, ast.Name) and node.id in BROAD_EXCEPTIONS:
            names.append(node.id)
        elif isinstance(node, ast.Attribute) and node.attr in BROAD_EXCEPTIONS:
            names.append(node.attr)
    return names


class PythonRules(ast.NodeVisitor):
    """Collects the Python rule findings of one file."""

    def __init__(self, path: PurePosixPath, lines: list[str], test_file: bool) -> None:
        self.path = path
        self.lines = lines
        self.test_file = test_file
        self.scope: list[str] = []
        self.temporary_modules: set[str] = {"tempfile"}
        self.temporary_names: set[str] = set()
        self.pytest_modules: set[str] = {"pytest"}
        self.raises_names: set[str] = set()
        self.findings: list[Finding] = []

    def report(
        self, rule: str, node: ast.AST, detail: str, message: str, line: int | None = None
    ) -> None:
        reported_line = line if line is not None else getattr(node, "lineno")
        if allowed(line_text(self.lines, reported_line), rule):
            return
        context = ".".join(self.scope) or "<module>"
        self.findings.append(
            Finding(rule, self.path.as_posix(), reported_line, f"{context}|{detail}", message)
        )

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            if alias.name == "tempfile":
                self.temporary_modules.add(alias.asname or alias.name)
            if alias.name == "pytest":
                self.pytest_modules.add(alias.asname or alias.name)
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        if node.module == "tempfile":
            self.temporary_names.update(
                alias.asname or alias.name
                for alias in node.names
                if alias.name in TEMPORARY_FUNCTIONS
            )
        if node.module == "pytest":
            self.raises_names.update(
                alias.asname or alias.name for alias in node.names if alias.name == "raises"
            )
        self.generic_visit(node)

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        self.scope.append(node.name)
        self.generic_visit(node)
        self.scope.pop()

    def visit_FunctionDef(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        self.scope.append(node.name)
        if self.test_file and node.name.startswith("test_"):
            self.check_intent_comment(node)
        if self.test_file:
            for argument in [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs]:
                if argument.arg in TEMPORARY_FIXTURES:
                    self.report(
                        "L5",
                        argument,
                        argument.arg,
                        "Create temporary files below the repository tmp/ directory.",
                    )
        self.generic_visit(node)
        self.scope.pop()

    visit_AsyncFunctionDef = visit_FunctionDef

    def check_intent_comment(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        first = node.decorator_list[0].lineno if node.decorator_list else node.lineno
        if first > 1:
            above = self.lines[first - 2].strip()
            if above.startswith("#") and not NON_INTENT_COMMENT.match(above):
                return
        self.report(
            "L7",
            node,
            "missing intent comment",
            "Write a one-line comment immediately above the test that states its intention.",
            line=first,
        )

    def visit_Call(self, node: ast.Call) -> None:
        if self.test_file and self.is_raises_call(node.func):
            if is_none_or_empty_string(keyword_value(node, "match")):
                self.report(
                    "L6",
                    node,
                    "pytest.raises",
                    "Name the expected message with match= so that a different error fails the test.",
                )
        if self.test_file and self.is_temporary_call(node.func):
            if is_none_or_empty_string(keyword_value(node, "dir")):
                self.report(
                    "L5",
                    node,
                    "tempfile",
                    "Pass dir= with a directory below the repository tmp/ directory.",
                )
        self.generic_visit(node)

    def is_raises_call(self, function: ast.AST) -> bool:
        if isinstance(function, ast.Attribute) and function.attr == "raises":
            return isinstance(function.value, ast.Name) and function.value.id in self.pytest_modules
        return isinstance(function, ast.Name) and function.id in self.raises_names

    def is_temporary_call(self, function: ast.AST) -> bool:
        if isinstance(function, ast.Attribute) and isinstance(function.value, ast.Name):
            return (
                function.value.id in self.temporary_modules and function.attr in TEMPORARY_FUNCTIONS
            )
        return isinstance(function, ast.Name) and function.id in self.temporary_names

    def visit_Constant(self, node: ast.Constant) -> None:
        if self.test_file and isinstance(node.value, str) and node.value.startswith("/tmp"):
            self.report(
                "L5", node, "/tmp", "Create temporary files below the repository tmp/ directory."
            )

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> None:
        for name in caught_names(node):
            self.report(
                "E2",
                node,
                f"except {name}",
                "Catch the specific exceptions that the guarded operation raises.",
            )
        self.generic_visit(node)


def is_test_file(path: PurePosixPath, code: PythonCode) -> bool:
    return any(path.is_relative_to(directory) for directory in code.tests)


def python_findings(
    repository: Path, code: PythonCode, paths: list[PurePosixPath]
) -> list[Finding]:
    findings = []
    for path in paths:
        try:
            source = (repository / path).read_text()
            tree = ast.parse(source, filename=str(path))
        except (OSError, SyntaxError, ValueError) as error:
            raise LintError(f"cannot parse {path}: {error}") from error
        # `read_text` turns every line ending into `\n`, and `ast` counts only those. `splitlines`
        # would also split on separators such as U+2028 inside a string and shift later lines.
        rules = PythonRules(path, source.split("\n"), is_test_file(path, code))
        rules.visit(tree)
        findings.extend(rules.findings)
    return findings
