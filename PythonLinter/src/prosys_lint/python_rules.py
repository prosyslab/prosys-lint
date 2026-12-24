"""The Python rules, which parse the tracked and untracked Python files of a repository with `ast`.

They follow import aliases (such as `import tempfile as scratch`, `import shutil as fs`, and
`from contextlib import suppress`) and separate test files from production code via `prosys-lint.toml`.
"""

from __future__ import annotations

import ast
import fnmatch
import re
import subprocess
from pathlib import Path, PurePosixPath

from prosys_lint.config import PythonCode
from prosys_lint.error_rules import (
    ExceptionHierarchy,
    check_production_assert,
    check_reflection_and_bypasses,
    check_rmtree_ignore_errors,
    check_suppress_call,
    check_try_handlers,
    collect_exception_hierarchy,
    local_class_symbols,
    module_name_for_path,
    resolve_relative_module,
)
from prosys_lint.findings import Finding, LintError, allowed, line_text
from prosys_lint.redundancy_rules import (
    ModuleRecord,
    annotation_head,
    check_class_declarations,
    check_empty_field_call,
    check_module_declarations,
    check_tautologies_and_idioms,
    check_zero_arg_constant_function,
    collect_repo_class_field_heads,
    collect_repo_enums,
    collect_repo_imported_names,
    repo_duplicate_findings,
)
from prosys_lint.structure_rules import (
    check_comments_and_banners,
    check_complexity_evasion,
    check_nested_definition,
    check_private_access,
    collect_private_members,
)
from prosys_lint.type_rules import repeated_type_findings
from prosys_lint.usage_rules import usage_findings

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


def python_files(directory: Path, exclude: tuple[str, ...] = ()) -> list[PurePosixPath]:
    """Lists the tracked and untracked Python files that Git does not ignore, minus the excluded."""
    try:
        listed = subprocess.run(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.py"],
            cwd=directory,
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError) as error:
        raise LintError(f"cannot list Python files with git in {directory}: {error}") from error
    return sorted(
        PurePosixPath(line)
        for line in listed.stdout.splitlines()
        if (directory / line).is_file()
        and not any(fnmatch.fnmatchcase(line, pattern) for pattern in exclude)
    )


def parsed_module(directory: Path, path: PurePosixPath) -> ModuleRecord:
    try:
        source = (directory / path).read_text()
        tree = ast.parse(source, filename=str(path))
    except (OSError, SyntaxError, ValueError) as error:
        raise LintError(f"cannot parse {directory / path}: {error}") from error
    # `read_text` turns every line ending into `\n`, and `ast` counts only those. `splitlines`
    # would also split on separators such as U+2028 inside a string and shift later lines.
    return ModuleRecord(path, source.split("\n"), tree)


def imported_modules(repository: Path, dependency: PurePosixPath) -> list[ModuleRecord]:
    """Parses the Python files of an imported package, with paths relative to its directory."""
    directory = repository / dependency
    paths = python_files(directory)
    if not paths:
        raise LintError(f"the dependency directory {dependency} contains no Python file")
    return [parsed_module(directory, path) for path in paths]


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


def build_parent_map(tree: ast.AST) -> dict[ast.AST, ast.AST]:
    """Maps every child AST node to its direct parent."""
    parents: dict[ast.AST, ast.AST] = {}
    for node in ast.walk(tree):
        for child in ast.iter_child_nodes(node):
            parents[child] = node
    return parents


def _exact_annotation(annotation: ast.expr | None) -> str | None:
    if isinstance(annotation, ast.Name):
        return annotation.id
    if isinstance(annotation, ast.Attribute):
        return annotation.attr
    return None


class PythonRules(ast.NodeVisitor):
    """Collects the Python rule findings of one file."""

    def __init__(
        self,
        path: PurePosixPath,
        lines: list[str],
        test_file: bool,
        *,
        parents: dict[ast.AST, ast.AST],
        exception_hierarchy: ExceptionHierarchy,
        local_classes: dict[str, str],
        repo_enums: dict[str, frozenset[str]],
        repo_class_fields: dict[str, dict[str, str]],
        repo_private_members: dict[str, frozenset[str]],
    ) -> None:
        self.path = path
        self.lines = lines
        self.test_file = test_file
        self.parents = parents
        self.exception_hierarchy = exception_hierarchy
        self.module_name = module_name_for_path(path, exception_hierarchy.init_dirs)
        self.is_package = path.name == "__init__.py"
        self.local_classes = local_classes
        self.repo_enums = repo_enums
        self.repo_class_fields = repo_class_fields
        self.repo_private_members = repo_private_members
        # The private members of the enclosing classes, which the current code may access.
        self.private_member_stack: list[frozenset[str]] = [frozenset()]
        self.scope: list[str] = []
        self.class_depth = 0
        self.function_stack: list[str] = []
        self.param_stack: list[set[str]] = []
        self.var_exact_stack: list[dict[str, str]] = [{}]
        self.var_head_stack: list[dict[str, str]] = [{}]
        self.class_exact_stack: list[dict[str, str]] = [{}]
        self.class_head_stack: list[dict[str, str]] = [{}]
        self.imported_modules: set[str] = set()
        self.module_aliases: dict[str, str] = {}
        self.imported_symbols: dict[str, str] = {}
        self.temporary_modules: set[str] = {"tempfile"}
        self.temporary_names: set[str] = set()
        self.pytest_modules: set[str] = {"pytest"}
        self.raises_names: set[str] = set()
        self.suppress_modules: set[str] = {"contextlib"}
        self.suppress_names: set[str] = set()
        self.shutil_modules: set[str] = {"shutil"}
        self.rmtree_names: set[str] = set()
        self.json_modules: set[str] = {"json"}
        self.field_names: set[str] = set()
        self.findings: list[Finding] = []

    def report(
        self,
        rule: str,
        node: ast.AST | None,
        detail: str,
        message: str,
        line: int | None = None,
    ) -> None:
        reported_line = line if line is not None else getattr(node, "lineno")
        if allowed(line_text(self.lines, reported_line), rule):
            return
        context = ".".join(self.scope) or "<module>"
        self.findings.append(
            Finding(rule, self.path.as_posix(), reported_line, f"{context}|{detail}", message)
        )

    def current_params(self) -> set[str]:
        return self.param_stack[-1] if self.param_stack else set()

    def generic_visit(self, node: ast.AST) -> None:
        if not self.test_file:
            check_complexity_evasion(node, self.parents, self.report)
            check_tautologies_and_idioms(
                node,
                self.json_modules,
                self.repo_enums,
                self.current_params(),
                self.var_exact_stack[-1],
                self.var_head_stack[-1],
                self.class_exact_stack[-1],
                self.class_head_stack[-1],
                self.repo_class_fields,
                self.report,
            )
        super().generic_visit(node)

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            local = alias.asname or alias.name.split(".", 1)[0]
            self.imported_modules.add(local)
            self.module_aliases[alias.asname or alias.name] = alias.name
            if alias.name == "tempfile":
                self.temporary_modules.add(alias.asname or alias.name)
            if alias.name == "pytest":
                self.pytest_modules.add(alias.asname or alias.name)
            if alias.name == "contextlib":
                self.suppress_modules.add(alias.asname or alias.name)
            if alias.name == "shutil":
                self.shutil_modules.add(alias.asname or alias.name)
            if alias.name == "json":
                self.json_modules.add(alias.asname or alias.name)
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        target_module = resolve_relative_module(
            self.module_name, self.is_package, node.level, node.module
        )
        if target_module:
            for alias in node.names:
                if alias.name != "*":
                    self.imported_symbols[alias.asname or alias.name] = (
                        f"{target_module}.{alias.name}"
                    )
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
        if node.module == "contextlib":
            self.suppress_names.update(
                alias.asname or alias.name for alias in node.names if alias.name == "suppress"
            )
        if node.module == "shutil":
            self.rmtree_names.update(
                alias.asname or alias.name for alias in node.names if alias.name == "rmtree"
            )
        if node.module in {"pydantic", "dataclasses"}:
            self.field_names.update(
                alias.asname or alias.name for alias in node.names if alias.name == "Field"
            )
        self.generic_visit(node)

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        self.scope.append(node.name)
        self.class_depth += 1
        exact_fields: dict[str, str] = {}
        head_fields: dict[str, str] = {}
        for stmt in node.body:
            if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                exact = _exact_annotation(stmt.annotation)
                if exact is not None:
                    exact_fields[stmt.target.id] = exact
                head = annotation_head(stmt.annotation)
                if head is not None:
                    head_fields[stmt.target.id] = head
        self.class_exact_stack.append(exact_fields)
        self.class_head_stack.append(head_fields)
        self.private_member_stack.append(
            self.private_member_stack[-1] | self.repo_private_members[node.name]
        )
        if not self.test_file:
            check_class_declarations(node, self.report)
        self.generic_visit(node)
        self.private_member_stack.pop()
        self.class_head_stack.pop()
        self.class_exact_stack.pop()
        self.class_depth -= 1
        self.scope.pop()

    def visit_FunctionDef(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        in_class = self.class_depth > 0 and isinstance(self.parents.get(node), ast.ClassDef)
        if not self.test_file:
            check_nested_definition(node, self.parents, self.report)
            check_zero_arg_constant_function(node, in_class, self.report)
        self.scope.append(node.name)
        self.function_stack.append(node.name)
        all_args = [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs]
        params = {arg.arg for arg in all_args if arg.arg not in {"self", "cls"}}
        self.param_stack.append(params)
        var_exact = dict(self.var_exact_stack[-1])
        var_head = dict(self.var_head_stack[-1])
        for arg in all_args:
            exact = _exact_annotation(arg.annotation)
            if exact is not None:
                var_exact[arg.arg] = exact
            else:
                var_exact.pop(arg.arg, None)
            head = annotation_head(arg.annotation)
            if head is not None:
                var_head[arg.arg] = head
            else:
                var_head.pop(arg.arg, None)
        for stmt in node.body:
            if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                exact = _exact_annotation(stmt.annotation)
                if exact is not None:
                    var_exact[stmt.target.id] = exact
                head = annotation_head(stmt.annotation)
                if head is not None:
                    var_head[stmt.target.id] = head
        self.var_exact_stack.append(var_exact)
        self.var_head_stack.append(var_head)
        if self.test_file and node.name.startswith("test_"):
            self.check_intent_comment(node)
        if self.test_file:
            for argument in all_args:
                if argument.arg in TEMPORARY_FIXTURES:
                    self.report(
                        "L5",
                        argument,
                        argument.arg,
                        "Create temporary files below the repository tmp/ directory.",
                    )
        self.generic_visit(node)
        self.var_head_stack.pop()
        self.var_exact_stack.pop()
        self.param_stack.pop()
        self.function_stack.pop()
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

    def _symbol_map(self) -> dict[str, str]:
        return {**self.imported_symbols, **self.local_classes}

    def visit_Try(self, node: ast.Try | ast.TryStar) -> None:
        if not self.test_file:
            check_try_handlers(
                node,
                self.exception_hierarchy,
                self._symbol_map(),
                self.module_aliases,
                self.report,
            )
        self.generic_visit(node)

    visit_TryStar = visit_Try

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if not self.test_file:
            check_private_access(
                node, self.private_member_stack[-1], self.module_aliases, self.report
            )
        self.generic_visit(node)

    def visit_Assert(self, node: ast.Assert) -> None:
        if not self.test_file:
            check_production_assert(node, self.parents, self.report)
        self.generic_visit(node)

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
        if not self.test_file:
            if self.is_suppress_call(node.func):
                check_suppress_call(
                    node,
                    self.exception_hierarchy,
                    self._symbol_map(),
                    self.module_aliases,
                    self.report,
                )
            if self.is_rmtree_call(node.func):
                check_rmtree_ignore_errors(node, self.report)
            enclosing_function = self.function_stack[-1] if self.function_stack else None
            check_reflection_and_bypasses(
                node,
                self.parents,
                self.imported_modules,
                enclosing_function,
                self.report,
            )
            check_empty_field_call(node, self.field_names, self.report)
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

    def is_suppress_call(self, function: ast.AST) -> bool:
        if isinstance(function, ast.Attribute) and function.attr == "suppress":
            return (
                isinstance(function.value, ast.Name) and function.value.id in self.suppress_modules
            )
        return isinstance(function, ast.Name) and function.id in self.suppress_names

    def is_rmtree_call(self, function: ast.AST) -> bool:
        if isinstance(function, ast.Attribute) and function.attr == "rmtree":
            return isinstance(function.value, ast.Name) and function.value.id in self.shutil_modules
        return isinstance(function, ast.Name) and function.id in self.rmtree_names

    def visit_Constant(self, node: ast.Constant) -> None:
        if self.test_file and isinstance(node.value, str) and node.value.startswith("/tmp"):
            self.report(
                "L5", node, "/tmp", "Create temporary files below the repository tmp/ directory."
            )
        self.generic_visit(node)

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
    records = [parsed_module(repository, path) for path in paths]
    imported = [
        record
        for dependency in code.dependencies
        for record in imported_modules(repository, dependency)
    ]
    production_records = [record for record in records if not is_test_file(record.path, code)]
    # The modules of the repository come last, so they win over an imported module of the same name.
    exception_hierarchy = collect_exception_hierarchy(
        [(record.path, record.tree) for record in [*imported, *records]]
    )
    repo_private_members = collect_private_members(
        [record.tree for record in [*imported, *records]]
    )
    repo_enums = collect_repo_enums(production_records)
    repo_class_fields = collect_repo_class_field_heads(production_records)
    imported_across_repo = collect_repo_imported_names([record.tree for record in records])

    findings: list[Finding] = []
    for record in records:
        path, tree = record.path, record.tree
        test_file = is_test_file(path, code)
        parents = build_parent_map(tree)
        mod_name = module_name_for_path(path, exception_hierarchy.init_dirs)
        rules = PythonRules(
            path,
            record.lines,
            test_file,
            parents=parents,
            exception_hierarchy=exception_hierarchy,
            local_classes=local_class_symbols(tree, mod_name),
            repo_enums=repo_enums,
            repo_class_fields=repo_class_fields,
            repo_private_members=repo_private_members,
        )
        if not test_file:
            check_comments_and_banners("\n".join(record.lines), rules.report)
            check_module_declarations(path, tree, imported_across_repo, rules.report)
        rules.visit(tree)
        findings.extend(rules.findings)

    findings.extend(repo_duplicate_findings(production_records, exception_hierarchy.init_dirs))
    findings.extend(repeated_type_findings(production_records, imported, exception_hierarchy))
    findings.extend(
        usage_findings(
            production_records,
            [record for record in records if is_test_file(record.path, code)],
            code.api,
            exception_hierarchy.init_dirs,
        )
    )
    return findings
