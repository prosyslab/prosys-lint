"""Production dead-declaration, duplicate, and tautology rules (D6, D7, D8)."""

from __future__ import annotations

import ast
import copy
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import PurePosixPath

from prosys_lint.error_rules import module_name_for_path, resolve_relative_module
from prosys_lint.findings import Finding, ReportCallback, allowed, line_text

TYPEVAR_FACTORIES = frozenset({"TypeVar", "ParamSpec", "TypeVarTuple"})
ENUM_BASES = frozenset({"Enum", "StrEnum", "IntEnum"})
UTF8_NAMES = frozenset({"utf-8", "utf8", "utf_8"})
# Annotations in a class body that declare no field of its instances.
NON_FIELD_ANNOTATIONS = frozenset({"ClassVar", "InitVar", "KW_ONLY"})
# Names that every module has, with a value of its own.
MODULE_ATTRIBUTES = ("__doc__", "__file__", "__name__")
PLAIN_ASCII_MIN = 32
PLAIN_ASCII_MAX = 126

FunctionNode = ast.FunctionDef | ast.AsyncFunctionDef


@dataclass(frozen=True)
class ModuleRecord:
    """Parsed module that the repository-wide checks read."""

    path: PurePosixPath
    lines: list[str]
    tree: ast.Module

    def is_package(self) -> bool:
        return self.path.name == "__init__.py"


class _ParamNormalizer(ast.NodeTransformer):
    """Alpha-renames parameter identifiers so structurally identical functions hash equally."""

    def __init__(self, mapping: dict[str, str]) -> None:
        self.mapping = mapping

    def visit_Name(self, node: ast.Name) -> ast.AST:
        replacement = self.mapping.get(node.id)
        if replacement is not None:
            return ast.copy_location(ast.Name(id=replacement, ctx=node.ctx), node)
        return node


def _strip_docstring(body: list[ast.stmt]) -> list[ast.stmt]:
    if (
        body
        and isinstance(body[0], ast.Expr)
        and isinstance(body[0].value, ast.Constant)
        and isinstance(body[0].value.value, str)
    ):
        return body[1:]
    return body


def decorator_names(decorators: list[ast.expr]) -> set[str]:
    names: set[str] = set()
    for decorator in decorators:
        target = decorator.func if isinstance(decorator, ast.Call) else decorator
        if isinstance(target, ast.Name):
            names.add(target.id)
        elif isinstance(target, ast.Attribute):
            names.add(target.attr)
    return names


def is_dataclass(node: ast.ClassDef) -> bool:
    return "dataclass" in decorator_names(node.decorator_list)


def data_fields(node: ast.ClassDef) -> list[ast.Name]:
    """Lists the names of the annotated fields that a class itself declares."""
    return [
        statement.target
        for statement in node.body
        if isinstance(statement, ast.AnnAssign)
        and isinstance(statement.target, ast.Name)
        and annotation_head(statement.annotation) not in NON_FIELD_ANNOTATIONS
    ]


def scope_statements(body: Iterable[ast.stmt]) -> Iterator[ast.stmt]:
    """Yields the statements of a module or class scope, with those below `if`, `try` or `with`."""
    for statement in body:
        yield statement
        if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        for child in ast.iter_child_nodes(statement):
            if isinstance(child, ast.stmt):
                yield from scope_statements([child])
            elif isinstance(child, (ast.ExceptHandler, ast.match_case)):
                yield from scope_statements(child.body)


def declared_names(statement: ast.stmt) -> list[str]:
    """Lists the names that a statement declares, or none if it does something else."""
    if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        return [statement.name]
    if isinstance(statement, ast.TypeAlias):
        return [statement.name.id]
    if isinstance(statement, ast.AnnAssign) and isinstance(statement.target, ast.Name):
        return [statement.target.id]
    if isinstance(statement, ast.Assign):
        names = [target.id for target in statement.targets if isinstance(target, ast.Name)]
        return names if len(names) == len(statement.targets) else []
    return []


def class_bases(classes: Iterable[ast.ClassDef]) -> dict[str, frozenset[str]]:
    """Maps the names of classes to the names of their bases; classes of one name are merged."""
    bases: dict[str, frozenset[str]] = {}
    for node in classes:
        heads = {annotation_head(base) or "" for base in node.bases}
        bases[node.name] = bases.get(node.name, frozenset()) | heads
    return bases


def class_lineage(name: str, bases: dict[str, frozenset[str]]) -> set[str]:
    """Names a class and everything that it inherits from, as far as `bases` shows it."""
    lineage: set[str] = set()
    waiting = [name]
    while waiting:
        current = waiting.pop()
        if current not in lineage:
            lineage.add(current)
            waiting.extend(bases.get(current, ()))
    return lineage


def _is_trivial_body(body: list[ast.stmt]) -> bool:
    if not body:
        return True
    if len(body) == 1:
        stmt = body[0]
        if isinstance(stmt, ast.Pass):
            return True
        if (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and stmt.value.value is Ellipsis
        ):
            return True
        if isinstance(stmt, ast.Raise) and isinstance(stmt.exc, (ast.Name, ast.Call)):
            target = stmt.exc.func if isinstance(stmt.exc, ast.Call) else stmt.exc
            if isinstance(target, ast.Name) and target.id == "NotImplementedError":
                return True
        if isinstance(stmt, ast.Return):
            value = stmt.value
            if value is None or isinstance(value, (ast.Constant, ast.Name)):
                return True
            if isinstance(value, ast.Attribute) and isinstance(value.value, ast.Name):
                return True
            if not any(isinstance(node, ast.Call) for node in ast.walk(stmt)):
                return True
            calls = [node for node in ast.walk(stmt) if isinstance(node, ast.Call)]
            if len(calls) == 1 and not calls[0].args and not calls[0].keywords:
                return True
            return sum(1 for _ in ast.walk(stmt)) < 8
    return sum(1 for _ in ast.walk(ast.Module(body=body, type_ignores=[]))) < 12


def _normalized_body_dump(node: ast.FunctionDef | ast.AsyncFunctionDef) -> str | None:
    if decorator_names(node.decorator_list) & {"overload", "abstractmethod", "override"}:
        return None
    body = _strip_docstring(node.body)
    if _is_trivial_body(body):
        return None
    mapping: dict[str, str] = {}
    all_args = [
        *node.args.posonlyargs,
        *node.args.args,
        *node.args.kwonlyargs,
    ]
    if node.args.vararg is not None:
        all_args.append(node.args.vararg)
    if node.args.kwarg is not None:
        all_args.append(node.args.kwarg)
    for index, arg in enumerate(all_args):
        if arg.arg not in {"self", "cls"}:
            mapping[arg.arg] = f"__p{index}"
    copied = copy.deepcopy(ast.Module(body=body, type_ignores=[]))
    normalized = _ParamNormalizer(mapping).visit(copied)
    return ast.dump(normalized, include_attributes=False)


def _protocol_signature(node: ast.ClassDef) -> tuple[tuple[str, tuple[str, ...], str], ...] | None:
    base_names = {
        base.id if isinstance(base, ast.Name) else base.attr
        for base in node.bases
        if isinstance(base, (ast.Name, ast.Attribute))
    }
    if "Protocol" not in base_names:
        return None
    methods: list[tuple[str, tuple[str, ...], str]] = []
    for stmt in node.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if stmt.name.startswith("__") and stmt.name.endswith("__"):
                continue
            args = tuple(
                f"{arg.arg}:{ast.unparse(arg.annotation) if arg.annotation else ''}"
                for arg in [*stmt.args.posonlyargs, *stmt.args.args, *stmt.args.kwonlyargs]
                if arg.arg not in {"self", "cls"}
            )
            ret = ast.unparse(stmt.returns) if stmt.returns is not None else ""
            methods.append((stmt.name, args, ret))
    if not methods:
        return None
    return tuple(sorted(methods))


def collect_repo_enums(records: list[ModuleRecord]) -> dict[str, frozenset[str]]:
    """Collects unambiguous repo-defined Enum classes and their declared member names."""
    candidates: dict[str, list[frozenset[str]]] = {}
    for record in records:
        for node in ast.walk(record.tree):
            if not isinstance(node, ast.ClassDef):
                continue
            base_names = {
                base.id if isinstance(base, ast.Name) else base.attr
                for base in node.bases
                if isinstance(base, (ast.Name, ast.Attribute))
            }
            if not (base_names & ENUM_BASES):
                continue
            members: set[str] = set()
            for stmt in node.body:
                if isinstance(stmt, ast.Assign):
                    for target in stmt.targets:
                        if isinstance(target, ast.Name) and not target.id.startswith("_"):
                            members.add(target.id)
            if len(members) >= 2:
                candidates.setdefault(node.name, []).append(frozenset(members))
    return {name: sets[0] for name, sets in candidates.items() if len(sets) == 1}


def collect_repo_imported_names(trees: list[ast.Module]) -> set[str]:
    """Collects every symbol name imported across the repository."""
    imported: set[str] = set()
    for tree in trees:
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                for alias in node.names:
                    imported.add(alias.name)
    return imported


def module_bindings(record: ModuleRecord, init_dirs: frozenset[PurePosixPath]) -> dict[str, str]:
    """Maps the names that a module imports or declares to a description of what they stand for."""
    module = module_name_for_path(record.path, init_dirs)
    bindings = {name: f"{module}.{name}" for name in MODULE_ATTRIBUTES}
    for statement in scope_statements(record.tree.body):
        if isinstance(statement, ast.Import):
            for alias in statement.names:
                bindings[alias.asname or alias.name.split(".", 1)[0]] = (
                    alias.name if alias.asname else alias.name.split(".", 1)[0]
                )
        elif isinstance(statement, ast.ImportFrom):
            source = resolve_relative_module(
                module, record.is_package(), statement.level, statement.module
            )
            for alias in statement.names:
                bindings[alias.asname or alias.name] = f"{source}.{alias.name}"
        for name in declared_names(statement):
            bindings[name] = f"{module}.{name}"
    return bindings


def used_bindings(
    node: FunctionNode, bindings: dict[str, str], module: str, package: bool
) -> frozenset[tuple[str, str]]:
    """Lists the module names in the body of a function with what they stand for."""
    parameters = {argument.arg for argument in ast.walk(node.args) if isinstance(argument, ast.arg)}
    used: set[tuple[str, str]] = set()
    for statement in node.body:
        for child in ast.walk(statement):
            if isinstance(child, ast.Name):
                if child.id in bindings and child.id not in parameters:
                    used.add((child.id, bindings[child.id]))
            elif isinstance(child, ast.ImportFrom) and child.level:
                # The same relative import reads another module in another package.
                source = resolve_relative_module(module, package, child.level, child.module)
                used.add((child.module or "", source or ""))
    return frozenset(used)


def duplicate_body_findings(
    records: list[ModuleRecord], init_dirs: frozenset[PurePosixPath]
) -> list[Finding]:
    """Checks D6: a function that does the same as an earlier one.

    Their normalized bodies are equal, and the module names in them stand for the same objects.
    """
    findings: list[Finding] = []
    seen: dict[tuple[str, frozenset[tuple[str, str]]], tuple[ModuleRecord, FunctionNode]] = {}
    for record in records:
        bindings = module_bindings(record, init_dirs)
        module = module_name_for_path(record.path, init_dirs)
        # The functions inside a reported function, which its finding covers.
        covered: set[ast.AST] = set()
        for node in ast.walk(record.tree):
            if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) or node in covered:
                continue
            signature = _normalized_body_dump(node)
            if signature is None:
                continue
            key = (signature, used_bindings(node, bindings, module, record.is_package()))
            first_record, first = seen.setdefault(key, (record, node))
            if first is node:
                continue
            covered.update(ast.walk(node))
            if allowed(line_text(record.lines, node.lineno), "D6"):
                continue
            findings.append(
                Finding(
                    "D6",
                    record.path.as_posix(),
                    node.lineno,
                    f"{node.name}|duplicate body of {first.name}",
                    f"Body duplicates {first_record.path.as_posix()}:{first.lineno} "
                    f"({first.name}); reuse one implementation.",
                )
            )
    return findings


def repo_duplicate_findings(
    records: list[ModuleRecord], init_dirs: frozenset[PurePosixPath]
) -> list[Finding]:
    """Checks D6: duplicate bodies, docstrings and Protocol definitions in the repository."""
    findings = duplicate_body_findings(records, init_dirs)
    doc_entries: dict[str, list[tuple[ModuleRecord, int, str, str, bool]]] = {}
    protocols: dict[
        tuple[tuple[str, tuple[str, ...], str], ...], list[tuple[ModuleRecord, ast.ClassDef]]
    ] = {}

    for record in records:
        for node in record.tree.body:
            _collect_docstrings_and_protocols(record, node, [], doc_entries, protocols)

    for entries in doc_entries.values():
        if len(entries) < 2:
            continue
        all_same_method = all(entry[4] for entry in entries) and len({e[3] for e in entries}) == 1
        if all_same_method:
            continue
        first_record, first_line, first_scope, _, _ = entries[0]
        for record, lineno, scope, _, _ in entries[1:]:
            if allowed(line_text(record.lines, lineno), "D6"):
                continue
            findings.append(
                Finding(
                    "D6",
                    record.path.as_posix(),
                    lineno,
                    f"{scope}|duplicate docstring",
                    f"Docstring duplicates {first_record.path.as_posix()}:{first_line} "
                    f"({first_scope}); merge duplicated code or write a distinct docstring.",
                )
            )

    for proto_list in protocols.values():
        if len(proto_list) < 2:
            continue
        first_record, first_cls = proto_list[0]
        for record, cls in proto_list[1:]:
            if allowed(line_text(record.lines, cls.lineno), "D6"):
                continue
            findings.append(
                Finding(
                    "D6",
                    record.path.as_posix(),
                    cls.lineno,
                    f"{cls.name}|duplicate Protocol",
                    f"Protocol duplicates {first_record.path.as_posix()}:{first_cls.lineno} "
                    f"({first_cls.name}); reuse the existing Protocol.",
                )
            )
    return findings


def _collect_docstrings_and_protocols(
    record: ModuleRecord,
    node: ast.stmt,
    scope: list[str],
    doc_entries: dict[str, list[tuple[ModuleRecord, int, str, str, bool]]],
    protocols: dict[
        tuple[tuple[str, tuple[str, ...], str], ...], list[tuple[ModuleRecord, ast.ClassDef]]
    ],
) -> None:
    if isinstance(node, ast.ClassDef):
        signature = _protocol_signature(node)
        if signature is not None:
            protocols.setdefault(signature, []).append((record, node))
        doc = ast.get_docstring(node)
        if doc is not None and len(doc.strip()) >= 25:
            doc_entries.setdefault(doc.strip(), []).append(
                (record, node.lineno, ".".join([*scope, node.name]), node.name, False)
            )
        for child in node.body:
            _collect_docstrings_and_protocols(
                record, child, [*scope, node.name], doc_entries, protocols
            )
    elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        if "override" not in decorator_names(node.decorator_list):
            doc = ast.get_docstring(node)
            if doc is not None and len(doc.strip()) >= 25:
                is_method = bool(scope)
                doc_entries.setdefault(doc.strip(), []).append(
                    (record, node.lineno, ".".join([*scope, node.name]), node.name, is_method)
                )


def check_module_declarations(
    path: PurePosixPath,
    tree: ast.Module,
    imported_across_repo: set[str],
    report: ReportCallback,
) -> None:
    """Checks D7: unused TypeVars, mixed/split imports, public-as-private aliases."""
    top_imports: dict[str, ast.Import] = {}
    from_imports: dict[tuple[int, str | None], list[ast.ImportFrom]] = {}
    defined_top_names: set[str] = set()
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            defined_top_names.add(stmt.name)
        elif isinstance(stmt, ast.Assign):
            for target in stmt.targets:
                if isinstance(target, ast.Name):
                    defined_top_names.add(target.id)
        elif isinstance(stmt, ast.Import):
            for alias in stmt.names:
                if alias.asname is None:
                    top_imports[alias.name] = stmt
        elif isinstance(stmt, ast.ImportFrom):
            from_imports.setdefault((stmt.level, stmt.module), []).append(stmt)

    for (level, module), statements in from_imports.items():
        if level == 0 and module in top_imports and module != "typing":
            report(
                "D7",
                statements[0],
                f"mixed import {module}",
                f"Use either `import {module}` or `from {module} import ...`, not both.",
                None,
            )
        unaliased = [
            stmt for stmt in statements if all(alias.asname is None for alias in stmt.names)
        ]
        if len(unaliased) > 1 and module != "__future__":
            report(
                "D7",
                unaliased[1],
                f"split import from {module or '.'}",
                "Combine repeated top-level from-imports of the same module into one statement.",
                None,
            )

    if path.name != "__init__.py":
        for stmt in tree.body:
            if isinstance(stmt, ast.ImportFrom):
                for alias in stmt.names:
                    if (
                        not alias.name.startswith("_")
                        and alias.asname is not None
                        and alias.asname.startswith("_")
                        and alias.name not in defined_top_names
                    ):
                        report(
                            "D7",
                            stmt,
                            f"alias {alias.name} as {alias.asname}",
                            "Keep the imported public symbol name instead of aliasing it to a private name.",
                            None,
                        )

    loaded_names = {
        node.id
        for node in ast.walk(tree)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
    }
    for stmt in tree.body:
        if (
            isinstance(stmt, ast.Assign)
            and len(stmt.targets) == 1
            and isinstance(stmt.targets[0], ast.Name)
            and isinstance(stmt.value, ast.Call)
            and isinstance(stmt.value.func, ast.Name)
            and stmt.value.func.id in TYPEVAR_FACTORIES
        ):
            name = stmt.targets[0].id
            if name not in loaded_names and name not in imported_across_repo:
                report(
                    "D7",
                    stmt,
                    f"unused {name}",
                    f"Remove unused {stmt.value.func.id} `{name}`.",
                    None,
                )


def _has_non_object_base(node: ast.ClassDef) -> bool:
    return any(not (isinstance(base, ast.Name) and base.id == "object") for base in node.bases)


def _self_assigned_attrs(func: ast.FunctionDef | ast.AsyncFunctionDef) -> list[tuple[str, ast.AST]]:
    found: list[tuple[str, ast.AST]] = []
    for child in ast.walk(func):
        if isinstance(child, ast.Assign):
            for target in child.targets:
                if (
                    isinstance(target, ast.Attribute)
                    and isinstance(target.value, ast.Name)
                    and target.value.id == "self"
                ):
                    found.append((target.attr, child))
        elif (
            isinstance(child, ast.AnnAssign)
            and child.value is not None
            and isinstance(child.target, ast.Attribute)
            and isinstance(child.target.value, ast.Name)
            and child.target.value.id == "self"
        ):
            found.append((child.target.attr, child))
    return found


def check_class_declarations(node: ast.ClassDef, report: ReportCallback) -> None:
    """Checks D7 on classes: legacy (str, Enum), field after method, uninit/undeclared attrs."""
    base_names = {
        base.id if isinstance(base, ast.Name) else base.attr
        for base in node.bases
        if isinstance(base, (ast.Name, ast.Attribute))
    }
    if "str" in base_names and "Enum" in base_names:
        report(
            "D7",
            node,
            f"class {node.name}(str, Enum)",
            "Inherit from StrEnum (Python 3.11+) instead of (str, Enum); "
            "note StrEnum.__str__ returns the value.",
            None,
        )

    seen_method = False
    declared_fields: set[str] = set()
    init_assigned: set[str] = set()
    for stmt in node.body:
        if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            declared_fields.add(stmt.target.id)
            if seen_method:
                report(
                    "D7",
                    stmt,
                    f"{node.name}.{stmt.target.id}",
                    "Declare class fields before methods.",
                    None,
                )
        elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            seen_method = True
            if stmt.name == "__init__":
                for body_stmt in stmt.body:
                    if (
                        isinstance(body_stmt, ast.AnnAssign)
                        and body_stmt.value is None
                        and isinstance(body_stmt.target, ast.Attribute)
                        and isinstance(body_stmt.target.value, ast.Name)
                        and body_stmt.target.value.id == "self"
                    ):
                        report(
                            "D7",
                            body_stmt,
                            f"uninitialized self.{body_stmt.target.attr}",
                            "Initialize instance attributes in __init__ instead of leaving them unassigned.",
                            None,
                        )
            if stmt.name in {"__init__", "__post_init__"}:
                init_assigned.update(attr for attr, _ in _self_assigned_attrs(stmt))

    if is_dataclass(node) and not _has_non_object_base(node):
        known = declared_fields | init_assigned
        reported_attrs: set[str] = set()
        for stmt in node.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) and stmt.name not in {
                "__init__",
                "__post_init__",
            }:
                for attr, assign_node in _self_assigned_attrs(stmt):
                    if attr not in known and attr not in reported_attrs:
                        reported_attrs.add(attr)
                        report(
                            "D7",
                            assign_node,
                            f"undeclared dataclass attribute self.{attr}",
                            "Declare dataclass attributes on the class instead of creating them in methods.",
                            None,
                        )


def check_zero_arg_constant_function(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    in_class: bool,
    report: ReportCallback,
) -> None:
    """Checks D7: zero-arg undecorated non-method function returning only a constant literal."""
    if in_class or node.decorator_list:
        return
    if (
        node.args.posonlyargs
        or node.args.args
        or node.args.kwonlyargs
        or node.args.vararg
        or node.args.kwarg
    ):
        return
    body = _strip_docstring(node.body)
    if (
        len(body) == 1
        and isinstance(body[0], ast.Return)
        and isinstance(body[0].value, ast.Constant)
    ):
        report(
            "D7",
            node,
            f"constant function {node.name}",
            "Replace a zero-argument constant-returning function with a module constant.",
            None,
        )


def check_empty_field_call(node: ast.Call, field_names: set[str], report: ReportCallback) -> None:
    """Checks D7: empty `Field()` call with no arguments or keywords."""
    if (
        isinstance(node.func, ast.Name)
        and node.func.id in field_names
        and not node.args
        and not node.keywords
    ):
        report(
            "D7",
            node,
            "empty Field()",
            "Remove redundant Field() with no arguments.",
            None,
        )


def _encoding_key(call: ast.Call) -> str | None:
    if len(call.args) > 1 or any(kw.arg not in {None, "encoding"} for kw in call.keywords):
        return None
    arg: ast.expr | None = call.args[0] if call.args else None
    if arg is None:
        for kw in call.keywords:
            if kw.arg == "encoding":
                arg = kw.value
    if arg is None:
        return "utf-8"
    if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
        lower = arg.value.lower()
        return "utf-8" if lower in UTF8_NAMES else lower
    return None


def _is_plain_json_string(value: str) -> bool:
    return all(
        PLAIN_ASCII_MIN <= ord(char) <= PLAIN_ASCII_MAX and char not in {'"', "\\"}
        for char in value
    )


def _matches_equality(left: ast.AST, right: ast.AST, a_dump: str, b_dump: str) -> bool:
    l_dump = ast.dump(left)
    r_dump = ast.dump(right)
    return (l_dump == a_dump and r_dump == b_dump) or (l_dump == b_dump and r_dump == a_dump)


def _is_tautological_next_projection(node: ast.Attribute) -> bool:
    call = node.value
    if not (
        isinstance(call, ast.Call)
        and isinstance(call.func, ast.Name)
        and call.func.id == "next"
        and len(call.args) == 1
        and not call.keywords
        and isinstance(call.args[0], ast.GeneratorExp)
    ):
        return False
    gen = call.args[0]
    if (
        len(gen.generators) != 1
        or not isinstance(gen.elt, ast.Name)
        or not isinstance(gen.generators[0].target, ast.Name)
        or gen.elt.id != gen.generators[0].target.id
    ):
        return False
    target_var = gen.elt.id
    checks: list[ast.expr] = []
    for cond in gen.generators[0].ifs:
        if isinstance(cond, ast.BoolOp) and isinstance(cond.op, ast.And):
            checks.extend(cond.values)
        else:
            checks.append(cond)
    for check in checks:
        if (
            isinstance(check, ast.Compare)
            and len(check.ops) == 1
            and isinstance(check.ops[0], ast.Eq)
            and len(check.comparators) == 1
        ):
            sides = (check.left, check.comparators[0])
            for side in sides:
                if (
                    isinstance(side, ast.Attribute)
                    and isinstance(side.value, ast.Name)
                    and side.value.id == target_var
                    and side.attr == node.attr
                ):
                    return True
    return False


SIZED_TYPE_NAMES = frozenset(
    {"list", "tuple", "Sequence", "MutableSequence", "Collection", "str", "bytes"}
)


def annotation_head(annotation: ast.expr | None) -> str | None:
    """Returns the outermost type name of a simple or subscripted type annotation."""
    if isinstance(annotation, ast.Name):
        return annotation.id
    if isinstance(annotation, ast.Attribute):
        return annotation.attr
    if isinstance(annotation, ast.Subscript):
        return annotation_head(annotation.value)
    return None


def _expr_annotation_name(
    expr: ast.expr,
    typed_vars: dict[str, str],
    class_field_types: dict[str, str],
) -> str | None:
    if isinstance(expr, ast.Name):
        return typed_vars.get(expr.id)
    if (
        isinstance(expr, ast.Attribute)
        and isinstance(expr.value, ast.Name)
        and expr.value.id == "self"
    ):
        return class_field_types.get(expr.attr)
    return None


def _is_sized_enumerate_arg(
    node: ast.expr,
    typed_heads: dict[str, str],
    class_field_heads: dict[str, str],
) -> bool:
    if isinstance(node, (ast.List, ast.Tuple)):
        return True
    if isinstance(node, ast.Name):
        return typed_heads.get(node.id) in SIZED_TYPE_NAMES
    if isinstance(node, ast.Attribute):
        if isinstance(node.value, ast.Name) and node.value.id == "self":
            return class_field_heads.get(node.attr) in SIZED_TYPE_NAMES
        return class_field_heads.get(f"{ast.unparse(node.value)}.{node.attr}") in SIZED_TYPE_NAMES
    return False


def _check_enumerate_unused(
    target: ast.AST,
    iter_expr: ast.AST,
    node: ast.AST,
    typed_heads: dict[str, str],
    class_field_heads: dict[str, str],
    report: ReportCallback,
) -> None:
    if not (
        isinstance(iter_expr, ast.Call)
        and isinstance(iter_expr.func, ast.Name)
        and iter_expr.func.id == "enumerate"
        and iter_expr.args
        and _is_sized_enumerate_arg(iter_expr.args[0], typed_heads, class_field_heads)
        and isinstance(target, ast.Tuple)
        and len(target.elts) == 2
        and isinstance(target.elts[1], ast.Name)
        and target.elts[1].id.startswith("_")
    ):
        return
    report(
        "D8",
        node,
        "unused enumerate element",
        "Use range(...) instead of discarding the element from enumerate(...).",
        None,
    )


def _resolved_attr_heads(
    typed_exact: dict[str, str],
    repo_class_fields: dict[str, dict[str, str]],
    class_field_heads: dict[str, str],
) -> dict[str, str]:
    resolved = dict(class_field_heads)
    for var_name, type_name in typed_exact.items():
        fields = repo_class_fields.get(type_name)
        if fields is not None:
            for field_name, head in fields.items():
                resolved[f"{var_name}.{field_name}"] = head
    return resolved


def collect_repo_class_field_heads(records: list[ModuleRecord]) -> dict[str, dict[str, str]]:
    """Collects unambiguous class-name -> {field_name: type_head} maps across production files."""
    by_class: dict[str, list[dict[str, str]]] = {}
    for record in records:
        for node in ast.walk(record.tree):
            if isinstance(node, ast.ClassDef):
                fields: dict[str, str] = {}
                for stmt in node.body:
                    if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                        head = annotation_head(stmt.annotation)
                        if head is not None:
                            fields[stmt.target.id] = head
                by_class.setdefault(node.name, []).append(fields)
    return {name: entries[0] for name, entries in by_class.items() if len(entries) == 1}


def check_tautologies_and_idioms(
    node: ast.AST,
    json_modules: set[str],
    repo_enums: dict[str, frozenset[str]],
    enclosing_params: set[str],
    typed_exact: dict[str, str],
    typed_heads: dict[str, str],
    class_field_exact: dict[str, str],
    class_field_heads: dict[str, str],
    repo_class_fields: dict[str, dict[str, str]],
    report: ReportCallback,
) -> None:
    """Checks D8: tautologies, redundant wraps/conversions, shadowing, assign-then-return."""
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.Or):
        eq_pairs: list[tuple[ast.expr, ast.expr]] = []
        for value in node.values:
            if (
                isinstance(value, ast.Compare)
                and len(value.ops) == 1
                and isinstance(value.ops[0], ast.Eq)
                and len(value.comparators) == 1
            ):
                eq_pairs.append((value.left, value.comparators[0]))
        for value in node.values:
            if (
                isinstance(value, ast.Call)
                and isinstance(value.func, ast.Attribute)
                and value.func.attr == "is_relative_to"
                and len(value.args) == 1
                and not value.keywords
            ):
                a_dump = ast.dump(value.func.value)
                b_dump = ast.dump(value.args[0])
                if any(_matches_equality(left, right, a_dump, b_dump) for left, right in eq_pairs):
                    report(
                        "D8",
                        node,
                        "redundant == before is_relative_to",
                        "is_relative_to() is already True for equal paths; drop the redundant == check.",
                        None,
                    )
                    break

    elif isinstance(node, ast.Call):
        if isinstance(node.func, ast.Attribute):
            attr = node.func.attr
            if attr in {"encode", "decode"} and isinstance(node.func.value, ast.Call):
                inner = node.func.value
                if isinstance(inner.func, ast.Attribute) and inner.func.attr == (
                    "decode" if attr == "encode" else "encode"
                ):
                    outer_enc = _encoding_key(node)
                    inner_enc = _encoding_key(inner)
                    if outer_enc is not None and outer_enc == inner_enc:
                        report(
                            "D8",
                            node,
                            f"redundant .{inner.func.attr}().{attr}()",
                            "Remove the identity encode/decode round-trip.",
                            None,
                        )
            elif (
                attr == "dumps"
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id in json_modules
                and len(node.args) == 1
                and not node.keywords
                and isinstance(node.args[0], ast.Constant)
                and isinstance(node.args[0].value, str)
                and _is_plain_json_string(node.args[0].value)
            ):
                report(
                    "D8",
                    node,
                    "json.dumps on string literal",
                    "Write the quoted string directly instead of calling json.dumps on a plain literal.",
                    None,
                )
            elif (
                attr == "join"
                and len(node.args) == 1
                and not node.keywords
                and isinstance(node.args[0], ast.Call)
                and isinstance(node.args[0].func, ast.Name)
                and node.args[0].func.id == "tuple"
                and len(node.args[0].args) == 1
                and isinstance(node.args[0].args[0], ast.GeneratorExp)
            ):
                report(
                    "D8",
                    node,
                    "join(tuple(gen))",
                    "Pass the generator directly to str.join without wrapping it in tuple(...).",
                    None,
                )
            elif (
                attr == "model_validate_json"
                and len(node.args) == 1
                and isinstance(node.args[0], ast.Call)
                and isinstance(node.args[0].func, ast.Attribute)
                and node.args[0].func.attr == "dumps"
                and isinstance(node.args[0].func.value, ast.Name)
                and node.args[0].func.value.id in json_modules
            ):
                report(
                    "D8",
                    node,
                    "model_validate_json(json.dumps(...))",
                    "Validate the Python object directly instead of round-tripping through json.dumps.",
                    None,
                )
        elif isinstance(node.func, ast.Name):
            if (
                node.func.id == "len"
                and len(node.args) == 1
                and not node.keywords
                and isinstance(node.args[0], ast.ListComp)
            ):
                report(
                    "D8",
                    node,
                    "len([...])",
                    "Use sum(1 for ...) instead of allocating a list only to count elements.",
                    None,
                )
            elif (
                node.func.id == "set"
                and len(node.args) == 1
                and not node.keywords
                and isinstance(node.args[0], ast.Call)
                and isinstance(node.args[0].func, ast.Name)
                and node.args[0].func.id == "frozenset"
            ):
                report(
                    "D8",
                    node,
                    "set(frozenset(...))",
                    "Construct a set directly instead of wrapping a frozenset in set(...).",
                    None,
                )

    elif isinstance(node, ast.Starred):
        if (
            isinstance(node.value, ast.Call)
            and isinstance(node.value.func, ast.Name)
            and node.value.func.id in {"tuple", "list"}
            and len(node.value.args) == 1
            and isinstance(node.value.args[0], ast.GeneratorExp)
        ):
            report(
                "D8",
                node,
                f"*{node.value.func.id}(gen)",
                "Unpack the generator directly without materializing an intermediate collection.",
                None,
            )

    elif isinstance(node, ast.Assign):
        if len(node.targets) == 1 and isinstance(node.value, ast.IfExp):
            target = node.targets[0]
            if isinstance(target, (ast.Name, ast.Attribute)):
                target_text = ast.unparse(target)
                if (
                    ast.unparse(node.value.body) == target_text
                    or ast.unparse(node.value.orelse) == target_text
                ):
                    report(
                        "D8",
                        node,
                        "self-assigning ternary",
                        "Use an explicit if statement instead of assigning a variable back to itself.",
                        None,
                    )

    elif isinstance(node, ast.IfExp):
        if ast.dump(node.test) == ast.dump(node.body):
            report(
                "D8",
                node,
                "redundant x if x else y",
                "Use `x or y` instead of `x if x else y`.",
                None,
            )

    elif isinstance(node, ast.Attribute):
        if _is_tautological_next_projection(node):
            report(
                "D8",
                node,
                f"tautological next(...).{node.attr}",
                "Use the compared value directly instead of projecting the matched attribute back out.",
                None,
            )

    elif isinstance(node, ast.For):
        resolved_heads = _resolved_attr_heads(typed_exact, repo_class_fields, class_field_heads)
        _check_enumerate_unused(node.target, node.iter, node, typed_heads, resolved_heads, report)

    elif isinstance(node, ast.comprehension):
        resolved_heads = _resolved_attr_heads(typed_exact, repo_class_fields, class_field_heads)
        _check_enumerate_unused(
            node.target, node.iter, node.target, typed_heads, resolved_heads, report
        )
        if isinstance(node.target, ast.Name) and node.target.id in enclosing_params:
            report(
                "D8",
                node.target,
                f"comprehension shadows parameter {node.target.id}",
                f"Rename the comprehension variable so it does not shadow parameter `{node.target.id}`.",
                None,
            )

    elif isinstance(node, ast.Compare):
        if (
            len(node.ops) == 1
            and isinstance(node.ops[0], (ast.In, ast.NotIn))
            and len(node.comparators) == 1
            and isinstance(node.comparators[0], (ast.Set, ast.Tuple))
            and len(node.comparators[0].elts) >= 2
        ):
            elements = node.comparators[0].elts
            if all(
                isinstance(el, ast.Attribute) and isinstance(el.value, ast.Name) for el in elements
            ):
                enum_names = {
                    el.value.id
                    for el in elements
                    if isinstance(el, ast.Attribute) and isinstance(el.value, ast.Name)
                }
                if len(enum_names) == 1:
                    enum_name = next(iter(enum_names))
                    declared = repo_enums.get(enum_name)
                    checked = {el.attr for el in elements if isinstance(el, ast.Attribute)}
                    lhs_type = _expr_annotation_name(node.left, typed_exact, class_field_exact)
                    if declared is not None and checked == declared and lhs_type == enum_name:
                        report(
                            "D8",
                            node,
                            f"exhaustive {enum_name} membership",
                            f"Membership test covers every member of {enum_name} and is redundant.",
                            None,
                        )

    elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        _check_assign_then_return(node.body, report)


def _check_assign_then_return(statements: list[ast.stmt], report: ReportCallback) -> None:
    if len(statements) >= 2:
        prev, last = statements[-2], statements[-1]
        if (
            isinstance(last, ast.Return)
            and isinstance(last.value, ast.Name)
            and isinstance(prev, ast.Assign)
            and len(prev.targets) == 1
            and isinstance(prev.targets[0], ast.Name)
            and prev.targets[0].id == last.value.id
        ):
            report(
                "D8",
                last,
                f"assign-then-return {last.value.id}",
                "Return the expression directly instead of assigning it on the previous line.",
                None,
            )
    for stmt in statements:
        if isinstance(stmt, ast.If):
            _check_assign_then_return(stmt.body, report)
            _check_assign_then_return(stmt.orelse, report)
        elif isinstance(stmt, (ast.For, ast.AsyncFor, ast.While)):
            _check_assign_then_return(stmt.body, report)
            _check_assign_then_return(stmt.orelse, report)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _check_assign_then_return(stmt.body, report)
        elif isinstance(stmt, ast.Try):
            _check_assign_then_return(stmt.body, report)
            for handler in stmt.handlers:
                _check_assign_then_return(handler.body, report)
            _check_assign_then_return(stmt.orelse, report)
            _check_assign_then_return(stmt.finalbody, report)
        elif isinstance(stmt, ast.Match):
            for case in stmt.cases:
                _check_assign_then_return(case.body, report)
