"""Production error-handling and runtime-safety rules (E7, E8, E9, E10)."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from pathlib import PurePosixPath

from prosys_lint.findings import ReportCallback

BUILTIN_EXCEPTION_BASES: dict[str, tuple[str, ...]] = {
    "BaseException": (),
    "Exception": ("BaseException",),
    "ArithmeticError": ("Exception",),
    "AssertionError": ("Exception",),
    "AttributeError": ("Exception",),
    "BufferError": ("Exception",),
    "EOFError": ("Exception",),
    "ImportError": ("Exception",),
    "LookupError": ("Exception",),
    "MemoryError": ("Exception",),
    "NameError": ("Exception",),
    "OSError": ("Exception",),
    "ReferenceError": ("Exception",),
    "RuntimeError": ("Exception",),
    "StopAsyncIteration": ("Exception",),
    "StopIteration": ("Exception",),
    "SyntaxError": ("Exception",),
    "SystemError": ("Exception",),
    "TypeError": ("Exception",),
    "ValueError": ("Exception",),
    "Warning": ("Exception",),
    "FloatingPointError": ("ArithmeticError",),
    "OverflowError": ("ArithmeticError",),
    "ZeroDivisionError": ("ArithmeticError",),
    "IndexError": ("LookupError",),
    "KeyError": ("LookupError",),
    "ModuleNotFoundError": ("ImportError",),
    "UnboundLocalError": ("NameError",),
    "BlockingIOError": ("OSError",),
    "ChildProcessError": ("OSError",),
    "ConnectionError": ("OSError",),
    "EnvironmentError": ("OSError",),
    "FileExistsError": ("OSError",),
    "FileNotFoundError": ("OSError",),
    "IOError": ("OSError",),
    "InterruptedError": ("OSError",),
    "IsADirectoryError": ("OSError",),
    "NotADirectoryError": ("OSError",),
    "PermissionError": ("OSError",),
    "ProcessLookupError": ("OSError",),
    "TimeoutError": ("OSError",),
    "socket.error": ("OSError",),
    "socket.timeout": ("TimeoutError",),
    "BrokenPipeError": ("ConnectionError",),
    "ConnectionAbortedError": ("ConnectionError",),
    "ConnectionRefusedError": ("ConnectionError",),
    "ConnectionResetError": ("ConnectionError",),
    "NotImplementedError": ("RuntimeError",),
    "RecursionError": ("RuntimeError",),
    "IndentationError": ("SyntaxError",),
    "TabError": ("IndentationError",),
    "UnicodeError": ("ValueError",),
    "UnicodeDecodeError": ("UnicodeError",),
    "UnicodeEncodeError": ("UnicodeError",),
    "UnicodeTranslateError": ("UnicodeError",),
    "json.JSONDecodeError": ("ValueError",),
    "binascii.Error": ("ValueError",),
    "pydantic.ValidationError": ("ValueError",),
    "subprocess.SubprocessError": ("Exception",),
    "subprocess.TimeoutExpired": ("subprocess.SubprocessError",),
    "subprocess.CalledProcessError": ("subprocess.SubprocessError",),
}

UMBRELLA_EXCEPTIONS = frozenset(
    {"Exception", "BaseException", "RuntimeError", "OSError", "LookupError", "ArithmeticError"}
)
OBJECT_DUNDER_ALLOW_METHODS = frozenset(
    {
        "__init__",
        "__post_init__",
        "__setattr__",
        "__delattr__",
        "__new__",
        "__reduce__",
        "__reduce_ex__",
        "__copy__",
        "__deepcopy__",
        "__setstate__",
    }
)


def exception_name(
    node: ast.AST | None,
    imported_symbols: dict[str, str] | None = None,
    module_aliases: dict[str, str] | None = None,
) -> str | None:
    """Returns a resolved dotted exception class name when the node is a Name or Attribute chain."""
    raw = _raw_dotted_name(node)
    if raw is None:
        return None
    if "." not in raw:
        if imported_symbols and raw in imported_symbols:
            return imported_symbols[raw]
        return raw
    head, tail = raw.split(".", 1)
    if module_aliases and head in module_aliases:
        return f"{module_aliases[head]}.{tail}"
    return raw


def _raw_dotted_name(node: ast.AST | None) -> str | None:
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        prefix = _raw_dotted_name(node.value)
        if prefix is not None:
            return f"{prefix}.{node.attr}"
    return None


@dataclass(frozen=True)
class ExceptionHierarchy:
    """Resolved exception class inheritance and module re-exports across a repository."""

    bases: dict[str, tuple[str, ...]]
    reexports: dict[str, str]
    init_dirs: frozenset[PurePosixPath]

    def canonical(self, name: str) -> str:
        seen: set[str] = set()
        current = name
        while current in self.reexports and current not in seen:
            seen.add(current)
            current = self.reexports[current]
        return current


def module_name_for_path(path: PurePosixPath, init_dirs: frozenset[PurePosixPath]) -> str:
    """Derives the dotted module name of a repository Python file."""
    if path.parent in init_dirs:
        package_dir = path.parent
        while package_dir.parent in init_dirs:
            package_dir = package_dir.parent
        relative = path.relative_to(package_dir.parent)
    elif len(path.parts) > 1 and path.parts[0] in {"src", "lib"}:
        relative = PurePosixPath(*path.parts[1:])
    else:
        relative = path
    parts = (
        relative.parent.parts if relative.name == "__init__.py" else relative.with_suffix("").parts
    )
    return ".".join(parts)


def resolve_relative_module(
    module_name: str, is_package: bool, level: int, target: str | None
) -> str | None:
    """Resolves a relative `from ... import` module against the importing module's package."""
    if level <= 0:
        return target
    parts = module_name.split(".") if module_name else []
    package_parts = parts if is_package else parts[:-1]
    up = level - 1
    if up > len(package_parts):
        return None
    prefix = package_parts[: len(package_parts) - up]
    if target:
        return ".".join([*prefix, target])
    return ".".join(prefix) or None


def local_class_symbols(tree: ast.Module, module_name: str) -> dict[str, str]:
    """Maps uniquely defined class names in one module to their module-qualified names."""
    counts: dict[str, int] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef):
            counts[node.name] = counts.get(node.name, 0) + 1
    prefix = f"{module_name}." if module_name else ""
    return {name: f"{prefix}{name}" for name, count in counts.items() if count == 1}


def collect_exception_hierarchy(
    modules: list[tuple[PurePosixPath, ast.Module]],
) -> ExceptionHierarchy:
    """Merges builtin/stdlib exception bases with module-qualified repo class bases."""
    init_dirs = frozenset(path.parent for path, _ in modules if path.name == "__init__.py")
    merged: dict[str, tuple[str, ...]] = dict(BUILTIN_EXCEPTION_BASES)
    reexports: dict[str, str] = {}
    for path, tree in modules:
        mod_name = module_name_for_path(path, init_dirs)
        is_package = path.name == "__init__.py"
        local_symbols = local_class_symbols(tree, mod_name)
        imported_symbols: dict[str, str] = {}
        module_aliases: dict[str, str] = {}
        for stmt in tree.body:
            if isinstance(stmt, ast.Import):
                for alias in stmt.names:
                    local = alias.asname or alias.name
                    module_aliases[local] = alias.name
            elif isinstance(stmt, ast.ImportFrom):
                target_mod = resolve_relative_module(mod_name, is_package, stmt.level, stmt.module)
                if target_mod:
                    for alias in stmt.names:
                        if alias.name != "*":
                            local = alias.asname or alias.name
                            target = f"{target_mod}.{alias.name}"
                            imported_symbols[local] = target
                            if mod_name and local not in local_symbols:
                                reexports[f"{mod_name}.{local}"] = target
        symbol_map = {**imported_symbols, **local_symbols}
        # Scripts import a module next to them by its file name, without the directory.
        if path.parent not in init_dirs and mod_name != path.stem:
            for local in symbol_map:
                reexports.setdefault(f"{path.stem}.{local}", f"{mod_name}.{local}")
        for node in ast.walk(tree):
            if isinstance(node, ast.ClassDef) and node.name in local_symbols:
                bases = tuple(
                    name
                    for base in node.bases
                    if (name := exception_name(base, symbol_map, module_aliases)) is not None
                )
                merged[local_symbols[node.name]] = bases
    return ExceptionHierarchy(bases=merged, reexports=reexports, init_dirs=init_dirs)


def class_ancestry(name: str, hierarchy: ExceptionHierarchy) -> set[str]:
    """Lists a class and every class that it inherits from in the resolved hierarchy."""
    visited: set[str] = set()
    queue = [hierarchy.canonical(name)]
    while queue:
        current = queue.pop()
        if current not in visited:
            visited.add(current)
            queue.extend(hierarchy.canonical(base) for base in hierarchy.bases.get(current, ()))
    return visited


def is_known_subclass(sub: str, sup: str, hierarchy: ExceptionHierarchy) -> bool:
    """Reports whether `sub` is equal to or inherits from `sup` in the resolved hierarchy."""
    return hierarchy.canonical(sup) in class_ancestry(sub, hierarchy)


def _handler_exception_names(
    handler: ast.ExceptHandler,
    imported_symbols: dict[str, str],
    module_aliases: dict[str, str],
) -> list[str | None]:
    if handler.type is None:
        return ["BaseException"]
    if isinstance(handler.type, ast.Tuple):
        return [
            exception_name(element, imported_symbols, module_aliases)
            for element in handler.type.elts
        ]
    return [exception_name(handler.type, imported_symbols, module_aliases)]


def _is_bare_reraise_only(body: list[ast.stmt]) -> bool:
    return len(body) == 1 and isinstance(body[0], ast.Raise) and body[0].exc is None


def _is_silent_body(body: list[ast.stmt]) -> bool:
    if len(body) != 1:
        return False
    stmt = body[0]
    if isinstance(stmt, (ast.Pass, ast.Continue)):
        return True
    return (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Constant)
        and stmt.value.value is Ellipsis
    )


def _isinstance_targets(
    node: ast.AST,
    var_name: str,
    imported_symbols: dict[str, str],
    module_aliases: dict[str, str],
) -> list[str]:
    targets: list[str] = []
    for child in ast.walk(node):
        if (
            isinstance(child, ast.Call)
            and isinstance(child.func, ast.Name)
            and child.func.id == "isinstance"
            and len(child.args) == 2
            and isinstance(child.args[0], ast.Name)
            and child.args[0].id == var_name
        ):
            second = child.args[1]
            elements = second.elts if isinstance(second, ast.Tuple) else [second]
            for element in elements:
                name = exception_name(element, imported_symbols, module_aliases)
                if name is not None:
                    targets.append(name)
    return targets


def _has_bare_raise(body: list[ast.stmt]) -> bool:
    for stmt in body:
        for child in ast.walk(stmt):
            if isinstance(child, ast.Raise) and child.exc is None:
                return True
    return False


def _check_redundant_exception_list(
    names: list[str | None],
    node: ast.AST,
    hierarchy: ExceptionHierarchy,
    report: ReportCallback,
    context_label: str,
) -> None:
    resolved = [name for name in names if name is not None]
    reported: set[tuple[str, str]] = set()
    for index, first in enumerate(resolved):
        canon_first = hierarchy.canonical(first)
        for other_index, second in enumerate(resolved):
            if index == other_index:
                continue
            canon_second = hierarchy.canonical(second)
            if canon_first == canon_second and index < other_index:
                pair = (canon_first, canon_second)
                if pair not in reported:
                    reported.add(pair)
                    report(
                        "E8",
                        node,
                        f"redundant {context_label} {first}",
                        f"Remove the duplicate exception type {first}.",
                        None,
                    )
            elif canon_first != canon_second and is_known_subclass(first, second, hierarchy):
                pair = (canon_first, canon_second)
                if pair not in reported:
                    reported.add(pair)
                    report(
                        "E8",
                        node,
                        f"redundant {context_label} {first} <= {second}",
                        f"{first} is already a subclass of {second}; remove the redundant type.",
                        None,
                    )


def _has_complete_ancestry(name: str | None, hierarchy: ExceptionHierarchy) -> bool:
    """Reports whether every ancestor chain of `name` resolves cleanly to `BaseException`."""
    if name is None:
        return False
    visited: set[str] = set()
    queue = [hierarchy.canonical(name)]
    while queue:
        current = queue.pop()
        if current in visited:
            continue
        visited.add(current)
        if current not in hierarchy.bases:
            return False
        bases = hierarchy.bases[current]
        if not bases and current != "BaseException":
            return False
        for parent in bases:
            queue.append(hierarchy.canonical(parent))
    return True


def check_try_handlers(
    node: ast.Try | ast.TryStar,
    hierarchy: ExceptionHierarchy,
    imported_symbols: dict[str, str],
    module_aliases: dict[str, str],
    report: ReportCallback,
) -> None:
    """Checks E7 (silent pass/continue) and E8 (redundant/shadowed/no-op/filter except)."""
    seen_bodies: set[str] = set()
    previous_caught: list[str] = []
    for index, handler in enumerate(node.handlers):
        if _is_silent_body(handler.body):
            caught = ast.unparse(handler.type) if handler.type is not None else "bare"
            report(
                "E7",
                handler,
                f"silent except {caught}",
                "Handle, log, or narrow the failure instead of silently ignoring it.",
                None,
            )

        names = _handler_exception_names(handler, imported_symbols, module_aliases)
        if isinstance(handler.type, ast.Tuple):
            _check_redundant_exception_list(names, handler, hierarchy, report, "except")

        reported_shadowed: set[str] = set()
        for name in names:
            if name is None:
                continue
            canon_name = hierarchy.canonical(name)
            if canon_name in reported_shadowed:
                continue
            for previous in previous_caught:
                if is_known_subclass(name, previous, hierarchy):
                    reported_shadowed.add(canon_name)
                    detail = (
                        f"shadowed except {name}"
                        if canon_name == hierarchy.canonical(previous)
                        else f"shadowed except {name} <= {previous}"
                    )
                    report(
                        "E8",
                        handler,
                        detail,
                        f"{name} is already caught by an earlier {previous} handler.",
                        None,
                    )
                    break

        if _is_bare_reraise_only(handler.body):
            later_handlers = node.handlers[index + 1 :]
            if later_handlers:
                later_names = [
                    name
                    for later in later_handlers
                    for name in _handler_exception_names(later, imported_symbols, module_aliases)
                ]
                if all(_has_complete_ancestry(name, hierarchy) for name in later_names):
                    for name in names:
                        if not _has_complete_ancestry(name, hierarchy):
                            continue
                        if name is not None and not any(
                            later_name is not None
                            and (
                                is_known_subclass(name, later_name, hierarchy)
                                or is_known_subclass(later_name, name, hierarchy)
                            )
                            for later_name in later_names
                        ):
                            report(
                                "E8",
                                handler,
                                f"no-op except {name}: raise",
                                f"{name} is not caught by any later handler; remove the no-op re-raise.",
                                None,
                            )
        else:
            body_dump = ast.dump(ast.Module(body=handler.body, type_ignores=[]))
            if body_dump in seen_bodies:
                report(
                    "E8",
                    handler,
                    "duplicate except handler",
                    "Combine handlers with identical bodies into one except tuple.",
                    None,
                )
            seen_bodies.add(body_dump)

        if handler.name is not None:
            checked_types = _isinstance_targets(
                ast.Module(body=handler.body, type_ignores=[]),
                handler.name,
                imported_symbols,
                module_aliases,
            )
            if checked_types:
                resolved = [name for name in names if name is not None]
                is_tuple_rediscriminate = isinstance(handler.type, ast.Tuple) and any(
                    any(is_known_subclass(checked, member, hierarchy) for member in resolved)
                    for checked in checked_types
                )
                is_umbrella_filter = _has_bare_raise(handler.body) and any(
                    member in UMBRELLA_EXCEPTIONS for member in resolved
                )
                if is_tuple_rediscriminate or is_umbrella_filter:
                    report(
                        "E8",
                        handler,
                        f"catch-and-filter {handler.name}",
                        "Split into specific except clauses instead of branching with isinstance.",
                        None,
                    )

        previous_caught.extend(name for name in names if name is not None)


def check_suppress_call(
    node: ast.Call,
    hierarchy: ExceptionHierarchy,
    imported_symbols: dict[str, str],
    module_aliases: dict[str, str],
    report: ReportCallback,
) -> None:
    """Reports E7 on `contextlib.suppress(...)` and E8 on redundant exception args."""
    report(
        "E7",
        node,
        "contextlib.suppress",
        "Handle or narrow the expected failure instead of suppressing exceptions.",
        None,
    )
    if len(node.args) >= 2:
        names = [exception_name(arg, imported_symbols, module_aliases) for arg in node.args]
        _check_redundant_exception_list(names, node, hierarchy, report, "suppress")


def check_rmtree_ignore_errors(node: ast.Call, report: ReportCallback) -> None:
    """Reports E7 on `shutil.rmtree(..., ignore_errors=True)`."""
    for keyword in node.keywords:
        if (
            keyword.arg == "ignore_errors"
            and isinstance(keyword.value, ast.Constant)
            and keyword.value.value is True
        ):
            report(
                "E7",
                node,
                "shutil.rmtree(ignore_errors=True)",
                "Handle missing directories explicitly instead of ignoring all removal errors.",
                None,
            )


def _is_bool_isinstance_for(node: ast.AST, target_dump: str) -> bool:
    for child in ast.walk(node):
        if (
            isinstance(child, ast.Call)
            and isinstance(child.func, ast.Name)
            and child.func.id == "isinstance"
            and len(child.args) == 2
            and ast.dump(child.args[0]) == target_dump
            and isinstance(child.args[1], ast.Name)
            and child.args[1].id == "bool"
        ):
            return True
    return False


def _is_exiting_body(body: list[ast.stmt]) -> bool:
    return bool(body) and isinstance(body[-1], (ast.Return, ast.Raise, ast.Continue, ast.Break))


def _block_statement_lists(container: ast.AST) -> list[list[ast.stmt]]:
    if isinstance(container, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        return [container.body]
    if isinstance(container, (ast.If, ast.For, ast.AsyncFor, ast.While)):
        return [container.body, container.orelse]
    if isinstance(container, (ast.With, ast.AsyncWith, ast.ExceptHandler, ast.match_case)):
        return [container.body]
    if isinstance(container, (ast.Try, ast.TryStar)):
        return [container.body, container.orelse, container.finalbody]
    return []


def _has_prior_bool_exit(
    stmt: ast.AST,
    container: ast.AST,
    target_dump: str,
) -> bool:
    for statements in _block_statement_lists(container):
        for index, sibling in enumerate(statements):
            if sibling is stmt:
                for prior in statements[:index]:
                    if (
                        isinstance(prior, ast.If)
                        and _is_bool_isinstance_for(prior.test, target_dump)
                        and _is_exiting_body(prior.body)
                    ):
                        return True
                return False
    return False


def _has_bool_guard(
    call: ast.Call,
    parents: dict[ast.AST, ast.AST],
) -> bool:
    target_dump = ast.dump(call.args[0])
    child: ast.AST = call
    current = parents.get(call)
    while current is not None:
        if isinstance(current, (ast.BoolOp, ast.IfExp)):
            if _is_bool_isinstance_for(current, target_dump):
                return True
        if isinstance(current, ast.If):
            if _is_bool_isinstance_for(current.test, target_dump):
                return True
        if isinstance(child, ast.stmt) and _has_prior_bool_exit(child, current, target_dump):
            return True
        if isinstance(current, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Module)):
            break
        child = current
        current = parents.get(current)
    return False


def check_reflection_and_bypasses(
    node: ast.Call,
    parents: dict[ast.AST, ast.AST],
    imported_modules: set[str],
    enclosing_function: str | None,
    report: ReportCallback,
) -> None:
    """Checks E9: 3-arg constant getattr, object.__setattr__/__new__, **.__dict__, bool-blind int."""
    if isinstance(node.func, ast.Name):
        if (
            node.func.id == "getattr"
            and len(node.args) == 3
            and not node.keywords
            and isinstance(node.args[1], ast.Constant)
            and isinstance(node.args[1].value, str)
        ):
            target = node.args[0]
            if not (isinstance(target, ast.Name) and target.id in imported_modules):
                report(
                    "E9",
                    node,
                    f"getattr({node.args[1].value!r})",
                    "Access typed attributes directly instead of using a speculative getattr default.",
                    None,
                )
        elif (
            node.func.id == "isinstance"
            and len(node.args) == 2
            and isinstance(node.args[1], ast.Tuple)
        ):
            names = {element.id for element in node.args[1].elts if isinstance(element, ast.Name)}
            if (
                {"int", "float"}.issubset(names)
                and "bool" not in names
                and not _has_bool_guard(node, parents)
            ):
                report(
                    "E9",
                    node,
                    "isinstance(..., (int, float))",
                    "Guard against bool when checking isinstance(..., (int, float)).",
                    None,
                )

    elif (
        isinstance(node.func, ast.Attribute)
        and isinstance(node.func.value, ast.Name)
        and node.func.value.id == "object"
        and node.func.attr in {"__setattr__", "__new__"}
        and enclosing_function not in OBJECT_DUNDER_ALLOW_METHODS
    ):
        report(
            "E9",
            node,
            f"object.{node.func.attr}",
            f"Avoid bypassing encapsulation with object.{node.func.attr}.",
            None,
        )

    for keyword in node.keywords:
        if (
            keyword.arg is None
            and isinstance(keyword.value, ast.Attribute)
            and keyword.value.attr == "__dict__"
        ):
            report(
                "E9",
                node,
                "**.__dict__",
                "Pass explicit fields instead of unpacking __dict__.",
                None,
            )


def is_type_checking_guard(test: ast.expr) -> bool:
    """Reports whether an `if` test is `TYPE_CHECKING` or `typing.TYPE_CHECKING`."""
    if isinstance(test, ast.Name):
        return test.id == "TYPE_CHECKING"
    return isinstance(test, ast.Attribute) and test.attr == "TYPE_CHECKING"


def check_production_assert(
    node: ast.Assert,
    parents: dict[ast.AST, ast.AST],
    report: ReportCallback,
) -> None:
    """Checks E10: reject `assert` statements in production code outside TYPE_CHECKING."""
    current = parents.get(node)
    while current is not None:
        if isinstance(current, ast.If) and is_type_checking_guard(current.test):
            return
        current = parents.get(current)
    report(
        "E10",
        node,
        "assert",
        "Raise an explicit exception or narrow types instead of using assert in production code.",
        None,
    )
