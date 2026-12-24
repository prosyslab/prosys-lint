"""The production rules against declarations, fields and parameters without a use (D13, D14, D15).

The rules compare names and not types: a name counts as used when any production module mentions it,
whatever object it belongs to. So D13 and D14 can miss an unused name. D15 reads the calls of a name
and leaves out those that cannot reach the function.
"""

from __future__ import annotations

import ast
import builtins
import re
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import PurePosixPath

from prosys_lint.error_rules import module_name_for_path, resolve_relative_module
from prosys_lint.findings import Finding, LintError, allowed, line_text
from prosys_lint.redundancy_rules import (
    TYPEVAR_FACTORIES,
    FunctionNode,
    ModuleRecord,
    annotation_head,
    class_bases,
    class_lineage,
    data_fields,
    declared_names,
    decorator_names,
    is_dataclass,
    scope_statements,
)
from prosys_lint.structure_rules import OWN_RECEIVERS

IDENTIFIER = re.compile(r"[A-Za-z_]\w*")
# A string such as "name", "package.module.name" or "package.module:name", which code can resolve.
IDENTIFIER_PATH = re.compile(r"[A-Za-z_]\w*(?:[.:][A-Za-z_]\w*)*")
# An import in a string of Python code, such as a launcher script or an argument of `python -c`.
IMPORT_STATEMENT = re.compile(r"(?:^|[\n;])\s*(?:from\s+[\w.]+\s+)?import\s+\w")
# A replacement field of a format string that reads an attribute, such as "{task.name}".
FORMAT_ATTRIBUTES = re.compile(r"\{\w*((?:\.\w+)+)")
# A quoted type with parameters or alternatives, such as "list[Part]" or "Part | None".
TYPE_EXPRESSION = re.compile(r"[\w.\[\], |]*[\[|][\w.\[\], |]*")
# Calls whose arguments are types, which may be quoted.
TYPE_ARGUMENT_CALLS = TYPEVAR_FACTORIES | {"NewType", "assert_type", "cast"}
# Decorators that neither register the definition anywhere nor change how it is called.
TRANSPARENT_DECORATORS = frozenset(
    {
        "asynccontextmanager",
        "cache",
        "classmethod",
        "contextmanager",
        "dataclass",
        "final",
        "lru_cache",
        "runtime_checkable",
        "staticmethod",
        "total_ordering",
    }
)
# Calls that read the fields of an object by their names or all together.
READ_BY_NAME = frozenset({"attrgetter", "getattr", "hasattr"})
READ_WHOLE = frozenset({"TypeAdapter", "asdict", "astuple", "fields", "vars"})
# A name that often means something else, so that only a call of it reads an object.
READ_WHOLE_CALL = "fields"
READ_WHOLE_ATTRIBUTES = frozenset({"__dataclass_fields__", "__dict__"})
# Bases that call no method of a class on their own.
PASSIVE_BASES = frozenset({"ABC", "Generic", "Protocol", "object"})


@dataclass(frozen=True)
class PublicApi:
    """The declarations that other repositories use, which the `api` key names."""

    # Names of modules whose declarations are all public.
    modules: frozenset[str]
    # Module-qualified names of single declarations.
    declarations: frozenset[str]

    def covers(self, module: str, name: str) -> bool:
        return module in self.modules or f"{module}.{name}" in self.declarations


@dataclass(frozen=True)
class NamedModule:
    """A parsed module with its dotted name."""

    record: ModuleRecord
    name: str
    # Every node of the module, which most checks read.
    nodes: tuple[ast.AST, ...]
    # The names that imports bind, with the modules and the names that they can stand for. They
    # include what the modules of the repository import in turn.
    imports: dict[str, set[tuple[str, str]]]

    def allows(self, line: int, rule: str) -> bool:
        return allowed(line_text(self.record.lines, line), rule)

    def finding(self, rule: str, line: int, subject: str, message: str) -> Finding:
        return Finding(rule, self.record.path.as_posix(), line, subject, message)


@dataclass(frozen=True)
class Declaration:
    """A function, class or constant at the top level of a module."""

    module: NamedModule
    name: str
    line: int
    mentions: frozenset[str]


@dataclass(frozen=True)
class CallIndex:
    """The calls of a set of modules by the called name, and the names that they use otherwise."""

    # The calls that can reach a function of the repository.
    calls: dict[str, list[ast.Call]]
    # Names that a module passes on, stores, renames or puts in a string: their calls are unknown.
    references: frozenset[str]


def called_name(call: ast.Call) -> str | None:
    if isinstance(call.func, ast.Name):
        return call.func.id
    if isinstance(call.func, ast.Attribute):
        return call.func.attr
    return None


def annotations(node: ast.AST) -> ast.expr | None:
    if isinstance(node, (ast.arg, ast.AnnAssign)):
        return node.annotation
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        return node.returns
    return None


def string_names(value: str) -> list[str]:
    """Lists the names in a string that is a dotted name or contains code with an import."""
    if IDENTIFIER_PATH.fullmatch(value) or IMPORT_STATEMENT.search(value):
        return IDENTIFIER.findall(value)
    return []


def annotation_names(annotation: ast.expr | None) -> set[str]:
    """Collects every name in an annotation, including those in quoted annotations."""
    names: set[str] = set()
    if annotation is None:
        return names
    for node in ast.walk(annotation):
        if isinstance(node, ast.Name):
            names.add(node.id)
        elif isinstance(node, ast.Attribute):
            names.add(node.attr)
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            names.update(IDENTIFIER.findall(node.value))
    return names


def mentioned_names(nodes: Iterable[ast.AST]) -> set[str]:
    """Collects the names that code reads, including those in annotations and strings."""
    names: set[str] = set()
    for node in nodes:
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Store):
            names.add(node.id)
        elif isinstance(node, ast.Attribute):
            names.add(node.attr)
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            names.update(string_names(node.value))
        elif isinstance(node, ast.Call) and called_name(node) in TYPE_ARGUMENT_CALLS:
            for argument in [*node.args, *(keyword.value for keyword in node.keywords)]:
                names.update(annotation_names(argument))
        elif isinstance(node, ast.TypeAlias) or (
            isinstance(node, ast.AnnAssign) and annotation_head(node.annotation) == "TypeAlias"
        ):
            names.update(annotation_names(node.value))
        elif isinstance(node, ast.Subscript):
            for item in ast.walk(node.slice):
                if isinstance(item, ast.Constant) and isinstance(item.value, str):
                    if TYPE_EXPRESSION.fullmatch(item.value):
                        names.update(IDENTIFIER.findall(item.value))
        names.update(annotation_names(annotations(node)))
    return names


def imported_names(name: str, record: ModuleRecord) -> dict[str, set[tuple[str, str]]]:
    """Maps the names that `from` imports bind to the modules and names that they stand for.

    One name can stand for several, as in `try: from fast import parse` with a fallback.
    """
    found: dict[str, set[tuple[str, str]]] = {}
    for node in ast.walk(record.tree):
        if isinstance(node, ast.ImportFrom):
            source = (
                resolve_relative_module(name, record.is_package(), node.level, node.module) or ""
            )
            for alias in node.names:
                found.setdefault(alias.asname or alias.name, set()).add((source, alias.name))
    return found


def original_names(module: NamedModule, names: Iterable[str]) -> set[str]:
    """Adds the imported names behind the names that a module gives them."""
    return {
        *names,
        *(original for name in names for _, original in module.imports.get(name, ())),
    }


def named_modules(
    records: list[ModuleRecord], init_dirs: frozenset[PurePosixPath]
) -> list[NamedModule]:
    modules: list[NamedModule] = []
    for record in records:
        name = module_name_for_path(record.path, init_dirs)
        nodes = tuple(ast.walk(record.tree))
        modules.append(NamedModule(record, name, nodes, imported_names(name, record)))
    follow_imports(modules)
    return modules


def import_names(module: NamedModule) -> list[str]:
    """Names a module as an import can: a script leaves out the directories above it."""
    parts = module.name.split(".")
    return [".".join(parts[start:]) for start in range(len(parts))]


def modules_by_import(modules: list[NamedModule]) -> dict[str, NamedModule]:
    """Maps full module names, and shorter ones that only one module can have, to the modules."""
    candidates: dict[str, list[NamedModule]] = {}
    for module in modules:
        for name in import_names(module):
            candidates.setdefault(name, []).append(module)
    return {name: found[0] for name, found in candidates.items() if len(found) == 1} | {
        module.name: module for module in modules
    }


def follow_imports(modules: list[NamedModule]) -> None:
    """Adds to each imported name what it stands for in the module that it comes from."""
    by_import = modules_by_import(modules)
    for module in modules:
        for origins in module.imports.values():
            waiting = list(origins)
            while waiting:
                source, name = waiting.pop()
                if source in by_import:
                    found = by_import[source].imports.get(name, set()) - origins
                    origins.update(found)
                    waiting.extend(found)


def can_register(decorators: list[ast.expr]) -> bool:
    """Reports whether a decorator can pass the definition on, which hides its uses."""
    return any(
        not (names := decorator_names([decorator])) or names - TRANSPARENT_DECORATORS
        for decorator in decorators
    )


def runs_elsewhere(statement: ast.stmt, name: str) -> bool:
    """Reports whether a framework or another rule takes care of a declaration."""
    if name.startswith("pytest_") or name == "_" or (name[:2] == "__" and name[-2:] == "__"):
        return True
    if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        return can_register(statement.decorator_list)
    # D7 reports unused type variables.
    return (
        isinstance(statement, ast.Assign)
        and isinstance(statement.value, ast.Call)
        and called_name(statement.value) in TYPEVAR_FACTORIES
    )


def exported_declaration(
    module: NamedModule, name: str, modules: dict[str, NamedModule], declarations: frozenset[str]
) -> str | None:
    """Finds the declaration behind a name of a module, which can import it from another one."""
    origins = {
        (module.name, name),
        *module.imports.get(name, ()),
        *((source, name) for source, _ in module.imports.get("*", ())),
    }
    names = {
        f"{modules[source].name}.{original}" for source, original in origins if source in modules
    }
    return min(names & declarations, default=None)


def public_api(entries: tuple[str, ...], modules: list[NamedModule]) -> PublicApi:
    """Resolves the `api` entries, each of which has to name a module or a declaration."""
    by_import = modules_by_import(modules)
    declarations = frozenset(
        f"{module.name}.{name}"
        for module in modules
        for statement in scope_statements(module.record.tree.body)
        for name in declared_names(statement)
    )
    public_modules: list[NamedModule] = []
    public: set[str] = set()
    unknown: list[str] = []
    for entry in entries:
        owner, _, name = entry.rpartition(".")
        if entry in by_import:
            module = by_import[entry]
            stars = {source for source, _ in module.imports.get("*", ())}
            public_modules.extend([module, *(by_import[item] for item in stars & by_import.keys())])
        elif owner in by_import and (
            found := exported_declaration(by_import[owner], name, by_import, declarations)
        ):
            public.add(found)
        else:
            unknown.append(entry)
    # A module offers what it imports as well.
    exports = {
        exported_declaration(module, name, by_import, declarations)
        for module in public_modules
        for name in module.imports
    }
    public.update(name for name in exports if name is not None)
    if unknown:
        raise LintError(
            f"[python]: `api` names what no production module declares: {', '.join(sorted(unknown))}"
        )
    return PublicApi(frozenset(module.name for module in public_modules), frozenset(public))


def reexported_names(module: NamedModule, statement: ast.stmt) -> set[str]:
    """Lists the names that the imports of a statement pass on to the users of its module."""
    return {
        alias.name
        for item in scope_statements([statement])
        if isinstance(item, ast.ImportFrom)
        for alias in item.names
        if module.record.is_package() or alias.asname == alias.name
    }


def star_imports(modules: list[NamedModule]) -> set[str]:
    """Names the modules whose declarations a star import takes over."""
    sources = {source for module in modules for source, _ in module.imports.get("*", ())}
    return {module.name for module in modules if sources.intersection(import_names(module))}


def registered_classes(modules: list[NamedModule]) -> set[str]:
    """Names the classes that a base class can find without a mention of their names."""
    classes = [node for _, node in class_nodes(modules)]
    bases = class_bases(classes)
    if any(
        isinstance(node, ast.Attribute) and node.attr == "__subclasses__"
        for module in modules
        for node in module.nodes
    ):
        return {name for name in bases if bases[name] & bases.keys()}
    registries = {
        node.name
        for node in classes
        if any("__init_subclass__" in declared_names(item) for item in scope_statements(node.body))
        or any(
            keyword.arg == "metaclass" and annotation_head(keyword.value) != "ABCMeta"
            for keyword in node.keywords
        )
    }
    return {name for name in bases if (class_lineage(name, bases) - {name}) & registries}


def split_declarations(
    modules: list[NamedModule], api: PublicApi
) -> tuple[list[Declaration], set[str]]:
    """Separates the declarations that need a use from the names that the other code mentions."""
    declarations: list[Declaration] = []
    live: set[str] = set()
    starred, registered = star_imports(modules), registered_classes(modules)
    for module in modules:
        for statement in module.record.tree.body:
            names = original_names(module, mentioned_names(ast.walk(statement)))
            names.update(reexported_names(module, statement))
            declared = declared_names(statement)
            if (
                not declared
                or module.name in starred
                or module.allows(statement.lineno, "D13")
                or any(runs_elsewhere(statement, name) for name in declared)
                or (isinstance(statement, ast.ClassDef) and statement.name in registered)
                or any(api.covers(module.name, name) for name in declared)
            ):
                live.update(names)
                continue
            declarations.extend(
                Declaration(module, name, statement.lineno, frozenset(names)) for name in declared
            )
    return declarations, live


def unused_declaration_findings(
    modules: list[NamedModule], tests: list[NamedModule], api: PublicApi
) -> list[Finding]:
    """Checks D13: a top-level declaration that no running production code reaches by name."""
    waiting, live = split_declarations(modules, api)
    while reached := [item for item in waiting if item.name in live]:
        waiting = [item for item in waiting if item.name not in live]
        for item in reached:
            live.update(item.mentions)
    in_tests = {
        name for test in tests for name in original_names(test, mentioned_names(test.nodes))
    }
    return [
        item.module.finding(
            "D13",
            item.line,
            f"{item.name}|{'used only by tests' if item.name in in_tests else 'unused'}",
            "No production code uses this declaration; delete it, with the tests that only test it.",
        )
        for item in waiting
    ]


def class_nodes(modules: list[NamedModule]) -> list[tuple[NamedModule, ast.ClassDef]]:
    return [
        (module, node)
        for module in modules
        for node in module.nodes
        if isinstance(node, ast.ClassDef)
    ]


def reads_unknown_name(call: ast.Call) -> bool:
    """Reports whether a call such as `getattr` gets the name of the field from a variable."""
    names = call.args if called_name(call) == "attrgetter" else call.args[1:2]
    return any(not isinstance(argument, ast.Constant) for argument in names)


def named_readers(modules: list[NamedModule]) -> set[str]:
    """Names the functions that read the field that one of their parameters names."""
    return {
        function.name
        for _, function in function_nodes(modules)
        for node in ast.walk(function)
        if isinstance(node, ast.Call)
        and called_name(node) in READ_BY_NAME
        and reads_unknown_name(node)
    }


def field_reads(module: NamedModule, fields: dict[str, set[str]], named: set[str]) -> set[str]:
    """Collects the attributes that a module reads directly, by name or by pattern.

    `named` holds the functions that get the name of a field from their caller.
    """
    names: set[str] = set()
    strings = [
        node.value
        for node in module.nodes
        if isinstance(node, ast.Constant) and isinstance(node.value, str)
    ]
    for value in strings:
        for path in FORMAT_ATTRIBUTES.findall(value):
            names.update(IDENTIFIER.findall(path))
    for node in module.nodes:
        if isinstance(node, ast.Call) and original_names(module, [called_name(node) or ""]) & named:
            names.update(
                name
                for argument in ast.walk(node)
                if isinstance(argument, ast.Constant) and isinstance(argument.value, str)
                for name in string_names(argument.value)
            )
        if isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Load):
            names.add(node.attr)
        elif isinstance(node, ast.MatchClass):
            names.update(node.kwd_attrs)
            if node.patterns:
                names.update(fields.get(annotation_head(node.cls) or "", ()))
        elif isinstance(node, ast.Call) and called_name(node) in READ_BY_NAME:
            # The name can be any string of the module if the call does not show it.
            values = (
                strings
                if reads_unknown_name(node)
                else [item.value for item in node.args if isinstance(item, ast.Constant)]
            )
            for value in values:
                if isinstance(value, str):
                    names.update(string_names(value))
    return names


def function_nodes(modules: list[NamedModule]) -> Iterator[tuple[NamedModule, FunctionNode]]:
    for module in modules:
        for node in module.nodes:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                yield module, node


def loaded_names(node: ast.AST) -> set[str]:
    return {child.id for child in ast.walk(node) if isinstance(child, ast.Name)}


def whole_readers(modules: list[NamedModule], foreign: set[str]) -> set[str]:
    """Names the functions that read an object as a whole.

    These are the known ones and those that pass one of their parameters on to such a function, for
    example a helper that writes an object as JSON. A class in `foreign`, such as a JSON encoder,
    reads an object if one of its methods does, because code outside the repository calls it.
    """
    readers = set(READ_WHOLE)
    passing = [
        (node.name, set(declared_names(statement)))
        for _, node in class_nodes(modules)
        if node.name in foreign
        for statement in node.body
        if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    for module, function in function_nodes(modules):
        # Those of the functions inside it as well, such as `default=lambda item: item.__dict__`.
        parameters = {item.arg for item in ast.walk(function) if isinstance(item, ast.arg)}
        for node in ast.walk(function):
            if isinstance(node, ast.Attribute) and node.attr in READ_WHOLE_ATTRIBUTES:
                if loaded_names(node.value) & parameters:
                    readers.add(function.name)
            elif isinstance(node, ast.Call):
                arguments = [*node.args, *(keyword.value for keyword in node.keywords)]
                used = {name for argument in arguments for name in loaded_names(argument)}
                if used & parameters:
                    # `map(asdict, rows)` passes the reader itself as an argument.
                    callees = {called_name(node) or "", *(used - {READ_WHOLE_CALL})}
                    passing.append((function.name, original_names(module, callees)))
    while found := {name for name, callees in passing if callees & readers} - readers:
        readers.update(found)
    return readers


def reads_whole_objects(module: NamedModule, readers: set[str]) -> bool:
    called = {
        name for node in module.nodes if isinstance(node, ast.Call) and (name := called_name(node))
    }
    mentioned = {
        node.id if isinstance(node, ast.Name) else node.attr
        for node in module.nodes
        if isinstance(node, (ast.Name, ast.Attribute)) and isinstance(node.ctx, ast.Load)
    }
    return bool(
        original_names(module, called) & readers
        or original_names(module, mentioned) & (readers - {READ_WHOLE_CALL})
        or mentioned & READ_WHOLE_ATTRIBUTES
    )


def foreign_classes(classes: list[ast.ClassDef], bases: dict[str, frozenset[str]]) -> set[str]:
    """Names the classes with a base outside the repository, which can use any of their members."""
    foreign = {
        node.name
        for node in classes
        for base in node.bases
        # A class named like its base extends the class of another package.
        if (head := annotation_head(base) or "") == node.name
        or head not in bases.keys() | PASSIVE_BASES
    }
    return {name for name in bases if class_lineage(name, bases) & foreign}


def held_types(modules: list[NamedModule], fields: dict[str, set[str]]) -> dict[str, set[str]]:
    """Maps a name to the names of the types that its value, its result or its fields can hold.

    `fields` maps classes to the names in the annotations of their fields, inherited ones included.
    A function without an annotation of its result can hold every type that it mentions.
    """
    held = {name: set(names) for name, names in fields.items()}
    for _, function in function_nodes(modules):
        found = held.setdefault(function.name, set())
        if function.returns is not None:
            found.update(annotation_names(function.returns))
            continue
        found.update(mentioned_names(ast.walk(function)))
    for module in modules:
        for statement in scope_statements(module.record.tree.body):
            if isinstance(statement, ast.TypeAlias):
                held.setdefault(statement.name.id, set()).update(annotation_names(statement.value))
            elif isinstance(statement, (ast.Assign, ast.AnnAssign)) and statement.value is not None:
                for name in declared_names(statement):
                    held.setdefault(name, set()).update(mentioned_names(ast.walk(statement.value)))
    return held


def whole_types(modules: list[NamedModule], bases: dict[str, frozenset[str]]) -> set[str]:
    """Names the types whose objects code may read as a whole, for example to serialize them.

    A module that does so can hold objects of the types that it mentions, and of the types that
    these names lead to: results of functions, values of constants, fields and subclasses. A class
    with a base outside the repository, such as a Pydantic model, counts as read as a whole.
    """
    classes = [node for _, node in class_nodes(modules)]
    own: dict[str, set[str]] = {}
    for node in classes:
        for item in ast.walk(node):
            # A field in the body of the class, or an attribute such as `self.rows: list[Row] = []`.
            if isinstance(item, ast.AnnAssign) and (
                item in node.body or isinstance(item.target, ast.Attribute)
            ):
                own.setdefault(node.name, set()).update(annotation_names(item.annotation))
    held = held_types(
        modules,
        {
            name: {item for base in class_lineage(name, bases) for item in own.get(base, ())}
            for name in bases
        },
    )
    for name, heads in bases.items():
        for head in heads:
            # An object of a subclass can stand wherever the base is named.
            held.setdefault(head, set()).add(name)
    whole = foreign_classes(classes, bases)
    readers = whole_readers(modules, whole)
    for module in modules:
        if reads_whole_objects(module, readers):
            whole.update(original_names(module, mentioned_names(module.nodes)))
    waiting = list(whole)
    while waiting:
        found = held.get(waiting.pop(), set()) - whole
        whole.update(found)
        waiting.extend(found)
    # An object holds the fields that its class inherits.
    return whole.union(*(class_lineage(name, bases) for name in whole & bases.keys()))


def is_ordered(node: ast.ClassDef) -> bool:
    """Reports whether a dataclass compares its fields to order its objects."""
    return any(
        keyword.arg == "order"
        and isinstance(keyword.value, ast.Constant)
        and keyword.value.value is True
        for decorator in node.decorator_list
        if isinstance(decorator, ast.Call)
        for keyword in decorator.keywords
    )


def outer_declarations(modules: list[NamedModule]) -> dict[ast.AST, str]:
    """Maps classes and functions to the top-level declarations that contain them."""
    return {
        node: name
        for module in modules
        for statement in scope_statements(module.record.tree.body)
        if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
        for name in declared_names(statement)
        for node in ast.walk(statement)
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    }


def unread_field_findings(
    modules: list[NamedModule], tests: list[NamedModule], api: PublicApi
) -> list[Finding]:
    """Checks D14: a dataclass field that production code writes but never reads."""
    classes = class_nodes(modules)
    bases = class_bases(node for _, node in classes)
    own: dict[str, set[str]] = {}
    for _, node in classes:
        own.setdefault(node.name, set()).update(field.id for field in data_fields(node))
    fields = {
        name: {field for base in class_lineage(name, bases) for field in own.get(base, ())}
        for name in bases
    }
    named = named_readers(modules)
    read = {name for module in modules for name in field_reads(module, fields, named)}
    in_tests = {name for test in tests for name in field_reads(test, fields, named)}
    whole = whole_types(modules, bases)
    outer = outer_declarations(modules)
    findings: list[Finding] = []
    for module, node in classes:
        if (
            not is_dataclass(node)
            or is_ordered(node)
            or can_register(node.decorator_list)
            or node.name in whole
            or api.covers(module.name, outer.get(node, ""))
        ):
            continue
        for field in data_fields(node):
            if field.id not in read and not module.allows(field.lineno, "D14"):
                detail = "read only by tests" if field.id in in_tests else "never read"
                findings.append(
                    module.finding(
                        "D14",
                        field.lineno,
                        f"{node.name}.{field.id}|{detail}",
                        "No production code reads this field; delete it and the code that fills it.",
                    )
                )
    return findings


def entry_points(modules: list[NamedModule]) -> set[str]:
    """Names the functions that a module calls when it runs as a script."""
    return {
        name
        for module in modules
        for statement in module.record.tree.body
        if (
            isinstance(statement, ast.If)
            and "__name__" in mentioned_names(ast.walk(statement.test))
        )
        or (module.record.path.name == "__main__.py" and not declared_names(statement))
        for node in ast.walk(statement)
        if isinstance(node, ast.Call)
        for name in original_names(module, [called_name(node) or ""])
    }


def outside_names(module: NamedModule, repository: set[str]) -> set[str]:
    """Names what a module gets only from outside the repository, builtins included."""
    # The names that the repository binds, on some path at least.
    bound = {
        name
        for name, origins in module.imports.items()
        if any({source, f"{source}.{item}"} & repository for source, item in origins)
    }
    outside = set(module.imports)
    for node in module.nodes:
        if isinstance(node, ast.Import):
            for alias in node.names:
                names = bound if alias.name in repository else outside
                names.add(alias.asname or alias.name.split(".", 1)[0])
        elif isinstance(node, ast.arg):
            bound.add(node.arg)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            bound.add(node.id)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            bound.add(node.name)
    if "*" not in module.imports:
        outside.update(set(dir(builtins)) - module.imports.keys())
    return outside - bound


def call_index(modules: list[NamedModule], repository: set[str]) -> CallIndex:
    """Indexes the calls that can reach a function of the modules that `repository` names."""
    calls: dict[str, list[ast.Call]] = {}
    references: set[str] = set()
    for module in modules:
        called: set[ast.expr] = set()
        outside = outside_names(module, repository)
        references.update(
            original
            for name, origins in module.imports.items()
            for _, original in origins
            if original != name
        )
        for node in module.nodes:
            if isinstance(node, ast.Call):
                name = called_name(node)
                if name is not None:
                    called.add(node.func)
                    function = node.func
                    target = function.value if isinstance(function, ast.Attribute) else function
                    if not (isinstance(target, ast.Name) and target.id in outside):
                        calls.setdefault(name, []).append(node)
            elif isinstance(node, ast.Constant) and isinstance(node.value, str):
                references.update(string_names(node.value))
            elif node not in called:
                if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                    references.add(node.id)
                elif isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Load):
                    references.add(node.attr)
    return CallIndex(calls, frozenset(references))


@dataclass(frozen=True)
class Signature:
    """A function or method whose calls the repository shows completely."""

    module: NamedModule
    node: FunctionNode
    # Whether it is a method.
    method: bool

    def has_decorator(self, name: str) -> bool:
        return name in decorator_names(self.node.decorator_list)

    def positional(self) -> list[ast.arg]:
        arguments = [*self.node.args.posonlyargs, *self.node.args.args]
        # A call does not pass the instance or the class.
        return (
            arguments[1:] if self.method and not self.has_decorator("staticmethod") else arguments
        )

    def defaults(self) -> list[ast.arg]:
        """Lists the parameters that have a default."""
        arguments = [*self.node.args.posonlyargs, *self.node.args.args]
        optional = arguments[len(arguments) - len(self.node.args.defaults) :]
        keywords = zip(self.node.args.kwonlyargs, self.node.args.kw_defaults, strict=True)
        return [*optional, *(argument for argument, default in keywords if default is not None)]

    def reached_by(self, call: ast.Call) -> bool:
        """Reports whether a call of the same name can be a call of this function."""
        return not self.method or isinstance(call.func, ast.Attribute)

    def may_wrap(self, call: ast.Call, class_names: set[str]) -> bool:
        """Reports whether a method calls its own name on another object.

        The object can be a child of the same class or an object of another class that it wraps.
        """
        return (
            self.method
            and isinstance(call.func, ast.Attribute)
            and annotation_head(call.func.value) not in OWN_RECEIVERS | class_names
            and any(node is call for node in ast.walk(self.node))
        )

    def passed(self, call: ast.Call, class_names: set[str]) -> set[str] | None:
        """Names the parameters that a call passes, or none if the call does not show them."""
        if any(isinstance(argument, ast.Starred) for argument in call.args) or any(
            keyword.arg is None for keyword in call.keywords
        ):
            return None
        # `Owner.method(instance, value)` passes the instance as the first argument.
        if (
            self.method
            and isinstance(call.func, ast.Attribute)
            and annotation_head(call.func.value) in class_names
            and not self.has_decorator("classmethod")
            and not self.has_decorator("staticmethod")
        ):
            return None
        names = [argument.arg for argument in self.positional()[: len(call.args)]]
        return {*names, *(keyword.arg for keyword in call.keywords if keyword.arg is not None)}


def signatures(modules: list[NamedModule], api: PublicApi) -> list[Signature]:
    """Lists the functions whose name has one definition and that nothing else can call."""
    classes = [node for _, node in class_nodes(modules)]
    bases = class_bases(classes)
    foreign = foreign_classes(classes, bases)
    # Installed scripts call the same functions, which the repository does not show.
    scripts = entry_points(modules)
    outer = outer_declarations(modules)
    owners = {
        statement: node.name
        for node in classes
        for statement in scope_statements(node.body)
        if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    found: dict[str, list[Signature | None]] = {name: [None] for name in bases}
    for module in modules:
        for node in module.nodes:
            if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            known = not (
                owners.get(node) in foreign
                or node.name in scripts
                or can_register(node.decorator_list)
                or node.name.startswith("__")
                or api.covers(module.name, outer.get(node, ""))
            )
            found.setdefault(node.name, []).append(
                Signature(module, node, node in owners) if known else None
            )
    return [
        items[0]
        for items in found.values()
        if len(items) == 1 and items[0] is not None and items[0].defaults()
    ]


def passed_parameters(
    signature: Signature, index: CallIndex, class_names: set[str]
) -> list[set[str]] | None:
    """Lists the parameters that each call passes, or none if some call is unknown.

    The list is empty if no call is certain to be a call of this function.
    """
    name = signature.node.name
    if name in index.references:
        return None
    calls = [call for call in index.calls.get(name, []) if signature.reached_by(call)]
    if all(signature.may_wrap(call, class_names) for call in calls):
        return []
    passed = [signature.passed(call, class_names) for call in calls]
    known = [names for names in passed if names is not None]
    return known if len(known) == len(passed) else None


def needless_default_findings(
    modules: list[NamedModule], tests: list[NamedModule], api: PublicApi
) -> list[Finding]:
    """Checks D15: an optional parameter that no call passes, or a default that no call uses."""
    repository = {name for module in [*modules, *tests] for name in import_names(module)}
    production, in_tests = call_index(modules, repository), call_index(tests, repository)
    # A renamed import of a class is a name of the class as well.
    class_names = {node.name for _, node in class_nodes(modules)}
    class_names.update(
        name
        for module in [*modules, *tests]
        for name, origins in module.imports.items()
        if any(original in class_names for _, original in origins)
    )
    findings: list[Finding] = []
    for signature in signatures(modules, api):
        calls = passed_parameters(signature, production, class_names)
        test_calls = passed_parameters(signature, in_tests, class_names)
        if not calls:
            continue
        for argument in signature.defaults():
            if signature.module.allows(argument.lineno, "D15"):
                continue
            name = argument.arg
            if not any(name in passed for passed in calls):
                detail = "parameter never passed"
                message = (
                    "No production call passes this parameter; replace it by its default value, or "
                    "pass it from the caller that owns the value."
                )
            elif test_calls is not None and all(name in item for item in [*calls, *test_calls]):
                detail = "default never used"
                message = "Every call passes this parameter; remove its default value."
            else:
                continue
            findings.append(
                signature.module.finding(
                    "D15", argument.lineno, f"{signature.node.name}|{detail}: {name}", message
                )
            )
    return findings


def usage_findings(
    records: list[ModuleRecord],
    test_records: list[ModuleRecord],
    api_entries: tuple[str, ...],
    init_dirs: frozenset[PurePosixPath],
) -> list[Finding]:
    """Checks the rules against production code that nothing needs."""
    modules = named_modules(records, init_dirs)
    tests = named_modules(test_records, init_dirs)
    api = public_api(api_entries, modules)
    return [
        *unused_declaration_findings(modules, tests, api),
        *unread_field_findings(modules, tests, api),
        *needless_default_findings(modules, tests, api),
    ]
