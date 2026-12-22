"""The production rule against data types that repeat other data types (D12)."""

from __future__ import annotations

import ast
from dataclasses import dataclass

from prosys_lint.error_rules import (
    ExceptionHierarchy,
    class_ancestry,
    local_class_symbols,
    module_name_for_path,
)
from prosys_lint.findings import Finding, allowed, line_text
from prosys_lint.redundancy_rules import ModuleRecord, annotation_head

# Annotations in a class body that declare no field of its instances.
NON_FIELD_ANNOTATIONS = frozenset({"ClassVar", "InitVar", "KW_ONLY"})
# A type with this many fields repeats another type that has all of them.
REPEATED_FIELDS = 3
# Two types that share this many field names repeat each other even if both have further fields.
SHARED_FIELDS = 5


@dataclass(frozen=True)
class DataType:
    """A class whose annotations declare fields, such as a dataclass or a Pydantic model."""

    record: ModuleRecord
    node: ast.ClassDef
    # Whether an imported package declares it, so that only the repository's side can change.
    imported: bool
    # The data types that it inherits from, itself included, by module-qualified name.
    lineage: frozenset[str]
    fields: frozenset[str]
    # Whether it declares fields that it does not inherit.
    adds_fields: bool


def declared_fields(node: ast.ClassDef) -> frozenset[str]:
    """Lists the fields that a class itself declares, or none if it is not a data type."""
    bases = {annotation_head(base) for base in node.bases}
    methods = {stmt.name for stmt in node.body if isinstance(stmt, ast.FunctionDef)}
    if "Protocol" in bases or "__init__" in methods:
        return frozenset()
    return frozenset(
        stmt.target.id
        for stmt in node.body
        if isinstance(stmt, ast.AnnAssign)
        and isinstance(stmt.target, ast.Name)
        and annotation_head(stmt.annotation) not in NON_FIELD_ANNOTATIONS
    )


def data_types(
    records: list[ModuleRecord], imported: list[ModuleRecord], hierarchy: ExceptionHierarchy
) -> dict[str, DataType]:
    """Maps module-qualified names to data types: the imported ones, then the repository's own."""
    declared: dict[str, tuple[ModuleRecord, ast.ClassDef, bool, frozenset[str]]] = {}
    for position, record in enumerate([*imported, *records]):
        module = module_name_for_path(record.path, hierarchy.init_dirs)
        symbols = local_class_symbols(record.tree, module)
        for node in ast.walk(record.tree):
            if isinstance(node, ast.ClassDef) and node.name in symbols:
                fields = declared_fields(node)
                if fields:
                    name = symbols[node.name]
                    declared[name] = (record, node, position < len(imported), fields)
    types: dict[str, DataType] = {}
    for name, (record, node, is_imported, own) in declared.items():
        lineage = frozenset(class_ancestry(name, hierarchy) & declared.keys())
        inherited = {field for ancestor in lineage - {name} for field in declared[ancestor][3]}
        types[name] = DataType(
            record, node, is_imported, lineage, own | inherited, not own <= inherited
        )
    return types


def used_names(records: list[ModuleRecord]) -> set[str]:
    """Collects the names that the modules mention outside the base lists of classes."""
    used: set[str] = set()
    for record in records:
        in_bases: set[ast.AST] = set()
        for node in ast.walk(record.tree):
            if isinstance(node, ast.ClassDef):
                in_bases.update(child for base in node.bases for child in ast.walk(base))
            elif isinstance(node, ast.Name) and node not in in_bases:
                used.add(node.id)
            elif isinstance(node, ast.Attribute) and node not in in_bases:
                used.add(node.attr)
    return used


def extension(name: str, types: dict[str, DataType], used: set[str]) -> DataType | None:
    """Returns the nearest type in use that a data type extends with further fields, if any."""
    if not types[name].adds_fields:
        return None
    ancestors = [types[ancestor] for ancestor in sorted(types[name].lineage - {name})]
    in_use = [item for item in ancestors if item.imported or item.node.name in used]
    return max(in_use, key=lambda item: len(item.lineage), default=None)


def repetition(current: DataType, other: DataType, earlier: bool) -> str | None:
    """Describes how a data type repeats an unrelated one, unless the other one is reported."""
    if current.lineage & other.lineage:
        return None
    shared = current.fields & other.fields
    # Of two types with the same fields, the later one is the copy. An imported type is not
    # reported, so the repository's type is reported even if it has further fields.
    contained = shared == current.fields and (earlier or shared != other.fields)
    if len(shared) >= REPEATED_FIELDS and (
        contained or (other.imported and shared == other.fields)
    ):
        return f"repeats the fields of {other.node.name}"
    if earlier and len(shared) >= SHARED_FIELDS and shared not in (current.fields, other.fields):
        return f"shares {len(shared)} fields with {other.node.name}"
    return None


def repeated_type(
    name: str, types: dict[str, DataType], used: set[str]
) -> tuple[str, DataType] | None:
    """Finds the first data type that another one repeats, with the way in which it does."""
    base = extension(name, types, used)
    if base is not None:
        return f"extends {base.node.name}", base
    earlier = True
    for other_name, other in types.items():
        if other_name == name:
            earlier = False
            continue
        detail = repetition(types[name], other, earlier)
        if detail is not None:
            return detail, other
    return None


def repeated_type_findings(
    records: list[ModuleRecord], imported: list[ModuleRecord], hierarchy: ExceptionHierarchy
) -> list[Finding]:
    """Checks D12: a data type that extends, repeats or largely shares the fields of another one."""
    types = data_types(records, imported, hierarchy)
    used = used_names(records)
    findings: list[Finding] = []
    for name, current in types.items():
        line = current.node.lineno
        if current.imported or allowed(line_text(current.record.lines, line), "D12"):
            continue
        repeated = repeated_type(name, types, used)
        if repeated is not None:
            detail, other = repeated
            findings.append(
                Finding(
                    "D12",
                    current.record.path.as_posix(),
                    line,
                    f"{current.node.name}|{detail}",
                    f"Use the type at {other.record.path.as_posix()}:{other.node.lineno}, or merge "
                    "the two types, instead of declaring another one.",
                )
            )
    return findings
