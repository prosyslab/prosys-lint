"""Production complexity-evasion and lint-hygiene rules (L10, L11, L12)."""

from __future__ import annotations

import ast
import io
import re
import tokenize

from prosys_lint.findings import ReportCallback

FORBIDDEN_NOQA_CODES = frozenset({"PLR0911", "PLR0912", "PLR0913", "PLR0914", "PLR0915", "PLC0415"})
NOQA_PREFIX = re.compile(r"#\s*noqa\b(.*)$", re.IGNORECASE)
NOQA_CODES = re.compile(r"^\s*:\s*([A-Z]+[0-9]+(?:\s*,\s*[A-Z]+[0-9]+)*)(.*)$")
EOF_BANNER = re.compile(r"^#\s*[-=]{4,}")


def _is_empty_literal(node: ast.AST) -> bool:
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        return not node.elts
    if isinstance(node, ast.Dict):
        return not node.keys
    if isinstance(node, ast.Constant):
        return node.value in {"", b""}
    return False


def _has_no_args(arguments: ast.arguments) -> bool:
    return not (
        arguments.posonlyargs
        or arguments.args
        or arguments.kwonlyargs
        or arguments.vararg
        or arguments.kwarg
    )


def _is_single_positional_arg(arguments: ast.arguments) -> str | None:
    if (
        arguments.posonlyargs
        or arguments.kwonlyargs
        or arguments.vararg
        or arguments.kwarg
        or len(arguments.args) != 1
    ):
        return None
    return arguments.args[0].arg


def check_complexity_evasion(
    node: ast.AST,
    parents: dict[ast.AST, ast.AST],
    report: ReportCallback,
) -> None:
    """Checks L10: nested/callable/augassign IfExp, cond **{}, 1-tuple comp, sloppy lambdas."""
    if isinstance(node, ast.IfExp):
        parent = parents.get(node)
        if not isinstance(parent, ast.IfExp) and (
            isinstance(node.body, ast.IfExp) or isinstance(node.orelse, ast.IfExp)
        ):
            report(
                "L10",
                node,
                "nested ternary",
                "Replace nested ternary expressions with explicit if/elif/else statements.",
                None,
            )

    elif isinstance(node, ast.Call):
        if isinstance(node.func, ast.IfExp):
            report(
                "L10",
                node,
                "callable ternary",
                "Select the callable in an explicit branch instead of calling a ternary.",
                None,
            )
        for keyword in node.keywords:
            if keyword.arg is None and isinstance(keyword.value, ast.IfExp):
                empty_branch = (
                    isinstance(keyword.value.body, ast.Dict) and not keyword.value.body.keys
                ) or (isinstance(keyword.value.orelse, ast.Dict) and not keyword.value.orelse.keys)
                if empty_branch:
                    report(
                        "L10",
                        node,
                        "conditional **{}",
                        "Pass explicit keyword arguments instead of unpacking a conditional empty dict.",
                        None,
                    )

    elif isinstance(node, ast.AugAssign) and isinstance(node.value, ast.IfExp):
        if _is_empty_literal(node.value.body) or _is_empty_literal(node.value.orelse):
            report(
                "L10",
                node,
                "ternary augmented assignment",
                "Use an explicit if statement instead of augmented assignment with an empty ternary branch.",
                None,
            )

    elif isinstance(node, ast.comprehension):
        if isinstance(node.iter, ast.Tuple) and len(node.iter.elts) == 1:
            report(
                "L10",
                node.iter,
                "single-element tuple comprehension",
                "Bind the value in a local variable or statement instead of looping over a 1-tuple.",
                None,
            )

    elif isinstance(node, ast.Lambda):
        parent = parents.get(node)
        cursor = parent
        while cursor is not None:
            if isinstance(cursor, ast.Lambda):
                report(
                    "L10",
                    node,
                    "nested lambda",
                    "Use a named helper or explicit statements instead of nesting lambdas.",
                    None,
                )
                break
            cursor = parents.get(cursor)

        if isinstance(node.body, ast.Tuple) and not (
            isinstance(parent, ast.keyword) and parent.arg == "key"
        ):
            param_names = {
                arg.arg
                for arg in [
                    *node.args.posonlyargs,
                    *node.args.args,
                    *node.args.kwonlyargs,
                ]
            }
            outer_method_calls = sum(
                1
                for element in node.body.elts
                if isinstance(element, ast.Call)
                and isinstance(element.func, ast.Attribute)
                and isinstance(element.func.value, ast.Name)
                and element.func.value.id not in param_names
            )
            if outer_method_calls >= 2:
                report(
                    "L10",
                    node,
                    "side-effect tuple lambda",
                    "Use a small named function instead of packing multiple calls into a tuple lambda.",
                    None,
                )

        single_arg = _is_single_positional_arg(node.args)
        if (
            single_arg is not None
            and isinstance(node.body, ast.Name)
            and node.body.id == single_arg
        ):
            report(
                "L10",
                node,
                "identity lambda",
                "Remove the identity lambda.",
                None,
            )
        elif (
            _has_no_args(node.args)
            and isinstance(node.body, ast.Call)
            and not node.body.args
            and not node.body.keywords
            and isinstance(node.body.func, ast.Name)
        ):
            report(
                "L10",
                node,
                "eta-reducible lambda",
                "Pass the callable directly instead of wrapping a zero-argument call in lambda.",
                None,
            )

    elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        defaults = [*node.args.defaults, *(d for d in node.args.kw_defaults if d is not None)]
        for default in defaults:
            if isinstance(default, ast.Lambda):
                report(
                    "L10",
                    default,
                    "lambda default argument",
                    "Use None or a named helper instead of a lambda default argument.",
                    None,
                )


def _is_returned_by(
    inner: ast.FunctionDef | ast.AsyncFunctionDef,
    outer: ast.FunctionDef | ast.AsyncFunctionDef,
) -> bool:
    return any(
        isinstance(stmt, ast.Return)
        and isinstance(stmt.value, ast.Name)
        and stmt.value.id == inner.name
        for stmt in outer.body
    )


def _is_decorator_factory_chain(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    enclosing: list[ast.FunctionDef | ast.AsyncFunctionDef],
) -> bool:
    if len(enclosing) != 2:
        return False
    return _is_returned_by(node, enclosing[0]) and _is_returned_by(enclosing[0], enclosing[1])


def check_nested_definition(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    parents: dict[ast.AST, ast.AST],
    report: ReportCallback,
) -> None:
    """Checks L11: nested `def` inside a loop, nested at depth >= 2, or using `nonlocal`."""
    enclosing: list[ast.FunctionDef | ast.AsyncFunctionDef] = []
    in_loop = False
    cursor = parents.get(node)
    while cursor is not None:
        if isinstance(cursor, (ast.FunctionDef, ast.AsyncFunctionDef)):
            enclosing.append(cursor)
        elif isinstance(cursor, (ast.For, ast.AsyncFor, ast.While)) and not enclosing:
            in_loop = True
        cursor = parents.get(cursor)

    if in_loop:
        report(
            "L11",
            node,
            f"nested def {node.name} in loop",
            "Hoist functions defined inside loops to module or class scope.",
            None,
        )
    if len(enclosing) >= 2 and not _is_decorator_factory_chain(node, enclosing):
        report(
            "L11",
            node,
            f"deeply nested def {node.name}",
            "Avoid nesting functions more than one level deep.",
            None,
        )
    if enclosing and _contains_direct_nonlocal(node):
        report(
            "L11",
            node,
            f"nested def {node.name} with nonlocal",
            "Return values or hold explicit state instead of mutating outer locals via nonlocal.",
            None,
        )


def _contains_direct_nonlocal(func: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    stack: list[ast.AST] = list(func.body)
    while stack:
        current = stack.pop()
        if isinstance(current, ast.Nonlocal):
            return True
        if isinstance(current, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        stack.extend(ast.iter_child_nodes(current))
    return False


def check_comments_and_banners(source: str, report: ReportCallback) -> None:
    """Checks L12: unreasoned/forbidden `# noqa` comments and trailing EOF section banners."""
    tokens = list(tokenize.generate_tokens(io.StringIO(source).readline))
    for token in tokens:
        if token.type != tokenize.COMMENT:
            continue
        text = token.string.strip()
        match = NOQA_PREFIX.search(text)
        if match is None:
            continue
        rest = match.group(1)
        line = token.start[0]
        if not rest.strip():
            report(
                "L12",
                None,
                "bare # noqa",
                "Specify the suppressed rule code and a reason, or fix the finding.",
                line,
            )
            continue
        code_match = NOQA_CODES.match(rest)
        if code_match is None:
            report(
                "L12",
                None,
                "bare # noqa",
                "Specify the suppressed rule code and a reason, or fix the finding.",
                line,
            )
            continue
        codes = [code.strip().upper() for code in code_match.group(1).split(",")]
        trailing = code_match.group(2).strip()
        forbidden = sorted(code for code in codes if code in FORBIDDEN_NOQA_CODES)
        if forbidden:
            report(
                "L12",
                None,
                f"forbidden # noqa: {', '.join(forbidden)}",
                "Fix the complexity or import structure instead of suppressing this rule.",
                line,
            )
        elif not any(character.isalpha() for character in trailing):
            report(
                "L12",
                None,
                f"unreasoned # noqa: {', '.join(codes)}",
                "State the reason after the # noqa code, or fix the underlying issue.",
                line,
            )

    lines = source.split("\n")
    for line_number in range(len(lines), 0, -1):
        stripped = lines[line_number - 1].strip()
        if not stripped:
            continue
        if EOF_BANNER.match(stripped):
            report(
                "L12",
                None,
                "trailing section banner",
                "Remove orphaned section banner comments at the end of the file.",
                line_number,
            )
        break
