"""Tests for the production AI-slop Python rules (E7-E10, L10-L12, D6-D8)."""

from __future__ import annotations

from pathlib import Path, PurePosixPath
from textwrap import dedent

from support import python_rule_findings

from prosys_lint.config import PythonCode
from prosys_lint.python_rules import python_findings


def multi_file_findings(
    directory: Path,
    files: dict[str, str],
    tests: tuple[str, ...] = ("tests",),
) -> list[tuple[str, str, int, str]]:
    """Writes multiple Python files and returns findings as (path, rule, line, subject)."""
    paths: list[PurePosixPath] = []
    for relative, source in sorted(files.items()):
        path = directory / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(dedent(source))
        paths.append(PurePosixPath(relative))
    code = PythonCode(tuple(PurePosixPath(test) for test in tests), ())
    findings = python_findings(directory, code, paths)
    return sorted((item.path, item.rule, item.line, item.subject) for item in findings)


# E7 flags silent except pass/continue, contextlib.suppress, and shutil.rmtree(ignore_errors=True).
def test_e7_reports_silent_swallowing_and_ignores_tests(repository_tmp: Path) -> None:
    source = """\
        import contextlib as ctx
        import shutil

        def cleanup(path):
            try:
                open(path)
            except OSError:
                pass
            for item in [path]:
                try:
                    open(item)
                except ValueError:
                    continue
            with ctx.suppress(OSError):
                open(path)
            shutil.rmtree(path, ignore_errors=True)
            shutil.rmtree(path, ignore_errors=False)
        """
    prod = python_rule_findings(repository_tmp, "src/app/clean.py", source)
    assert prod == [
        ("E7", 7, "cleanup|silent except OSError"),
        ("E7", 12, "cleanup|silent except ValueError"),
        ("E7", 14, "cleanup|contextlib.suppress"),
        ("E7", 16, "cleanup|shutil.rmtree(ignore_errors=True)"),
    ]
    assert python_rule_findings(repository_tmp, "tests/test_clean.py", source) == []


# E8 catches redundant exception tuples, duplicate bodies, no-op re-raises, and catch-and-filter.
def test_e8_reports_redundant_duplicate_noop_and_filter_handlers(repository_tmp: Path) -> None:
    findings = multi_file_findings(
        repository_tmp,
        {
            "src/app/errors.py": """\
                class AppError(ValueError):
                    pass

                class OtherError(RuntimeError):
                    pass
                """,
            "src/app/handlers.py": """\
                import socket
                from app.errors import AppError, OtherError

                def run(action):
                    try:
                        action()
                    except (AppError, ValueError):
                        return 1
                    try:
                        action()
                    except (socket.timeout, OSError):
                        return 2
                    try:
                        action()
                    except OSError:
                        return 3
                    except ValueError:
                        return 3
                    try:
                        action()
                    except OtherError:
                        raise
                    except ValueError:
                        return 4
                    try:
                        action()
                    except (OSError, ValueError) as exc:
                        return 5 if isinstance(exc, OSError) else 6
                """,
        },
    )
    assert findings == [
        ("src/app/handlers.py", "E8", 7, "run|redundant except app.errors.AppError <= ValueError"),
        ("src/app/handlers.py", "E8", 11, "run|redundant except socket.timeout <= OSError"),
        ("src/app/handlers.py", "E8", 17, "run|duplicate except handler"),
        ("src/app/handlers.py", "E8", 21, "run|no-op except app.errors.OtherError: raise"),
        ("src/app/handlers.py", "E8", 27, "run|catch-and-filter exc"),
    ]


# E9 catches 3-arg constant getattr, object.__setattr__/__new__, **.__dict__, and bool-blind int.
def test_e9_reports_reflection_bypasses_and_allows_module_probes(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/reflect.py",
        """\
        import os

        class Box:
            def __new__(cls):
                return object.__new__(cls)

            def mutate(self, item, value):
                flag = getattr(os, "O_NOFOLLOW", 0)
                fallback = getattr(item, "missing", flag)
                object.__setattr__(self, "x", fallback)
                other = object.__new__(Box)
                ok = not isinstance(value, bool) and isinstance(value, (int, float))
                bad = isinstance(value, (int, float))
                return dict(**other.__dict__, ok=ok, bad=bad)
        """,
    )
    assert findings == [
        ("E9", 9, "Box.mutate|getattr('missing')"),
        ("E9", 10, "Box.mutate|object.__setattr__"),
        ("E9", 11, "Box.mutate|object.__new__"),
        ("E9", 13, "Box.mutate|isinstance(..., (int, float))"),
        ("E9", 14, "Box.mutate|**.__dict__"),
    ]


# E10 rejects production assert statements while allowing TYPE_CHECKING and test files.
def test_e10_reports_production_asserts_only(repository_tmp: Path) -> None:
    source = """\
        from typing import TYPE_CHECKING

        if TYPE_CHECKING:
            assert True

        def check(value):
            assert value is not None
            return value
        """
    assert python_rule_findings(repository_tmp, "src/app/check.py", source) == [
        ("E10", 7, "check|assert"),
    ]
    assert python_rule_findings(repository_tmp, "tests/test_check.py", source) == []


# L10 flags complexity-evasion expressions without false-positiving on key-tuple lambdas.
def test_l10_reports_complexity_evasion_expressions(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/evasion.py",
        """\
        def helper(a, b, c, items, cb=lambda: False):
            rank = 1 if a else 2 if b else 3
            built = (list if a else tuple)()
            out = []
            out += [rank] if b else []
            extra = dict(**({"k": 1} if c else {}))
            bound = [x for x in (items,)]
            nested = lambda x: (lambda y: x + y)
            side = lambda x: (out.append(x), extra.clear())
            sort_key = lambda x: (x.lower(), len(x))
            ident = lambda x: x
            eta = lambda: cb()
            return (built, out, extra, bound, nested, side, sort_key, ident, eta)
        """,
    )
    assert findings == [
        ("L10", 1, "helper|lambda default argument"),
        ("L10", 2, "helper|nested ternary"),
        ("L10", 3, "helper|callable ternary"),
        ("L10", 5, "helper|ternary augmented assignment"),
        ("L10", 6, "helper|conditional **{}"),
        ("L10", 7, "helper|single-element tuple comprehension"),
        ("L10", 8, "helper|nested lambda"),
        ("L10", 9, "helper|side-effect tuple lambda"),
        ("L10", 11, "helper|identity lambda"),
        ("L10", 12, "helper|eta-reducible lambda"),
    ]


# L11 flags nested functions in loops, at depth >= 2, or mutating outer locals with nonlocal.
def test_l11_reports_nested_def_evasion(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/nested.py",
        """\
        def outer(items):
            total = 0
            for item in items:
                def in_loop():
                    return item
                total += in_loop()

            def level_one():
                nonlocal total
                total += 1
                def level_two():
                    return total
                return level_two()

            def clean_factory(x):
                return x + 1

            return level_one() + clean_factory(total)
        """,
    )
    assert findings == [
        ("L11", 4, "outer|nested def in_loop in loop"),
        ("L11", 8, "outer|nested def level_one with nonlocal"),
        ("L11", 11, "outer.level_one|deeply nested def level_two"),
    ]


# L12 flags bare/unreasoned/forbidden # noqa directives and trailing EOF section banners.
def test_l12_reports_noqa_slop_and_eof_banners(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/hygiene.py",
        """\
        def reasoned(x):  # noqa: C901 - state machine stays clearer inline
            return x + 1

        def unreasoned(x):  # noqa: C901
            return x + 2

        def forbidden(x):  # noqa: PLR0913 - ignored complexity cap
            return x + 3

        def bare(x):  # noqa
            return x + 4

        # ---- dead section ----
        """,
    )
    assert findings == [
        ("L12", 4, "<module>|unreasoned # noqa: C901"),
        ("L12", 7, "<module>|forbidden # noqa: PLR0913"),
        ("L12", 10, "<module>|bare # noqa"),
        ("L12", 13, "<module>|trailing section banner"),
    ]


# D6 flags duplicate normalized bodies in a module and duplicate docstrings/Protocols across files.
def test_d6_reports_duplicate_bodies_docstrings_and_protocols(repository_tmp: Path) -> None:
    findings = multi_file_findings(
        repository_tmp,
        {
            "src/app/a.py": """\
                from typing import Protocol

                class RunnerA(Protocol):
                    def run(self, task: str) -> int: ...

                def first(a, b):
                    \"\"\"Compute a normalized digest for one input pair.\"\"\"
                    return hash((a, b))

                def second(x, y):
                    return hash((x, y))
                """,
            "src/app/b.py": """\
                from typing import Protocol

                class RunnerB(Protocol):
                    def run(self, task: str) -> int: ...

                def copy_of_first(u, v):
                    \"\"\"Compute a normalized digest for one input pair.\"\"\"
                    return u + v
                """,
        },
    )
    assert findings == [
        ("src/app/a.py", "D6", 10, "<module>|duplicate body of first"),
        ("src/app/b.py", "D6", 3, "RunnerB|duplicate Protocol"),
        ("src/app/b.py", "D6", 6, "copy_of_first|duplicate docstring"),
    ]


# D7 flags unused TypeVars, constant functions, private aliases, mixed/split imports, and schemas.
def test_d7_reports_dead_declarations_aliases_and_schema_slop(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/decl.py",
        """\
        import time
        from dataclasses import dataclass
        from enum import Enum
        from pathlib import Path
        from pathlib import PurePosixPath
        from pydantic import BaseModel, Field
        from time import monotonic
        from typing import TypeVar
        from os.path import join as _join

        _Unused = TypeVar("_Unused")

        def static_banner() -> str:
            return "hello"

        class OldKind(str, Enum):
            A = "a"

        class Payload(BaseModel):
            name: str = Field()

        class TwoPhase:
            def __init__(self) -> None:
                self.value: int

        @dataclass
        class BrokenDataclass:
            first: int

            def run(self) -> int:
                self._hidden = monotonic() + time.monotonic()
                return self.first

            second: int
        """,
    )
    assert findings == [
        ("D7", 5, "<module>|split import from pathlib"),
        ("D7", 7, "<module>|mixed import time"),
        ("D7", 9, "<module>|alias join as _join"),
        ("D7", 11, "<module>|unused _Unused"),
        ("D7", 13, "<module>|constant function static_banner"),
        ("D7", 16, "OldKind|class OldKind(str, Enum)"),
        ("D7", 20, "Payload|empty Field()"),
        ("D7", 24, "TwoPhase|uninitialized self.value"),
        ("D7", 31, "BrokenDataclass|undeclared dataclass attribute self._hidden"),
        ("D7", 34, "BrokenDataclass|BrokenDataclass.second"),
    ]


# D8 flags tautologies, redundant wraps/conversions, shadowing, and exhaustive Enum checks.
def test_d8_reports_tautologies_and_redundant_idioms(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/idioms.py",
        """\
        import json
        from enum import StrEnum

        class Mode(StrEnum):
            FAST = "fast"
            SLOW = "slow"

        def demo(path, root, raw, items: list[object], mode: Mode, model_cls):
            inside = path == root or path.is_relative_to(root)
            reencoded = raw.decode("utf-8").encode("utf-8")
            mode = Mode.FAST if inside else mode
            chosen = path if path else root
            lit = json.dumps("/workspace")
            joined = ",".join(tuple(str(x) for x in items))
            unpacked = [*tuple(x for x in items)]
            count = len([x for x in items])
            as_set = set(frozenset(items))
            validated = model_cls.model_validate_json(json.dumps({"a": 1}))
            shadow = [items for items in items]
            matched = next(x for x in items if x.id == mode).id
            indexed = [idx for idx, _unused in enumerate(items)]
            always = mode in {Mode.FAST, Mode.SLOW}
            result = (reencoded, chosen, lit, joined, unpacked, count, as_set, validated, shadow, matched, indexed, always)
            return result
        """,
    )
    assert findings == [
        ("D8", 9, "demo|redundant == before is_relative_to"),
        ("D8", 10, "demo|redundant .decode().encode()"),
        ("D8", 11, "demo|self-assigning ternary"),
        ("D8", 12, "demo|redundant x if x else y"),
        ("D8", 13, "demo|json.dumps on string literal"),
        ("D8", 14, "demo|join(tuple(gen))"),
        ("D8", 15, "demo|*tuple(gen)"),
        ("D8", 16, "demo|len([...])"),
        ("D8", 17, "demo|set(frozenset(...))"),
        ("D8", 18, "demo|model_validate_json(json.dumps(...))"),
        ("D8", 19, "demo|comprehension shadows parameter items"),
        ("D8", 20, "demo|tautological next(...).id"),
        ("D8", 21, "demo|unused enumerate element"),
        ("D8", 22, "demo|exhaustive Mode membership"),
        ("D8", 24, "demo|assign-then-return result"),
    ]


# Allow comments with a reason exempt each new rule on its reported line.
def test_new_rules_respect_allow_comments(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/allowed.py",
        """\
        def guarded(value):
            assert value is not None  # prosys-lint: allow E10 verified invariant
            try:
                return int(value)
            except ValueError:  # prosys-lint: allow E7 intentional no-op
                pass
        """,
    )
    assert findings == []


# E8 resolves qualified repo hierarchies, re-exports, external bases, and shadowed handlers.
def test_e8_respects_qualified_names_and_repo_definitions(repository_tmp: Path) -> None:
    findings = multi_file_findings(
        repository_tmp,
        {
            "src/app/__init__.py": """\
                from .errors import BaseWorkError, ExhaustedError
                """,
            "src/app/errors.py": """\
                from third_party import ExternalError

                class Error(Exception):
                    pass

                class ValidationError(Exception):
                    pass

                class BaseWorkError(RuntimeError):
                    pass

                class ExhaustedError(BaseWorkError):
                    pass

                class SubExternalError(ExternalError):
                    pass
                """,
            "src/app/handlers.py": """\
                import psycopg2
                import sqlite3
                from pydantic import ValidationError as PydanticValidationError
                from app import BaseWorkError, ExhaustedError
                from app.errors import SubExternalError, ValidationError

                def handle(action):
                    try:
                        action()
                    except (sqlite3.Error, psycopg2.Error):
                        return 1
                    try:
                        action()
                    except (ValidationError, ValueError):
                        return 2
                    try:
                        action()
                    except (PydanticValidationError, ValueError):
                        return 3
                    try:
                        action()
                    except ExhaustedError:
                        raise
                    except BaseWorkError:
                        return 4
                    try:
                        action()
                    except SubExternalError:
                        raise
                    except Exception:  # prosys-lint: allow E2 test boundary
                        return 5
                    try:
                        action()
                    except OSError:
                        return 6
                    except TimeoutError:
                        return 7
                    try:
                        action()
                    except Exception:  # prosys-lint: allow E2 test boundary
                        raise
                    except ValueError:
                        return 8
                """,
        },
    )
    assert findings == [
        (
            "src/app/handlers.py",
            "E8",
            18,
            "handle|redundant except pydantic.ValidationError <= ValueError",
        ),
        (
            "src/app/handlers.py",
            "E8",
            36,
            "handle|shadowed except TimeoutError <= OSError",
        ),
        (
            "src/app/handlers.py",
            "E8",
            42,
            "handle|shadowed except ValueError <= Exception",
        ),
    ]


# E9, L10, L11, and D8 skip idiomatic patterns (frozen __post_init__, decorators, late-bound lambdas,
# explicit bool tuples, early-return bool guards, nullable enums, iterators, and arithmetic +=).
def test_rules_avoid_false_positives_on_idiomatic_python(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/idiomatic.py",
        """\
        from collections.abc import Iterator
        from dataclasses import dataclass
        from enum import StrEnum

        class State(StrEnum):
            ON = "on"
            OFF = "off"

        @dataclass(frozen=True)
        class Frozen:
            value: int

            def __post_init__(self) -> None:
                object.__setattr__(self, "value", abs(self.value))

            def __copy__(self) -> Frozen:
                clone = object.__new__(Frozen)
                object.__setattr__(clone, "value", self.value)
                return clone

        def retry(times: int):
            def decorator(fn):
                def wrapper(*args, **kwargs):
                    return fn(*args, **kwargs)
                return wrapper
            return decorator

        def check_values(
            x: object,
            state: State | None,
            stream: Iterator[str],
            flag: bool,
            view,
        ):
            if isinstance(x, (int, float, bool)):
                return 0
            if isinstance(x, bool):
                return 1
            is_num = isinstance(x, (int, float))
            total = 0
            total += 1 if flag else 0
            late_bound = lambda: view.refresh()
            known = state in {State.ON, State.OFF}
            count = sum(idx for idx, _item in enumerate(stream))
            return (is_num, total, late_bound, known, count)
        """,
    )
    assert findings == []


# L12 catches # noqa inside compound comments and E7/E8 inspect except* blocks too.
def test_l12_compound_noqa_and_trystar_handlers(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/edge.py",
        """\
        def demo(action):
            value = 1  # type: ignore[assignment]  # noqa
            try:
                action()
            except* (TimeoutError, OSError):
                pass
            return value
        """,
    )
    assert findings == [
        ("E7", 5, "demo|silent except (TimeoutError, OSError)"),
        ("E8", 5, "demo|redundant except TimeoutError <= OSError"),
        ("L12", 2, "<module>|bare # noqa"),
    ]
