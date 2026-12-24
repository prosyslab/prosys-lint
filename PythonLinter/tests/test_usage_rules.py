"""Tests for the rules against unused code (D13, D14, D15), private access (L13) and `api`."""

from __future__ import annotations

from pathlib import Path

import pytest
from support import repository_findings
from test_cli import write_repository

from prosys_lint.cli import main


# A helper of an unused function is unused as well, and a use in a test does not count.
def test_d13_reports_declarations_that_running_code_does_not_reach(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/report.py": """\
                import logging

                LOG = logging.getLogger(__name__)
                WIDTH = 80


                def line(text):
                    return text[:WIDTH]


                def table(rows):
                    return [_cell(row) for row in rows]


                def _cell(row):
                    return _cell(row[1:]) if row else line(str(row))


                class Old:
                    pass
                """,
            "src/app/__main__.py": """\
                from app.report import line as show

                if __name__ == "__main__":
                    print(show("ready"))
                """,
            "tests/test_report.py": """\
                from app.report import table

                # A table has one cell per row.
                def test_table():
                    assert len(table(["a"])) == 1
                """,
        },
    )
    assert findings == [
        ("src/app/report.py", "D13", 3, "LOG|unused"),
        ("src/app/report.py", "D13", 11, "table|used only by tests"),
        ("src/app/report.py", "D13", 15, "_cell|unused"),
        ("src/app/report.py", "D13", 19, "Old|unused"),
    ]


# D13 accepts what a framework, a string, a package or an allow comment keeps in use.
def test_d13_accepts_indirect_uses(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/__init__.py": """\
                from app.core import exported

                __version__ = "1"
                """,
            "src/app/core.py": """\
                from app.registry import register


                def exported():
                    return _shared()


                def _shared():
                    return [1]


                @register
                def handler():
                    return [2]


                def loaded():
                    return [3]


                def launched():
                    return [4]


                def annotated() -> "list[Result]":
                    return []


                class Result:
                    pass


                def pytest_configure(config):
                    return _hooked(config)


                def _hooked(config):
                    return config


                def kept():  # prosys-lint: allow D13 a debugger session calls it
                    return _kept_helper()


                def _kept_helper():
                    return [5]


                LAUNCHER = "#!/usr/bin/env python\\nfrom app.core import launched\\nlaunched()\\n"
                print(LAUNCHER, getattr(object(), "loaded"), annotated())
                """,
            "src/app/registry.py": """\
                HANDLERS = []


                def register(function):
                    HANDLERS.append(function)
                    return function
                """,
        },
    )
    assert findings == []


# D13 follows names through fallback imports, re-exports, registering bases and star imports.
def test_d13_accepts_uses_that_the_syntax_hides(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/__init__.py": """\
                try:
                    from app.fast import native
                except ImportError:
                    native = None
                """,
            "src/app/fast.py": """\
                def native(text):
                    return [text]


                def parse_fast(text):
                    return text.split()
                """,
            "src/app/slow.py": """\
                def parse_slow(text):
                    return list(text)
                """,
            "src/app/commands.py": """\
                from typing import TypedDict, cast

                try:
                    from app.fast import parse_fast as parse
                except ImportError:
                    from app.slow import parse_slow as parse

                COMMANDS = {}


                def on(event):
                    return lambda priority: COMMANDS.setdefault(event, print)


                class Command:
                    def __init_subclass__(cls):
                        COMMANDS[cls.__name__] = cls


                class Build(Command):
                    pass


                class Row(TypedDict):
                    name: str


                @on("stop")(2)
                def stop(server):
                    return [server]


                print(parse("a b"), cast("list[Row]", []))
                """,
            "tools/names.py": """\
                def table():
                    return ["a"]
                """,
            "tools/show.py": """\
                from names import *

                print(table())
                """,
        },
    )
    assert findings == []


# D13 and D14 follow imports that rename a name on its way, and types quoted inside another type.
def test_a_name_stays_in_use_through_renamed_imports_and_quoted_types(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "app/filters.py": """\
                def upper(text):
                    return text.upper()


                FILTERS = {"upper": upper}
                """,
            "app/compat.py": """\
                from dataclasses import asdict as to_dict

                from app.filters import FILTERS as DEFAULT_FILTERS
                """,
            "app/records.py": """\
                from dataclasses import dataclass
                from typing import Optional


                @dataclass
                class Row:
                    name: str


                class Part:
                    pass


                class Other:
                    pass


                type Parts = "list[Part]"
                Others = Optional["list[Other]"]


                def count(parts: Parts, others: Others) -> int:
                    return len(parts) + len(others or [])
                """,
            "app/__main__.py": """\
                from app.compat import DEFAULT_FILTERS, to_dict
                from app.records import Row, count

                print(DEFAULT_FILTERS.copy(), to_dict(Row("a")), count([], None))
                """,
        },
    )
    assert findings == []


# D14 reports a field that production code only fills. An augmented assignment does not read it.
def test_d14_reports_fields_that_production_never_reads(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/run.py": """\
                from dataclasses import dataclass
                from typing import ClassVar


                @dataclass
                class Outcome:
                    limit: ClassVar[int] = 3
                    status: str
                    retries: int = 0
                    detail: str = ""
                    note: str = ""  # prosys-lint: allow D14 part of the identity of an outcome


                def execute(command):
                    outcome = Outcome("started", detail=command)
                    outcome.retries += 1
                    return outcome.status


                print(execute("ls"))
                """,
            "tests/test_run.py": """\
                from app.run import Outcome

                # An outcome starts without a retry.
                def test_retries():
                    assert Outcome("started").retries == 0
                """,
        },
    )
    assert findings == [
        ("src/app/run.py", "D14", 9, "Outcome.retries|read only by tests"),
        ("src/app/run.py", "D14", 10, "Outcome.detail|never read"),
    ]


# D14 accepts fields that a pattern or a name reads, and types that code reads as a whole.
def test_d14_accepts_fields_of_serialized_types(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/types.py": """\
                from dataclasses import dataclass

                from pydantic import BaseModel


                @dataclass
                class Token:
                    kind: str
                    text: str


                @dataclass
                class Setting:
                    level: int


                @dataclass
                class Part:
                    size: int


                @dataclass
                class Summary:
                    parts: "list[Part]"
                    total: int


                @dataclass
                class Header:
                    title: str


                class Page(BaseModel):
                    header: Header


                def summarize() -> Summary:
                    return Summary([], 0)
                """,
            "src/app/main.py": """\
                from dataclasses import asdict

                from app.types import Page, Setting, Token, summarize


                def show(token):
                    match token:
                        case Token("name", text=value):
                            return value
                    return getattr(token, "level")


                print(asdict(summarize()), show(Token("name", "x")), show(Setting(1)), Page)
                """,
        },
    )
    assert findings == []


# D14 follows an object to its serializer through functions, subclasses, constants and aliases.
def test_d14_accepts_fields_that_a_helper_serializes(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/files.py": """\
                import json
                from dataclasses import asdict as to_dict


                def write_json(path, value):
                    path.write_text(json.dumps(to_dict(value)))
                """,
            "src/app/types.py": """\
                from dataclasses import dataclass


                @dataclass
                class Part:
                    size: int


                Parts = list[Part]


                @dataclass
                class Event:
                    time: float
                    parts: Parts


                @dataclass
                class Click(Event):
                    button: int


                @dataclass
                class Limits:
                    depth: int


                DEFAULT = Limits(1)
                """,
            "src/app/main.py": """\
                from pathlib import Path

                from app.files import write_json
                from app.types import DEFAULT, Click

                write_json(Path("click.json"), Click(1.0, [], 2))
                write_json(Path("limits.json"), DEFAULT)
                """,
        },
    )
    assert findings == []


# D14 accepts a field that orders the objects, or that a format string or a variable names.
def test_d14_accepts_fields_that_are_read_without_an_attribute(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/tasks.py": """\
                import heapq
                from dataclasses import dataclass, field

                SIDES = ("width", "height")


                @dataclass(order=True)
                class Job:
                    priority: int
                    name: str = field(compare=False)


                @dataclass
                class Box:
                    width: int
                    height: int
                    label: str


                def show(box):
                    return "{box.label}".format(box=box), [getattr(box, side) for side in SIDES]


                print(heapq.heappop([Job(1, "a")]).name, show(Box(1, 2, "b")))
                """,
        },
    )
    assert findings == []


# D14 finds the reader of a type through a helper, an attribute, an encoder or a field name.
@pytest.mark.parametrize(
    ("records", "main"),
    [
        (
            "def read(names):\n    for name in names:\n        yield Row(name)",
            "from dataclasses import asdict\nfrom records import read\n"
            "print([asdict(row) for row in read(['a'])])",
        ),
        (
            "def read(names):\n    rows = []\n    rows.append(Row(names))\n    return rows",
            "from dataclasses import asdict\nfrom records import read\n"
            "print([asdict(row) for row in read(['a'])])",
        ),
        (
            "class Store:\n    def __init__(self) -> None:\n        self.rows: list[Row] = []",
            "from dataclasses import asdict\nfrom records import Store\n"
            "print([asdict(row) for row in Store().rows])",
        ),
        (
            "import json\nfrom dataclasses import asdict\n\n"
            "class Encoder(json.JSONEncoder):\n    def default(self, o):\n"
            "        return asdict(o)\n\n"
            "def write(value) -> str:\n    return json.dumps(value, cls=Encoder)",
            "from records import Row, write\nprint(write(Row('a')))",
        ),
        (
            "import json\n\ndef write(value) -> str:\n"
            "    return json.dumps(value, default=lambda item: item.__dict__)",
            "from records import Row, write\nprint(write(Row('a')))",
        ),
        (
            "def pick(item, name) -> object:\n    return getattr(item, name)",
            "from records import Row, pick\nprint(pick(Row('a'), 'label'))",
        ),
    ],
    ids=["generator", "list", "attribute", "encoder", "lambda", "named"],
)
def test_d14_accepts_fields_that_code_reads_through_a_helper(
    repository_tmp: Path, records: str, main: str
) -> None:
    row = "from dataclasses import dataclass\n\n@dataclass\nclass Row:\n    label: str\n\n"
    files = {"records.py": f"{row}{records}\n", "__main__.py": f"{main}\n"}
    findings = repository_findings(repository_tmp, files)
    assert [item for item in findings if item[1] == "D14"] == []


# D14 skips a dataclass with a decorator that can read its fields.
def test_d14_accepts_fields_of_a_registered_dataclass(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "app.py": """\
                from dataclasses import dataclass

                from dataclasses_json import dataclass_json


                @dataclass_json
                @dataclass
                class Row:
                    label: str


                print(Row("a").to_json())
                """,
        },
    )
    assert findings == []


# D15 reports an optional parameter that only tests pass and a default that no call needs.
def test_d15_reports_needless_parameters_and_defaults(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/store.py": """\
                class Store:
                    def load(
                        self,
                        key,
                        clock=None,
                        *,
                        strict=False,
                        limit=10,  # prosys-lint: allow D15 the protocol of the store fixes it
                    ):
                        return key, clock, strict, limit


                def read(store, key):
                    return store.load(key, strict=True), store.load("base", strict=False)


                print(read(Store(), "a"))
                """,
            "tests/test_store.py": """\
                from app.store import Store

                # A store takes the time from its clock.
                def test_clock():
                    assert Store().load("a", clock=1, strict=True)
                """,
        },
    )
    assert findings == [
        ("src/app/store.py", "D15", 5, "load|parameter never passed: clock"),
        ("src/app/store.py", "D15", 7, "load|default never used: strict"),
    ]


# D15 stays silent when the repository does not show every call with its arguments.
def test_d15_accepts_functions_with_unknown_calls(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/calls.py": """\
                import argparse
                from http.server import BaseHTTPRequestHandler


                def unpacked(first, second=1):
                    return first, second


                def passed_on(first, second=1):
                    return first, second


                def tested(first, second=1):
                    return first, second


                class Left:
                    def move(self, step=1):
                        return step

                    def turn(self, angle=1):
                        return angle


                class Right:
                    def move(self, step=1):
                        return -step


                class Handler(BaseHTTPRequestHandler):
                    def respond(self, status=200):
                        return status


                def main(arguments=None):
                    options = argparse.ArgumentParser().parse_args(arguments)
                    print(unpacked(*options.values), passed_on(1), map(passed_on, [1]), tested(1, 2))
                    print(Left().move(), Right().move(), Handler.respond, Left.turn(Left(), 2))


                if __name__ == "__main__":
                    main()
                """,
            "tests/test_calls.py": """\
                from app.calls import main, tested

                # The second value defaults to one.
                def test_default():
                    assert tested(1) == (1, 1)
                    main(["1"])
                """,
        },
    )
    assert findings == []


# D15 tells the calls of a function from calls of another package or a wrapped object.
def test_d15_leaves_out_calls_that_cannot_reach_the_function(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/cli.py": """\
                import argparse
                import sys


                def main(arguments=None):
                    print(argparse.ArgumentParser().parse_args(arguments))


                class Process:
                    if sys.platform != "win32":

                        def kill(self, force=False):
                            return self, force
                """,
            "src/app/__main__.py": """\
                import sys
                from importlib.util import find_spec

                from app.cli import Process, main


                class Finder:
                    def find_spec(self, name, path, target=None):
                        return find_spec("tools") if name == path else target


                class Echo:
                    def __init__(self, stream):
                        self.stream = stream

                    def readline(self, size=-1):
                        return self.stream.readline(size)


                class Cache:
                    def load(self, key, clock=None):
                        return key, clock


                class Memory(Cache):
                    pass


                class Tree:
                    @staticmethod
                    def paths(node, prefix=""):
                        return [Tree.paths(child, f"{prefix}.{child}") for child in node]


                sys.meta_path.insert(0, Finder())
                sys.stdin = Echo(sys.stdin)
                print(Process().kill(), Process().kill(True))
                print(Cache().load("a", 1), Memory.load(Memory(), "b"), Tree().paths([]))
                sys.exit(main())
                """,
        },
    )
    assert findings == []


# A method that calls its own name on another object may call itself, which D15 cannot rule out.
def test_d15_treats_calls_on_other_objects_as_possible_calls(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "tree.py": """\
                class Node:
                    def __init__(self, children):
                        self.children = children

                    def render(self, indent=0):
                        for child in self.children:
                            child.render(indent + 2)

                    def close(self, force=False):
                        for child in self.children:
                            child.close()

                    def stop(self, hard=False):
                        for child in self.children:
                            child.stop(hard=hard)

                    def show(self, wide=False):
                        for child in self.children:
                            child.show()


                root = Node([])
                root.render()
                root.close(force=True)
                root.show()
                """,
        },
    )
    assert findings == [("tree.py", "D15", 17, "show|parameter never passed: wide")]


# A name that an import outside the repository binds can also come from a fallback inside it.
def test_d15_counts_calls_through_a_fallback_import(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "app/parser.py": """\
                def parse(text, strict=False):
                    return text.split() if strict else [text]
                """,
            "app/__main__.py": """\
                try:
                    import fastparser as parser
                except ImportError:
                    from app import parser

                print(parser.parse("a"), parser.parse("b", strict=True))
                """,
        },
    )
    assert findings == []


# L13 reports a private member of another class, but no inherited, enclosing or documented one.
def test_l13_reports_private_access_from_outside(repository_tmp: Path) -> None:
    source = """\
        import os

        from app import cache


        class Base:
            def __init__(self):
                self._items = []


        class Queue(Base):
            def merge(self, other):
                self._size = len(other._items) + other._size
                return super()._items, type(self)._items

            def cursor(self):
                queue = self

                class Cursor:
                    def first(self):
                        return queue._items[0]

                return Cursor()


        class Client:
            def __init__(self, queue):
                self._queue = queue

            def drain(self):
                self._queue._items.clear()
                self._queue._items = []  # prosys-lint: allow L13 the queue has no reset
                return cache._entries


        print(Queue().merge(Queue()), Queue().cursor().first(), Client(Queue()).drain())
        os._exit(0)
        """
    findings = repository_findings(
        repository_tmp, {"src/app/queue.py": source, "tests/test_queue.py": source}
    )
    assert findings == [
        ("src/app/queue.py", "L13", 31, "Client.drain|private _items"),
        ("src/app/queue.py", "L13", 33, "Client.drain|private _entries"),
    ]


# L13 knows members from generic bases, `if` blocks, `__slots__` and `object.__setattr__`.
def test_l13_accepts_members_that_a_class_gets_indirectly(repository_tmp: Path) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/base.py": """\
                from typing import TYPE_CHECKING, Generic, TypeVar

                T = TypeVar("T")


                class Queue(Generic[T]):
                    if TYPE_CHECKING:

                        @property
                        def _size(self): ...

                    def __init__(self):
                        self._items = []

                    def __lt__(self, other):
                        return self is not other and other._size > 1
                """,
            "src/app/main.py": """\
                import app._native
                from app import base


                class Numbers(base.Queue[int]):
                    def merge(self, other):
                        return other._items


                class Token:
                    __slots__ = ("_kind",)

                    def __eq__(self, other):
                        return other._kind == "name"


                class Frozen:
                    def __init__(self):
                        object.__setattr__(self, "_hash", 1)

                    def same(self, other):
                        return other._hash == 1


                print(Numbers().merge(Numbers()), Token() == Token(), Frozen().same(Frozen()))
                print(app._native.load())
                """,
            "src/app/_native.py": """\
                def load():
                    return ["native"]
                """,
        },
    )
    assert findings == []


# D6 compares function bodies across modules and names the first one.
def test_d6_reports_a_body_that_another_module_has(repository_tmp: Path) -> None:
    body = """\
        def {name}(values):
            found = []
            for value in values:
                if value not in found:
                    found.append(value)
            return found


        print({name}([1]))
        """
    findings = repository_findings(
        repository_tmp,
        {
            "src/app/a.py": body.replace("{name}", "unique"),
            "src/app/b.py": body.replace("{name}", "distinct"),
            "tests/test_a.py": body.replace("{name}", "copy"),
        },
    )
    assert findings == [("src/app/b.py", "D6", 1, "distinct|duplicate body of unique")]


# Two functions with the same text differ if the names in them stand for other objects.
def test_d6_accepts_bodies_that_use_other_declarations(repository_tmp: Path) -> None:
    module = """\
        from pathlib import Path

        SOURCE = Path("{name}.txt")


        def load_{name}(limit):
            lines = SOURCE.read_text().splitlines()
            return [line.strip() for line in lines if line][:limit]


        print(load_{name}(3))
        """
    findings = repository_findings(
        repository_tmp,
        {f"src/app/{name}.py": module.replace("{name}", name) for name in ("users", "groups")},
    )
    assert findings == []


# Bodies with the same text differ if they read the module's own path or a relative import.
def test_d6_accepts_bodies_that_depend_on_their_module(repository_tmp: Path) -> None:
    rows = """\
        from pathlib import Path


        def rows():
            return (Path(__file__).parent / "rows.json").read_text().splitlines()


        def table():
            from .data import ROWS

            return [str(row).strip().upper() for row in ROWS if row]


        print(rows(), table())
        """
    data = "ROWS = [1, 2]\n"
    files = {f"{name}/{file}": "" for name in ("users", "groups") for file in ("__init__.py",)}
    files |= {"users/load.py": rows, "groups/load.py": rows}
    files |= {"users/data.py": data, "groups/data.py": data}
    assert repository_findings(repository_tmp, files) == []


# `api` accepts the name by which code imports a module, and covers what a star import offers.
@pytest.mark.parametrize("entry", ["app.public", "python.src.app.public", "app.public.load"])
def test_api_follows_star_imports_and_short_module_names(repository_tmp: Path, entry: str) -> None:
    findings = repository_findings(
        repository_tmp,
        {
            "python/src/app/public.py": "from app.core import *\n",
            "python/src/app/core.py": """\
                def load(path, force=False):
                    return open(path) if force else None


                load("a")
                """,
        },
        api=(entry,),
    )
    assert findings == []


# `api` keeps declarations with their fields and parameters, and an unknown entry is an error.
def test_api_names_what_other_repositories_use(
    repository_tmp: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    configuration = write_repository(
        repository_tmp,
        {
            "prosys-lint.toml": """\
                [python]
                tests = ["tests"]
                api = ["app.public", "app.records.Record", "app.records.save"]
                """,
            "src/app/public.py": """\
                from app.records import close, load


                def start():
                    return [1]
                """,
            "src/app/records.py": """\
                from dataclasses import dataclass


                @dataclass
                class Record:
                    name: str


                def save(record, path=None):
                    return record, path


                def load(path):
                    return save(Record(path), path)


                def drop(path):
                    return path


                def close(path, force=False):
                    return path, force


                close("a")
                """,
        },
    )
    assert main(["--config", str(configuration)]) == 1
    lines = capsys.readouterr().out.splitlines()
    assert [line.split("] ")[0] for line in lines[:-1]] == [
        "src/app/records.py:17: D13 [drop|unused"
    ]
    configuration.write_text(configuration.read_text().replace("records.save", "records.store"))
    assert main(["--config", str(configuration)]) == 2
    assert "`api` names what no production module declares: app.records.store" in (
        capsys.readouterr().err
    )
