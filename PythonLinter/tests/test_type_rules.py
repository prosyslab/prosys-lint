"""Tests for the rule against data types that repeat other data types (D12)."""

from __future__ import annotations

from pathlib import Path

import pytest
from support import multi_file_findings
from test_cli import write_repository

from prosys_lint.cli import main

RECORDS = """\
    from dataclasses import dataclass
    from typing import ClassVar


    class StrictModel:
        model_config: ClassVar[dict[str, str]] = {"extra": "forbid"}


    class Finding(StrictModel):
        claim: str
        passages: list[str]
        explanation: str


    class Provider(StrictModel):
        model: str


    def total(findings: list[Finding]) -> int:
        return len(findings)
    """


# D12 reports a type that extends one in use, copies its fields or shares five fields with another.
def test_d12_reports_types_that_repeat_other_types(repository_tmp: Path) -> None:
    findings = multi_file_findings(
        repository_tmp,
        {
            "src/app/records.py": RECORDS,
            "src/app/report.py": """\
                from dataclasses import dataclass

                from app.records import Finding, StrictModel


                class Alarm(Finding):
                    line: int


                class Issue(StrictModel):
                    claim: str
                    passages: tuple[str, ...]
                    explanation: str


                @dataclass
                class Run:
                    name: str
                    model: str
                    effort: str
                    ran_on: str
                    tokens: int
                    cost: float


                @dataclass
                class Execution:
                    model: str
                    effort: str
                    ran_on: str
                    tokens: int
                    cost: float
                    batch: str
                """,
        },
    )
    assert findings == [
        ("src/app/report.py", "D12", 6, "Alarm|extends Finding"),
        ("src/app/report.py", "D12", 10, "Issue|repeats the fields of Finding"),
        ("src/app/report.py", "D12", 27, "Execution|shares 5 fields with Run"),
    ]


# D12 keeps a base that only its subclasses use, siblings of one base, narrowed fields, small types,
# interfaces, service classes, test types and types with an allow comment.
def test_d12_ignores_types_that_do_not_repeat_a_data_type(repository_tmp: Path) -> None:
    findings = multi_file_findings(
        repository_tmp,
        {
            "src/app/records.py": RECORDS,
            "src/app/requests.py": """\
                from typing import Literal, Protocol

                from app.records import Finding, Provider, StrictModel


                class Inspection(Provider):
                    text: str
                    lines: int


                class Translation(Provider):
                    text: str
                    lines: int


                class ErrataFinding(Finding):
                    claim: Literal["errata"]


                class Excerpt(StrictModel):
                    claim: str
                    passages: list[str]


                class Reported(Protocol):
                    claim: str
                    passages: list[str]
                    explanation: str


                class FindingStore:
                    claim: str
                    passages: list[str]
                    explanation: str

                    def __init__(self, path: str) -> None:
                        self.claim, self.passages, self.explanation = path, [], ""


                class Upload(Finding):  # prosys-lint: allow D12 the server adds the identifier
                    identifier: int
                """,
            "tests/fakes.py": """\
                from app.records import Finding


                class FakeFinding(Finding):
                    seed: int
                """,
        },
    )
    assert findings == []


# D12 follows an import of a neighbouring script, which Python resolves by the file name alone.
def test_d12_follows_imports_between_scripts_of_one_directory(repository_tmp: Path) -> None:
    findings = multi_file_findings(
        repository_tmp,
        {
            "scripts/model_runs.py": """\
                class Reply:
                    text: str


                def read(path: str) -> Reply:
                    return Reply(open(path).read())
                """,
            "scripts/baseline.py": """\
                from model_runs import Reply


                class InspectionReply(Reply):
                    commands: int
                """,
        },
    )
    assert findings == [("scripts/baseline.py", "D12", 4, "InspectionReply|extends Reply")]


CONFIGURATION = """\
    [python]
    tests = ["tests"]
    dependencies = ["benchmark/src"]
    """


# With `dependencies`, D12 compares with the types of an imported package but reports only the types
# of the repository, and a dependency that is not checked out fails instead of checking less.
def test_d12_compares_with_the_types_of_a_dependency(
    repository_tmp: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    configuration = write_repository(
        repository_tmp,
        {
            "prosys-lint.toml": CONFIGURATION,
            "scripts/store.py": """\
                from bench.types import Case, Finding


                class Target(Case):
                    alarms: int


                class StoredFinding:
                    run: str
                    claim: str
                    passages: list[str]
                    explanation: str


                print(Target, StoredFinding)
                """,
        },
    )
    (repository_tmp / "benchmark").mkdir()
    (repository_tmp / "benchmark/src").mkdir()
    assert main(["--config", str(configuration)]) == 2
    assert "dependency directory benchmark/src contains no Python file" in capsys.readouterr().err
    write_repository(
        repository_tmp / "benchmark",
        {
            "src/bench/__init__.py": "",
            "src/bench/types.py": """\
                class Finding:
                    claim: str
                    passages: list[str]
                    explanation: str


                class Case:
                    identifier: str


                class HardCase(Case):
                    reason: str


                def grade(case: Case) -> bool:
                    return bool(case.identifier)
                """,
        },
    )
    assert main(["--config", str(configuration)]) == 1
    lines = capsys.readouterr().out.splitlines()
    assert [line.split("] ")[0] for line in lines[:-1]] == [
        "scripts/store.py:4: D12 [Target|extends Case",
        "scripts/store.py:8: D12 [StoredFinding|repeats the fields of Finding",
    ]
