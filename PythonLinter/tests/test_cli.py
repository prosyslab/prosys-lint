"""The command line on a repository whose `prosys-lint.toml` configures Python and Lean code."""

from __future__ import annotations

import subprocess
from pathlib import Path
from textwrap import dedent

import pytest

from prosys_lint.cli import main
from prosys_lint.config import load_configuration
from prosys_lint.findings import LintError

CONFIGURATION = """\
    [python]
    tests = ["tests"]
    ignore = ["L6"]

    [[lean]]
    root = "lean"
    production = ["App"]
    """
TEST_FILE = """\
    import pytest


    def test_rejects_empty_port():
        with pytest.raises(ValueError):
            int("")
    """
ADAPTER = """\
    def load(path):
        try:
            return open(path).read()
        except Exception:
            return None


    print(load("port"))
    """


def write_repository(root: Path, files: dict[str, str]) -> Path:
    """Writes a Git repository with the files and returns its configuration file."""
    for relative, text in files.items():
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(dedent(text))
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    return root / "prosys-lint.toml"


# The Python linter checks the Python files of a repository that also configures Lean packages,
# skips the rules that `[python]` ignores, and passes once the findings carry allow comments or fixes.
def test_cli_checks_the_python_files_of_a_mixed_repository(
    repository_tmp: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    configuration = write_repository(
        repository_tmp,
        {
            "prosys-lint.toml": CONFIGURATION,
            "tests/test_port.py": TEST_FILE,
            "src/app/adapter.py": ADAPTER,
        },
    )
    assert main(["--config", str(configuration)]) == 1
    lines = capsys.readouterr().out.splitlines()
    assert [line.split(" [")[0] for line in lines[:-1]] == [
        "src/app/adapter.py:4: E2",
        "tests/test_port.py:4: L7",
    ]
    write_repository(
        repository_tmp,
        {
            "tests/test_port.py": TEST_FILE.replace(
                "    def test_", "    # Reject a port that is not a number.\n    def test_"
            ),
            "src/app/adapter.py": ADAPTER.replace(
                "except Exception:",
                "except Exception:  # prosys-lint: allow E2 plugins raise undocumented errors",
            ),
        },
    )
    assert main(["--config", str(configuration)]) == 0
    assert capsys.readouterr().out.splitlines() == ["prosys-lint: 2 Python files, no findings."]


# A misspelled `[python]` key or an ignored Lean rule fails, instead of silently checking less.
@pytest.mark.parametrize(
    ("table", "message"),
    [
        ('test = ["tests"]', r"\[python\] has unknown keys: test"),
        ('tests = ["tests"]\nignore = ["D4"]', "does not report: D4"),
    ],
)
def test_configuration_rejects_what_the_python_linter_cannot_check(
    repository_tmp: Path, table: str, message: str
) -> None:
    configuration = repository_tmp / "prosys-lint.toml"
    configuration.write_text(f"[python]\n{table}\n")
    with pytest.raises(LintError, match=message):
        load_configuration(configuration)
