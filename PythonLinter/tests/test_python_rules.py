"""The Python rules, their test directories, their exclusions and their allow comments."""

from __future__ import annotations

import subprocess
from pathlib import Path, PurePosixPath

from support import python_rule_findings

from prosys_lint.config import PythonCode
from prosys_lint.python_rules import python_files


# The Python rules report the test and exception slop that the cleanup removed.
def test_python_rules_report_cleanup_patterns(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "tests/test_fixture.py",
        """\
        import tempfile

        import pytest


        def test_rejects_empty_request(tmp_path):
            with pytest.raises(ValueError):
                int("")


        # Reject an empty request with its message.
        def test_rejects_empty_request_with_message():
            with pytest.raises(ValueError, match="invalid literal"):
                int("")


        # Load a cache file and ignore every failure.
        def test_cache():
            directory = tempfile.mkdtemp()
            try:
                open(directory + "/cache").read()
            except Exception:
                pass
        """,
    )
    assert findings == [
        ("E2", 22, "test_cache|except Exception"),
        ("L5", 6, "test_rejects_empty_request|tmp_path"),
        ("L5", 19, "test_cache|tempfile"),
        ("L6", 7, "test_rejects_empty_request|pytest.raises"),
        ("L7", 6, "test_rejects_empty_request|missing intent comment"),
    ]


# Only the configured test directories follow the test rules; every file follows E2.
def test_test_rules_apply_below_the_configured_directories(repository_tmp: Path) -> None:
    source = """\
        def test_parses_port(tmp_path):
            try:
                return int("80")
            except Exception:
                return 0
        """
    nested = python_rule_findings(
        repository_tmp, "Tests/Python/test_port.py", source, ("Tests/Python",)
    )
    outside = python_rule_findings(
        repository_tmp, "src/app/test_port.py", source, ("Tests/Python",)
    )
    assert nested == [
        ("E2", 4, "test_parses_port|except Exception"),
        ("L5", 1, "test_parses_port|tmp_path"),
        ("L7", 1, "test_parses_port|missing intent comment"),
    ]
    assert outside == [("E2", 4, "test_parses_port|except Exception")]


# The Python test rules also see `tempfile` and `pytest.raises` under other import names.
def test_python_rules_follow_import_aliases(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "tests/test_fixture.py",
        """\
        import tempfile as scratch

        from pytest import raises


        # Reject a cache path that is not a number.
        def test_rejects_cache_path():
            directory = scratch.mkdtemp()
            with raises(ValueError):
                int(directory)
        """,
    )
    assert findings == [
        ("L5", 8, "test_rejects_cache_path|tempfile"),
        ("L6", 9, "test_rejects_cache_path|pytest.raises"),
    ]


# An allow comment with a reason exempts one line, and one without a reason does not.
def test_python_allow_comment_requires_reason(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "src/app/adapter.py",
        """\
        def load(path):
            try:
                return open(path).read()
            except Exception:  # prosys-lint: allow E2 the model runtime raises undocumented errors
                return None


        def save(path, text):
            try:
                open(path, "w").write(text)
            except Exception:  # prosys-lint: allow E2
                return None
        """,
    )
    assert findings == [("E2", 11, "save|except Exception")]


# Python L7 reports on the decorator line, ignores noqa comments, and L5/L6/E2 catch tightened cases.
def test_python_tightened_rules_and_decorator_allow(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "tests/test_tightened.py",
        """\
        import builtins
        import tempfile
        import pytest


        @pytest.mark.parametrize("x", [1])  # prosys-lint: allow L7 table test
        def test_allowed_on_decorator(x):
            assert x == 1


        # noqa: D103
        @pytest.mark.parametrize("x", [1])
        def test_noqa_is_not_intent(x):
            with pytest.raises(ValueError, match=""):
                int("")
            tempfile.mkdtemp(dir=None)
            try:
                int("1")
            except builtins.Exception:
                pass
        """,
    )
    assert findings == [
        ("E2", 19, "test_noqa_is_not_intent|except Exception"),
        ("L5", 16, "test_noqa_is_not_intent|tempfile"),
        ("L6", 14, "test_noqa_is_not_intent|pytest.raises"),
        ("L7", 12, "test_noqa_is_not_intent|missing intent comment"),
    ]


# Line separators that `ast` does not count, such as U+2028 in a string, shift no later line.
def test_python_rules_count_lines_like_ast(repository_tmp: Path) -> None:
    findings = python_rule_findings(
        repository_tmp,
        "tests/test_separators.py",
        """\
        TEXT = "a\vb\fc\x1cd\x1de\x1ef\x85g\u2028h\u2029i"


        # The separators above leave this comment on the line just above the test.
        def test_text():
            assert TEXT


        def test_without_comment():
            try:
                pass
            except Exception:  # prosys-lint: allow E2 the allow lookup also reads the right line
                pass
        """,
    )
    assert findings == [("L7", 9, "test_without_comment|missing intent comment")]


# The rules see untracked files that Git does not ignore, and skip the excluded patterns.
def test_python_files_follow_git_and_exclusions(repository_tmp: Path) -> None:
    subprocess.run(["git", "init", "-q"], cwd=repository_tmp, check=True)
    for relative in [
        "src/app/main.py",
        "tests/test_main.py",
        "tests/data/generated/task.py",
        "build/output.py",
    ]:
        path = repository_tmp / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("")
    (repository_tmp / ".gitignore").write_text("build/\n")
    code = PythonCode((PurePosixPath("tests"),), ("tests/data/*",))
    assert python_files(repository_tmp, code) == [
        PurePosixPath("src/app/main.py"),
        PurePosixPath("tests/test_main.py"),
    ]
