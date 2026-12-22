"""Checks the Python files of a repository against the Python rules of prosys-lint.

The `[python]` table of `prosys-lint.toml` names the test directories, the excluded files and the
ignored rules. A finding is an exception when its reported line carries
`# prosys-lint: allow <ID> <reason>`. `lake lint` checks the Lean rules of the same catalog.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from prosys_lint.config import CONFIGURATION_FILE, load_configuration
from prosys_lint.findings import LintError
from prosys_lint.python_rules import python_files, python_findings


def main(arguments: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="prosys-lint", description=__doc__.splitlines()[0])
    parser.add_argument("--config", type=Path, default=Path(CONFIGURATION_FILE))
    options = parser.parse_args(arguments)
    try:
        configuration = load_configuration(options.config)
        paths = python_files(configuration.root, configuration.code.exclude)
        findings = python_findings(configuration.root, configuration.code, paths)
    except LintError as error:
        print(f"prosys-lint: {error}", file=sys.stderr)
        return 2
    kept = sorted(
        (finding for finding in findings if finding.rule not in configuration.ignore),
        key=lambda finding: (finding.path, finding.line, finding.rule),
    )
    for finding in kept:
        print(finding.format())
    if kept:
        print(f"{len(kept)} findings. Fix them or write an allow comment with a reason.")
        return 1
    print(f"prosys-lint: {len(paths)} Python files, no findings.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
