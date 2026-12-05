"""Fixtures that the tests share."""

from __future__ import annotations

import tempfile
from collections.abc import Iterator
from pathlib import Path

import pytest
from support import ROOT


@pytest.fixture
def repository_tmp(request: pytest.FixtureRequest) -> Iterator[Path]:
    """Yields a new directory below the repository `tmp/` directory and removes it afterwards."""
    temporary_root = ROOT / "tmp"
    temporary_root.mkdir(exist_ok=True)
    # A parametrized test name may contain `/`, which would name a subdirectory.
    prefix = request.node.name.replace("/", "_") + "-"
    with tempfile.TemporaryDirectory(prefix=prefix, dir=temporary_root) as temporary:
        yield Path(temporary)
