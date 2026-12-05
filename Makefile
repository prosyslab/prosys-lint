UV ?= uv
LAKE ?= lake

.PHONY: build test lint check

build:
	$(LAKE) build

# The Lean tests, then the Python tests.
test: build
	$(LAKE) test
	$(UV) run --locked pytest

# prosys-lint must pass its own rules: the Lean linter, ruff, then the Python linter.
lint: build
	$(LAKE) lint
	$(UV) run --locked ruff check .
	$(UV) run --locked ruff format --check .
	$(UV) run --locked prosys-lint

check: test lint
