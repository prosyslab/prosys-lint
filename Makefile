UV ?= uv
LAKE ?= lake

.PHONY: build test lint check

build:
	cd LeanLinter && $(LAKE) build

# The Lean tests, then the Python tests.
test: build
	cd LeanLinter && $(LAKE) test
	cd PythonLinter && $(UV) run --locked pytest

# prosys-lint must pass its own rules, which prosys-lint.toml configures: the Lean linter, ruff, then
# the Python linter.
lint: build
	cd LeanLinter && $(LAKE) lint
	cd PythonLinter && $(UV) run --locked ruff check .
	cd PythonLinter && $(UV) run --locked ruff format --check .
	cd PythonLinter && $(UV) run --locked prosys-lint --config ../prosys-lint.toml

check: test lint
