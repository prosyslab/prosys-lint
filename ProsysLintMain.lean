import ProsysLintDriver.Cli

/-! The `prosys-lint` executable, which `lake lint` runs as the lint driver of a package. -/

/-- Runs the Lean linter and reports configuration and build errors with exit code 2. -/
def main (arguments : List String) : IO UInt32 := do
  try -- prosys-lint: allow E2 the command line turns every error into a report and exit code 2
    ProsysLintDriver.runDriver arguments
  catch error =>
    IO.eprintln s!"prosys-lint: {error}"
    return 2
