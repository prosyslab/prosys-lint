import Lean.Data.Json

/-!
Stand-ins for `lean` and Batteries' `runLinter`, which the test executable runs as child processes
of the driver, so that tests can observe what the driver starts without compiling real modules.
-/

namespace ProsysLintTests

open Lean
open System (FilePath)

/-- Imitates `lean <source> --setup <setup>` in the package directory.

It appends the module, scope and plugins of the setup to `calls`, writes the completion record of
the module, and then fails for a module that the file `fail` lists. -/
def fakeLean (arguments : List String) : IO UInt32 := do
  let [_, "--setup", setupPath] := arguments | return 90
  let setup ← IO.ofExcept (Json.parse (← IO.FS.readFile setupPath))
  let name ← IO.ofExcept (setup.getObjValAs? String "name")
  let plugins ← IO.ofExcept (setup.getObjVal? "plugins")
  let some scope ← IO.getEnv "PROSYS_LINT_SCOPE" | return 91
  let some output ← IO.getEnv "PROSYS_LINT_OUTPUT" | return 92
  let calls ← IO.FS.Handle.mk "calls" .append
  calls.putStrLn (Json.arr #[toJson name, toJson scope, plugins]).compress
  -- Lean reaches the end of the input after an error, so the plugin still completes.
  let directory := (output : FilePath) / name
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "done.json") "{}"
  if ← ("fail" : FilePath).pathExists then
    if ((← IO.FS.readFile "fail").splitOn "\n").contains name then
      IO.println s!"error: {name} failed to elaborate"
      return 1
  return 0

/-- Counts the module checks that have started. -/
def startedChecks (directory : FilePath) : IO Nat := do
  return (← directory.readDir).filter (·.fileName.startsWith "started-") |>.size

/-- Imitates `runLinter --no-build <module>`.

It waits until `PROSYS_LINT_TEST_COUNT` checks have started, so that a sequential run times out, and
fails for the module that `PROSYS_LINT_TEST_FAILURE` names. -/
def fakeRunLinter (arguments : List String) : IO UInt32 := do
  let ["--no-build", module] := arguments | return 90
  let some directory ← IO.getEnv "PROSYS_LINT_TEST_DIR" | return 91
  let count := ((← IO.getEnv "PROSYS_LINT_TEST_COUNT").bind String.toNat?).getD 0
  IO.FS.writeFile ((directory : FilePath) / s!"started-{module}") ""
  let deadline := (← IO.monoMsNow) + 20000
  while (← startedChecks directory) < count do
    if (← IO.monoMsNow) > deadline then
      return 92
    IO.sleep 20
  IO.println s!"Running linter on specified modules: [{module}]"
  if (← IO.getEnv "PROSYS_LINT_TEST_FAILURE") == some module then
    IO.println s!"-- Found 1 error in {module}:"
    return 7
  IO.println s!"-- Linting passed for {module}."
  return 0

end ProsysLintTests
