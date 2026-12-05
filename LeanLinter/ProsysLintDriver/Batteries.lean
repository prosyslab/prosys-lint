import ProsysLintDriver.Process

/-!
Runs Batteries' `runLinter` once per module of the default targets, each in its own process, so that
process exit releases the imported environment.
-/

namespace ProsysLintDriver

open Lean
open System (FilePath)

/-- The process that checks one module: `runLinter --no-build <module>`. -/
def batteriesCheck (runLinter : IO.Process.SpawnArgs) (package : FilePath) (module : String)
    : IO.Process.SpawnArgs :=
  { runLinter with args := runLinter.args ++ #["--no-build", module], cwd := package }

/-- Checks each module with Batteries' linters and returns the modules that fail. -/
def runBatteries (runLinter : IO.Process.SpawnArgs) (package : FilePath) (modules : Array Name)
    (jobs : Nat) (progress : ProgressOutput) : IO (Array String) := do
  let start ← IO.monoMsNow
  let names := modules.map (·.toString)
  let failed ←
    runChecks names (fun module => runCheck module (batteriesCheck runLinter package module)) jobs
      progress
  let seconds := formatSeconds ((← IO.monoMsNow) - start)
  if failed.isEmpty then
    progress.writeLine s!"batteries: {names.size} modules of {package} passed in {seconds}"
  else
    progress.writeLine <|
      s!"batteries: {failed.size} of {names.size} modules of {package} failed in {seconds}: " ++
        ", ".intercalate failed.toList
  return failed

end ProsysLintDriver
