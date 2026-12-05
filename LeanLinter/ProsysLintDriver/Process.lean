import Std.Sync.Mutex

/-!
Runs one check per module in parallel and prints one progress line per module.

Each module runs in its own process, so that process exit releases the imported environment. When
several of these processes write to one terminal, their lines interleave. The driver captures the
output of every process instead. It prints one progress line for each finished module, which a
terminal rewrites in place, and the captured output of a module only when its check fails. A failed
check fails the run after the other checks finish.
-/

namespace ProsysLintDriver

open System (FilePath)

/-- The outcome of one module check. -/
structure Check where
  /-- The checked module. -/
  module : String
  /-- The exit code of the process. -/
  exitCode : UInt32
  /-- The standard output, then the standard error, of the process. -/
  output : String
  /-- The run time in milliseconds. -/
  milliseconds : Nat

/-- Runs a process to completion and records its outcome for a module. -/
def runCheck (module : String) (spawn : IO.Process.SpawnArgs) : IO Check := do
  let start ← IO.monoMsNow
  let result ← IO.Process.output spawn
  let output := result.stdout ++ result.stderr
  return { module, exitCode := result.exitCode, output, milliseconds := (← IO.monoMsNow) - start }

/-- Formats milliseconds as seconds with one decimal. -/
def formatSeconds (milliseconds : Nat) : String :=
  s!"{milliseconds / 1000}.{milliseconds % 1000 / 100}s"

/-- The terminal sequence that returns to the start of the line and clears it. -/
def clearLine : String :=
  "\r\x1b[K"

/-- Where progress goes, and whether it is a terminal that rewrites one status line in place. -/
structure ProgressOutput where
  /-- The stream of the progress lines. -/
  stream : IO.FS.Stream
  /-- Whether the stream is a terminal. -/
  interactive : Bool

/-- Writes progress to standard output. -/
def standardProgress : IO ProgressOutput := do
  let stream ← IO.getStdout
  return { stream, interactive := ← stream.isTty }

/-- Writes one finished line, clearing the status line of a terminal first. -/
def ProgressOutput.writeLine (output : ProgressOutput) (line : String) : IO Unit := do
  output.stream.putStr ((if output.interactive then clearLine else "") ++ line ++ "\n")
  output.stream.flush

/-- Pads a number on the left to the width of the total. -/
def padNumber (number total : Nat) : String :=
  let text := toString number
  "".pushn ' ' ((toString total).length - text.length) ++ text

/-- Reports one finished check: a status line, or a failure line with the output of the check. -/
def ProgressOutput.report (output : ProgressOutput) (finished total : Nat) (check : Check)
    : IO Unit := do
  let status := if check.exitCode == 0 then "ok" else "FAILED"
  let line :=
    s!"[{padNumber finished total}/{total}] {status} {check.module} " ++
      s!"({formatSeconds check.milliseconds})"
  if check.exitCode != 0 then
    output.writeLine line
    unless check.output.isEmpty do
      output.stream.putStr (check.output.trimAsciiEnd.toString ++ "\n")
  else if output.interactive then
    output.stream.putStr (clearLine ++ line)
  else
    output.stream.putStr (line ++ "\n")
  output.stream.flush

/-- The progress of a parallel run: the finished checks and the failed modules. -/
structure RunState where
  /-- The number of finished checks. -/
  finished : Nat := 0
  /-- The modules whose check failed. -/
  failed : Array String := #[]

/-- Takes modules from the shared queue and checks them until the queue is empty. -/
def checkWorker (modules : Array String) (check : String → IO Check) (next : IO.Ref Nat)
    (state : Std.Mutex RunState) (output : ProgressOutput) : IO Unit := do
  repeat
    let index ← next.modifyGet fun index => (index, index + 1)
    let some module := modules[index]? | break
    let result ← check module
    state.atomically do
      let current ← get
      let finished := current.finished + 1
      let failed := if result.exitCode == 0 then current.failed else current.failed.push module
      set { finished, failed : RunState }
      output.report finished modules.size result

/-- Checks the modules with `jobs` workers and returns the failed modules in their given order. -/
def runChecks (modules : Array String) (check : String → IO Check) (jobs : Nat)
    (output : ProgressOutput) : IO (Array String) := do
  let next ← IO.mkRef 0
  let state ← Std.Mutex.new ({} : RunState)
  let workers ←
    (Array.range (min jobs modules.size)).mapM fun _ =>
      IO.asTask (checkWorker modules check next state output) .dedicated
  for worker in workers do
    IO.ofExcept (← IO.wait worker)
  let failed := (← state.atomically get).failed
  return modules.filter failed.contains

end ProsysLintDriver
