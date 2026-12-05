import Lean.Data.Json

/-! Rule findings and the completion record that the lint plugin writes for the `prosys-lint` driver. -/

namespace ProsysLint

open Lean

/-- One violation of a rule from the lint catalog. -/
structure Finding where
  /-- The catalog rule identifier, such as `L4`. -/
  rule : String
  /-- The one-based source line of the violation. -/
  line : Nat
  /-- The containing declaration or command, then `|`, then the violating detail. -/
  subject : String
  /-- The explanation that the lint report shows. -/
  message : String
deriving ToJson, FromJson, Inhabited, BEq, Repr

/-- The completion record that the plugin writes at the end of the input of a module. -/
structure Completion where
  /-- The directory name of the command files of this build. -/
  build : String
  /-- The FNV-1a hash of the compiled source. -/
  source : String
  /-- The findings of the module header and the test cases without an intent comment. -/
  findings : Array Finding
deriving ToJson, FromJson

/-- Combines one byte into a 64-bit FNV-1a hash state. -/
private def fnvStep (hash : UInt64) (byte : UInt8) : UInt64 :=
  (hash ^^^ byte.toUInt64) * 0x100000001b3

/-- Hashes bytes with 64-bit FNV-1a, so that the driver recognizes the source that the plugin read. -/
def fnv1a (bytes : ByteArray) : UInt64 :=
  bytes.foldl fnvStep 0xcbf29ce484222325

/-- Formats a hash as sixteen lowercase hexadecimal digits. -/
def hexDigits (value : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 value.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

end ProsysLint
