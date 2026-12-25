import Proof.Grow

/-! Program files for the machine of *Growing a Machine*, and what it says when it stops. A file is the
letters `SVM`, the version 1, the length of the code and then the code, in words of four bytes with
the lowest first. -/

namespace Proof.Grow

/-- The longest code. -/
def maxCode : Int := 65536

/-- The word at `i`, as a number with a sign. -/
def word32 (b : ByteArray) (i : Nat) : Int :=
  let byte (k : Nat) := (b.get! (i + k)).toNat
  wrap ↑(byte 0 + 256 * byte 1 + 65536 * byte 2 + 16777216 * byte 3)

/-- The code in a file. What can be wrong is looked for in the order of the specification. -/
def load (b : ByteArray) : Except String (Array Int) := do
  if b.size < 8 then throw "too short to be a program"
  if b.extract 0 3 != "SVM".toUTF8 then throw "not a program (wrong magic number)"
  if b.get! 3 != 1 then throw "unknown format version"
  let n := word32 b 4
  if n < 1 ∨ n > maxCode then throw "bad code length"
  if b.size < 8 + 4 * n.toNat then throw "code ends early"
  if b.size > 8 + 4 * n.toNat then throw "extra bytes after the code"
  return Array.ofFn fun i : Fin n.toNat => word32 b (8 + 4 * i)

def Why.text : Why → String
  | .runOff    => "ran off the end of the program"
  | .unknown   => "unknown instruction"
  | .operand   => "missing operand"
  | .jump      => "jump out of program"
  | .overflow  => "stack overflow"
  | .underflow => "stack underflow"
  | .noLocal   => "no such local"
  | .args      => "not enough arguments"
  | .frames    => "too many nested calls"
  | .noCall    => "return without call"
  | .zero      => "division by zero"

end Proof.Grow
