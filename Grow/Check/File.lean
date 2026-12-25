import Std.Data.HashSet
import Grow.Proof.Machine

/-! Program files for the machine of *Growing a Machine*, what it says when it stops, and
how large its heap is. A file is the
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

/-- The number as four bytes, with the lowest first. -/
def bytes32 (n : Int) : List UInt8 :=
  let n := (n % 2 ^ 32).toNat
  [0, 8, 16, 24].map fun k => .ofNat (n >>> k)

/-- The file for some code. -/
def vmFile (code : Array Int) : ByteArray :=
  ⟨("SVM".toUTF8.data.push 1) ++ (((code.size : Int) :: code.toList).flatMap bytes32).toArray⟩

/-- Prints as the machine does. -/
def Out.write (out : IO.FS.Stream) : Out → IO Unit
  | .number n => out.putStrLn (toString n)
  | .byte b => out.write ⟨#[b]⟩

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
  | .notNumber    => "not a number"
  | .notReference => "not a reference"
  | .noAddress    => "no such memory address"
  | .notCharacter => "not a character"
  | .badSize      => "bad size"
  | .noRoom       => "out of memory"
  | .bounds       => "index out of bounds"
  | .notCoroutine => "not a coroutine"
  | .notReady     => "coroutine cannot be resumed"
  | .nested       => "too many nested coroutines"
  | .noCoroutine  => "yield outside a coroutine"
  | .badSlice     => "not a time slice"

/-- The heap has this many places. A block takes two more than it has fields. -/
def heapSize : Nat := 65536

/-- How many places the blocks take that can be reached from `todo`, apart from those in `seen`. -/
partial def places (heap : Std.TreeMap Nat (Array Value)) (seen : Std.HashSet Nat) (sum : Nat) :
    List Value → Nat
  | [] => sum
  | .num _ :: todo => places heap seen sum todo
  | .ref r :: todo =>
    if seen.contains r then places heap seen sum todo
    else
      let b := heap.getD r #[]
      places heap (seen.insert r) (sum + b.size + 2) (b.foldl (fun todo v => v :: todo) todo)

/-- There is room for a block of `n` fields if it fits together with the blocks that can be reached
from the stack, from memory and from `more`. This is the rule of the machine in C with the collector
that copies. -/
def hasRoom (more : List Nat) (m : Mem) (n : Nat) : Bool :=
  n + 2 ≤ heapSize &&
    places m.heap {} 0 (m.memory.foldl (fun todo _ v => v :: todo) (more.map .ref ++ m.stack)) + n + 2 ≤ heapSize

end Proof.Grow
