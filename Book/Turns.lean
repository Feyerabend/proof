import Book.Closures
import Grow.Proof.Threads

/-!
# Taking turns

The code of chapter 13 of the book: coroutines and threads on the machine of
*Growing a Machine*, what one of them cannot do to another, and two threads
that lose what they have counted. The machine is in
`Grow/Proof/Threads.lean`, with the proofs about it.
-/

open Proof Proof.Grow

namespace Book.Turns
open Book.Traps Book.Trusts
open Book.Leaps (tell)

/-! ## Programs with names for the places -/

/-- The names of the instructions, in the order of their codes. -/
def names : List String :=
  (List.range 32).filterMap (fun (i : Nat) => (Grow.Op.ofCode i).map opName) ++
    ["CORO", "RESUME", "YIELD", "COSTATE", "SLICE", "TAS"]

/-- The numbers for a text. A name with a colon stands for the position of
what comes after it. -/
def asm (text : String) : Array Int := Id.run do
  let words := (text.split Char.isWhitespace).toStringList.filter (· ≠ "")
  let isPlace (w : String) := w.endsWith ":"
  let code := words.filter (!isPlace ·)
  let mut places : List (String × Nat) := []
  let mut n := 0
  for w in words do
    if isPlace w then places := ((w.dropEnd 1).toString, n) :: places
    else n := n + 1
  return code.toArray.map fun w =>
    match names.idxOf? w, places.lookup w with
    | some i, _ => i
    | _, some i => i
    | _, _ => w.toInt?.getD (-1)

/-- The machine with threads after at most 100000 steps. -/
def after (text : String) : Threads.State (asm text) hasRoom :=
  Threads.run 100000 (Threads.start (asm text) hasRoom)

/-- What a program prints, and how it ends within 100000 steps. -/
def go (text : String) : IO Unit := do
  let t := after text
  tell t.mem.out t.status

/-- The blocks on the heap when the program has ended. -/
def blocks (text : String) : IO Unit := do
  for (n, b) in (after text).mem.heap.toList do
    let show1 : Value → String
      | .num z => toString z
      | .ref r => s!"block {r}"
    IO.println s!"block {n}: {", ".intercalate (b.toList.map show1)}"

/-! ## One that waits -/

def counter := "
  main:  CORO count
         LOAD 0  PUSH 1  RESUME  PRINT
         LOAD 0  PUSH 1  RESUME  PRINT
         LOAD 0  PUSH 1  RESUME  PRINT
         HALT
  count: LOAD 0  YIELD  DROP
         LOAD 0  PUSH 1  ADD  STORE 0
         JMP count"

/--
info: 1
2
3
halted
-/
#guard_msgs in
#eval go counter

/--
info: block 1: 1, 24, block 4, 0, 1
block 2: 1
block 3: 2
block 4: 3
-/
#guard_msgs in
#eval blocks counter

/-! ## What it cannot do -/

def thief := "
  main:  PUSH 42
         CORO steal  PUSH 0  RESUME
         PRINT  PRINT  HALT
  steal: DROP  DROP  PUSH 7  YIELD"

/-- info: trap: stack underflow -/
#guard_msgs in
#eval go thief

/-! ## Changing the past -/

def forger := "
  main:  CORO body
         LOAD 0  PUSH 0  RESUME  DROP
         LOAD 0  PUSH 2  GETF
         PUSH 4  PUSH 3  SETF
         LOAD 0  PUSH 0  RESUME
         HALT
  body:  CALL f 1
  loop:  DROP  JMP loop
  f:     PUSH 8  PUSH 9  PUSH 7  YIELD  RET"

/-- info: trap: not a coroutine -/
#guard_msgs in
#eval go forger

/--
info: block 1: 1, 37, block 2, 0, 3
block 2: 0, 8, 9, 27, 3
-/
#guard_msgs in
#eval blocks forger

/-! ## One that is stopped -/

def clocks := "
  main:  PUSH 6  SLICE
         CORO tick  CORO tick
         LOAD 0  PUSH 1  RESUME  DROP
         LOAD 1  PUSH 2  RESUME  DROP
         LOAD 0  PUSH 1  RESUME  DROP
         HALT
  tick:  LOAD 0  PRINT  JMP tick"

/--
info: 1
1
2
2
1
1
halted
-/
#guard_msgs in
#eval go clocks

/-- The coroutine takes away the limit, and then never ends. -/
def greedy := "
  main:  PUSH 6  SLICE
         CORO keep  PUSH 0  RESUME
         HALT
  keep:  PUSH 0  SLICE
  loop:  JMP loop"

/-- info: still running -/
#guard_msgs in
#eval go greedy

/-! ## Two that count -/

/-- Lets two coroutines take turns of `n` instructions until both are
done, and prints what is in place 0 of the memory. -/
def share (n : Nat) (one two : String) : String := s!"
  main:  PUSH {n}  SLICE
         CORO {one}  CORO {two}
  loop:  LOAD 0  CALL turn 1  LOAD 1  CALL turn 1
         ADD  PUSH 6  EQ  JZ loop
         PUSH 0  LOADM  PRINT  HALT
  turn:  LOAD 0  COSTATE  PUSH 3  EQ  JZ on
         PUSH 3  RET
  on:    LOAD 0  PUSH 20  RESUME  DROP
         LOAD 0  COSTATE  RET"

/-- Adds 1 to place 0 as many times as it is told. -/
def adder (before behind : String) : String := s!"
  adder: LOAD 0  JZ done
         {before}
         PUSH 0  PUSH 0  LOADM  PUSH 1  ADD  STOREM
         {behind}
         LOAD 0  PUSH 1  SUB  STORE 0
         JMP adder
  done:  PUSH 0  RET"

def race (n : Nat) : String :=
  share n "adder" "adder" ++ adder "" ""

/--
info: 40
halted
-/
#guard_msgs in
#eval go (race 0)

/--
info: 28
halted
-/
#guard_msgs in
#eval go (race 5)

/-- The number that a program prints. -/
def total (text : String) : Nat :=
  match (after text).mem.out with
  | [.number z] => z.toNat
  | _ => 0

/-- info: [40, 20, 20, 20, 25, 28, 29, 32, 33, 33, 34, 34, 34, 40] -/
#guard_msgs in
#eval (List.range 14).map fun n => total (race n)

/-! ## A lock -/

def lock := "
  lock:  PUSH 1  TAS  JZ mine  JMP lock
  mine:"

def unlock := "PUSH 1  PUSH 0  STOREM"

def locked (n : Nat) : String :=
  share n "adder" "adder" ++ adder lock unlock

/--
info: 40
halted
-/
#guard_msgs in
#eval go (locked 5)

/-- info: true -/
#guard_msgs in
#eval (List.range 400).all fun n => total (locked n) = 40

/-! ## The verifier -/

/-- info: refused at 0: an unknown instruction -/
#guard_msgs in
#eval look (asm counter)

/-- A program that the verifier accepts is at the same place on the old
machine, after any number of steps. -/
theorem old_program (h : verify code = .ok table) (k : Nat) :
    (Threads.run k (Threads.start code room)).mem =
      (run k (start code (room []) true)).mem :=
  congrArg State.mem (Threads.verified_plain h k)

end Book.Turns
