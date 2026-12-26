import Book.Leaps
import Lambda.Check.Reader
import Lambda.Proof.Verifier

/-!
# Refused, and right anyway

The code of chapter 12 of the book: programs where functions are values, the
functions of a program beside the blocks of the machine, and code that the
verifier refuses although it is right. The language is in
`Lambda/Proof/Language.lean`, and the proofs about its compiler in
`Lambda/Proof/Compile.lean` and `Lambda/Proof/Verifier.lean`.
-/

open Proof Proof.Grow
open Proof.Lambda (Exp Val)
open Proof.Enkel (Full)

namespace Book.Closures
open Book.Traps Book.Trusts
open Book.Calls (columns)
open Book.Leaps (tell)

variable {p : Exp} {room : Mem → Nat → Bool}

/-! ## Functions as values -/

def add5 := "
  let add x y = x + y in
  let add5 = add 5 in
  print (add5 10)"

def twice := "
  let twice f x = f (f x) in
  let rec fact n =
    if n < 2 then 1 else n * fact (n - 1) in
  print (twice fact 3)"

def kept := "
  let n = 1 in
  let f x = x + n in
  let n = 9 in
  print (f n)"

/-- The program in a text. -/
def read (text : String) : Exp :=
  match Lambda.Read.program text with
  | .ok p => p
  | .error _ => .num 0

/-- At most `k` steps by the rules of the language. -/
def steps : Nat → Lambda.State p → Lambda.State p
  | 0, s => s
  | k + 1, s => match Lambda.next s with
    | none => s
    | some s' => steps k s'

/-- By the rules of the language. -/
def rules (text : String) : IO Unit := do
  let s := steps 100000 (Lambda.start (read text))
  tell s.conf.out s.status

/-- As code on the machine with checks. -/
def machine (text : String) : IO Unit := do
  let m := run 100000 (start (read text).compile (hasRoom []) true)
  tell m.mem.out m.status

/--
info: 15
halted
-/
#guard_msgs in
#eval rules add5

/--
info: 720
halted
-/
#guard_msgs in
#eval rules twice

/--
info: 720
halted
-/
#guard_msgs in
#eval machine twice

/--
info: 10
halted
-/
#guard_msgs in
#eval rules kept

/-! ## Functions and blocks -/

/-- The value of a name, as text. -/
def shown : Val → String
  | .num n => toString n
  | .fn r => s!"function {r}"

/-- The functions that the program has made when it is done, with the names
that each of them uses from outside. -/
def functions (text : String) : IO Unit := do
  let s := steps 100000 (Lambda.start (read text))
  let mut r := 0
  for c in s.conf.funs do
    let names := Lambda.Fn.names ⟨c.param, c.body⟩
    let kept := names.map fun y => s!"{y} = {shown (Lambda.look c.env y)}"
    IO.println (", ".intercalate (s!"function {r}: fun {c.param}" :: kept))
    r := r + 1

/-- The blocks that the machine has made when it is done. -/
def blocks (text : String) : IO Unit := do
  let m := run 100000 (start (read text).compile (hasRoom []) true)
  for (r, b) in m.mem.heap.toList do
    let fields := b.toList.map fun
      | .num n => toString n
      | .ref r => s!"block {r}"
    IO.println s!"block {r}: {", ".intercalate fields}"

/--
info: function 0: fun x
function 1: fun y, x = 5
-/
#guard_msgs in
#eval functions add5

/--
info: block 1: 37
block 2: 53, 5
-/
#guard_msgs in
#eval blocks add5

/--
info: function 0: fun f
function 1: fun n, fact = function 1
function 2: fun x, f = function 1
-/
#guard_msgs in
#eval functions twice

/--
info: block 1: 49
block 2: 65, block 2
block 3: 96, block 2
-/
#guard_msgs in
#eval blocks twice

/--
info: 0    PUSH 1             33   SWAP
2    NEW                34   DROP
3    DUP                35   DROP
4    PUSH 0             36   HALT
6    PUSH 37            37   PUSH 2
8    SETF               39   NEW
9    LOAD 0             40   DUP
11   PUSH 5             41   PUSH 0
13   OVER               43   PUSH 53
14   PUSH 0             45   SETF
16   GETF               46   DUP
17   CALLI 2            47   PUSH 1
19   LOAD 1             49   LOAD 1
21   PUSH 10            51   SETF
23   OVER               52   RET
24   PUSH 0             53   LOAD 0
26   GETF               55   PUSH 1
27   CALLI 2            57   GETF
29   DUP                58   LOAD 1
30   PRINT              60   ADD
31   SWAP               61   RET
32   DROP
-/
#guard_msgs in
#eval columns (read add5).compile

/-! ## What the verifier says -/

/-- info: refused at 17: CALLI, whose target is not known before running -/
#guard_msgs in
#eval look (read add5).compile

/--
info: 15
halted
-/
#guard_msgs in
#eval bare (read add5).compile

/-- As `thief`, but the address of the function is in a block. -/
def hidden : Array Int :=
  #[1, 5, 1, 1, 27, 8, 1, 0, 1, 22, 29, 1, 7,
    11, 1, 0, 28, 31, 2, 5, 5, 0,
    10, 9, 2, 1, 3, 18]

/--
info: 0    PUSH 5             16   GETF
2    PUSH 1             17   CALLI 2
4    NEW                19   PRINT
5    DUP                20   PRINT
6    PUSH 0             21   HALT
8    PUSH 22            22   SWAP
10   SETF               23   DROP
11   PUSH 7             24   ADD
13   OVER               25   PUSH 3
14   PUSH 0             27   RET
-/
#guard_msgs in
#eval columns hidden

/-- info: trap: stack underflow at 24 -/
#guard_msgs in
#eval go hidden

/--
info: 3
12
halted
-/
#guard_msgs in
#eval bare hidden

/--
info: refused at 17: CALLI, whose target is not known before running
-/
#guard_msgs in
#eval look hidden

def unused := "
  let five = 5 in
  let f y = y five (y 1) in
  print five"

/-- info: (false, true) -/
#guard_msgs in
#eval let p := read unused; (p.calls, (verify p.compile).isOk)

/-- info: (true, false) -/
#guard_msgs in
#eval let p := read twice; (p.calls, (verify p.compile).isOk)

/-! ## Safe all the same -/

/-- A program that calls a function is refused, and without the checks the
machine does the same as with them. -/
theorem refused_and_safe (ok : p.Ok) (h : p.calls = true) :
    (¬ ∃ t, verify p.compile = .ok t) ∧
      ∀ k, run k (start p.compile room false)
        = (run k (start p.compile room true)).unchecked := by
  constructor
  · intro ⟨t, ht⟩
    rw [Lambda.calls_refused ht] at h
    cases h
  · exact Lambda.lambda_same ok

/-- If the code halts on the machine without checks, the program halts too,
and has printed the same. -/
theorem halted_right (ok : p.Ok) {m : State p.compile room false}
    (r : Reach (start p.compile room false) m) (h : m.status = .halted) :
    ∃ s, Reach (Lambda.start p) s ∧ s.status = .halted
      ∧ s.conf.out = m.mem.out := by
  obtain ⟨s, hs, out, h' | h' | ⟨w, h', _⟩⟩ := Lambda.lambda_backward ok r
  · rw [h] at h'; cases h'
  · exact ⟨s, hs, h'.symm.trans h, out.symm⟩
  · rw [h] at h'; cases h'

def five := "
  let five = 5 in
  print (five (print 3))"

/--
info: 3
trap: not a reference
-/
#guard_msgs in
#eval rules five

/--
info: 3
trap: not a reference at 11
-/
#guard_msgs in
#eval bare (read five).compile

end Book.Closures
