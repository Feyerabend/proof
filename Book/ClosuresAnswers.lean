import Book.LeapsAnswers
import Book.Closures

/-!
# Answers to the exercises of chapter 12
-/

open Proof Proof.Grow
open Proof.Lambda (Exp Val)

namespace Book.Closures
open Book.Traps Book.Trusts
open Book.Calls (columns)

variable {p : Exp} {room : Mem → Nat → Bool}

/-! ## Two from one -/

def both := "
  let add x y = x + y in
  let a = add 1 in
  let b = add 2 in
  print (a 10);
  print (b 10)"

/--
info: 11
12
halted
-/
#guard_msgs in
#eval rules both

/--
info: function 0: fun x
function 1: fun y, x = 1
function 2: fun y, x = 2
-/
#guard_msgs in
#eval functions both

/--
info: block 1: 62
block 2: 78, 1
block 3: 78, 2
-/
#guard_msgs in
#eval blocks both

/-! ## The same function -/

def same := "
  let f x = x in
  let g x = x in
  let h = f in
  print (f = g);
  print (f = h)"

/--
info: 0
1
halted
-/
#guard_msgs in
#eval rules same

/-! ## Yes or no -/

def first := "
  let twice f x = f (f x) in
  print 1"

def second := "
  print (if 1 = 1 then 2 else (fun x -> x) 3)"

def third := "
  let f x = x in
  let g = f in
  print (g = f)"

/-- info: [true, false, true] -/
#guard_msgs in
#eval [first, second, third].map fun t => (verify (read t).compile).isOk

/-! ## No other trap -/

/-- If the machine without checks traps, it is full, or the program traps
for the same reason. -/
theorem trapped_right (ok : p.Ok) {m : State p.compile room false}
    (r : Reach (start p.compile room false) m)
    (h : m.status = .trapped w) :
    w.spent ∨ w = .zero ∨ w = .notNumber ∨ w = .notReference := by
  obtain ⟨s, hs, _, h' | h' | ⟨w', h', full⟩⟩ :=
    Lambda.lambda_backward ok r
  · rw [h] at h'; cases h'
  · exact .inr (Lambda.trap_why hs (h'.symm.trans h))
  · rw [h] at h'; cases h'; exact .inl full

/-! ## Round and round -/

def forever := "
  let rec f x = f x in
  f 0"

/-- info: still running -/
#guard_msgs in
#eval rules forever

/-- info: trap: stack overflow -/
#guard_msgs in
#eval machine forever

/-- info: trap: stack overflow at 36 -/
#guard_msgs in
#eval bare (read forever).compile

end Book.Closures
