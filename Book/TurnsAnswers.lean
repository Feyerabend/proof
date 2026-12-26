import Book.ClosuresAnswers
import Book.Turns

/-!
# Answers to the exercises of chapter 13
-/

open Proof Proof.Grow

namespace Book.Turns
open Book.Leaps (tell)

/-! ## The sum so far -/

def sums := "
  main:  CORO sum
         LOAD 0  PUSH 5   RESUME  PRINT
         LOAD 0  PUSH 10  RESUME  PRINT
         LOAD 0  PUSH 20  RESUME  PRINT
         HALT
  sum:   LOAD 0  YIELD
         ADD  JMP sum"

/--
info: 5
15
35
halted
-/
#guard_msgs in
#eval go sums

/-! ## Turns of 13 -/

/-- info: [40, 40, 40, 40] -/
#guard_msgs in
#eval [13, 26, 39, 52].map fun n => total (race n)

/-! ## A lock that stays shut -/

def shut (n : Nat) : String :=
  share n "adder" "adder" ++ adder lock ""

/-- info: still running -/
#guard_msgs in
#eval go (shut 5)

/-! ## Back as before -/

/-- When no more coroutines are running than before `resume`, the machine
has been back at the caller, with all that was the caller's in place. -/
theorem back_as_before {t t1 t' : Threads.State code room}
    (r : Reach (Threads.start code room) t)
    (hn : Threads.next t = some t1)
    (hl : t.control.chain.length < t1.control.chain.length)
    (r' : Reach t1 t')
    (hb : t'.control.chain.length ≤ t.control.chain.length) :
    ∃ u v, Reach t1 u ∧ Reach u t' ∧
      u.mem.stack = v :: t.mem.stack.drop 2 ∧ u.mem.fp = t.mem.fp := by
  obtain ⟨a, co, s, hs, h | ⟨u, v, r1, r2, _, h1, h2, _⟩⟩ :=
    Threads.resume_returns r hn hl r'
  · omega
  · exact ⟨u, v, r1, r2, by rw [h1, hs]; rfl, h2⟩

/-! ## Two locks -/

/-- Takes one lock and then the other, and adds 1 to place 0. -/
def taker (name : String) (first second : Nat) : String := s!"
  {name}:   PUSH {first}  TAS  JZ {name}1  JMP {name}
  {name}1:  PUSH {second}  TAS  JZ {name}2  JMP {name}1
  {name}2:  PUSH 0  PUSH 0  LOADM  PUSH 1  ADD  STOREM
         PUSH {first}  PUSH 0  STOREM
         PUSH {second}  PUSH 0  STOREM
         PUSH 0  RET"

def crossed (n : Nat) : String :=
  share n "a" "b" ++ taker "a" 1 2 ++ taker "b" 2 1

def ordered (n : Nat) : String :=
  share n "a" "b" ++ taker "a" 1 2 ++ taker "b" 1 2

/--
info: 2
halted
-/
#guard_msgs in
#eval go (crossed 0)

/-- info: still running -/
#guard_msgs in
#eval go (crossed 4)

/--
info: 2
halted
-/
#guard_msgs in
#eval go (ordered 4)

end Book.Turns
