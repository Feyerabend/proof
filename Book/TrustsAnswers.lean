import Book.Trusts
import Book.TrapsAnswers

/-!
# Answers to the exercises of chapter 9
-/

open Proof Proof.Grow
open Std (HashMap)

namespace Book.Trusts
open Book.Traps

variable {code : Array Int} {room : Mem → Nat → Bool}

/-! ## By hand -/

/--
info: 0    0   PUSH 3
2    1   DUP
3    2   PRINT
4    1   PUSH 1
6    2   SUB
7    1   DUP
8    2   JZ 12
10   1   JMP 2
12   1   HALT
-/
#guard_msgs in
#eval look count

/-! ## Values that are left -/

/-- PUSH 1, JMP 0. -/
def pile : Array Int := #[1, 1, 6, 0]

/-- info: trap: stack overflow at 0 -/
#guard_msgs in
#eval go pile

/-- info: refused at 0: paths meet with different numbers of values -/
#guard_msgs in
#eval look pile

/-! ## Two owners -/

/-- The function at 14 is called at 6, and jumped to at 12. -/
def shared : Array Int :=
  #[1, 9, 1, 0, 7, 12, 17, 14, 1, 5, 0, 0, 6, 14, 18]

/--
info: 0    PUSH 9
2    PUSH 0
4    JZ 12
6    CALL 14 1
9    PRINT
10   HALT
11   HALT
12   JMP 14
14   RET
-/
#guard_msgs in
#eval list shared

/-- info: refused at 14: code shared by two functions -/
#guard_msgs in
#eval look shared

/-- info: trap: return without call at 14 -/
#guard_msgs in
#eval go shared

/-- info: no rule at 14 -/
#guard_msgs in
#eval bare shared

/-! ## Room without the checks -/

theorem bare_room (ok : verify code = .ok t)
    {m : State code room false}
    (run : Reach (start code room false) m) : Room m.mem := by
  have ⟨m', run', same⟩ := Enkel.reach_checked ok run
  rw [same]
  exact always_room run'

/-! ## A rule that is not needed -/

theorem any_starts {starts : HashMap Nat Unit}
    (h : follow code starts
      { args := HashMap.emptyWithCapacity.insert 0 0 }
      [(0, 0, 0)] = .ok t) :
    t.Closed code [] := by
  refine follow_closed ⟨by simp, fun h => ?_, by simp⟩ h
  simp only [HashMap.getElem?_insert] at h
  split at h <;> simp_all

end Book.Trusts
