import Book.CallsAnswers
import Book.Leaps

/-!
# Answers to the exercises of chapter 11
-/

open Proof Proof.Grow
open Proof.Basal (Program Stmt)

namespace Book.Leaps
open Book.Traps Book.Trusts
open Book.Calls (ones)

variable {p : Program} {room : Mem → Nat → Bool}

/-! ## Into a choice -/

def choice := "
  GOTO B
  IF 1 = 1 THEN
    PRINT 1
  ELSE
    PRINT 2
    ! B
    PRINT 3
  ENDIF
  PRINT 4"

/--
info: 3
4
halted
-/
#guard_msgs in
#eval rules choice

/-! ## No way back -/

def lost (n : Nat) := s!"
  ! TOP
  LET N = N + 1
  GOSUB AWAY
  END
  ! AWAY
  IF N < {n} THEN
    GOTO TOP
  ENDIF
  PRINT N
  END"

/--
info: 200
halted
-/
#guard_msgs in
#eval rules (lost 200)

/--
info: 200
halted
-/
#guard_msgs in
#eval machine (lost 200)

/--
info: 1000
halted
-/
#guard_msgs in
#eval rules (lost 1000)

/-- info: trap: too many nested calls -/
#guard_msgs in
#eval machine (lost 1000)

/-- info: refused at 0: code shared by two functions -/
#guard_msgs in
#eval owners (read (lost 200)).compile

/-! ## Each its own -/

def apart := "
  GOSUB ONE
  GOSUB TWO
  END
  ! ONE
  LET X = 1
  GOSUB SHOW
  RETURN
  ! TWO
  LET X = 2
  GOSUB SHOW
  RETURN
  ! SHOW
  PRINT X
  RETURN"

/--
info: 1
2
halted
-/
#guard_msgs in
#eval bare (read apart).compile

/-- info: (true, true) -/
#guard_msgs in
#eval let p := read apart; (decide p.Ok, decide p.Fits)

/-! ## Two reasons -/

theorem two_reasons (ok : p.Ok) {m : State p.compile room true}
    (r : Reach (start p.compile room true) m)
    (h : m.status = .trapped w) (hw : w.full = false) :
    w = .zero ∨ w = .noCall := by
  obtain ⟨s, _, hs, _, _, _, h' | h' | ⟨w', h', full⟩⟩ :=
    Basal.compile_backward ok r
  · rw [h] at h'; cases h'
  · exact Basal.trap_why ok hs (h'.1.symm.trans h)
  · rw [h] at h'; cases h'; rw [hw] at full; cases full

/-! ## Accepted all the same -/

/-- The sum comes after `END`, and needs 257 values. -/
def behind : Program := ⟨.seq .stop (.print (ones 256))⟩

/-- info: (true, false) -/
#guard_msgs in
#eval (decide behind.Ok, decide behind.Fits)

/-- info: true -/
#guard_msgs in
#eval (verify behind.compile).isOk

/-- info: halted -/
#guard_msgs in
#eval bare behind.compile

end Book.Leaps
