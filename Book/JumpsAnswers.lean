import Book.Jumps

/-!
# Answers to the exercises of chapter 6
-/

open Proof Proof.While
open Proof.Stack (Instr)

namespace Book.Jumps

open Book.Loops (store)

variable {σ σ' : Store} {c d : Com}

/-! ## The bigger of two -/

/-- `if a <= b then r := b else r := a end` -/
def bigger : Com :=
  .ite (.le (.var "a") (.var "b")) (.assign "r" (.var "b"))
    (.assign "r" (.var "a"))

/--
info: 0    load a
1    load b
2    le
3    jumpz 7
4    load b
5    store r
6    jump 9
7    load a
8    store r
-/
#guard_msgs in
#eval list bigger.compile

/-! ## Adding for or -/

/-- `not (true or true)`, with a sum for `or`. -/
def sumForOr : List Instr :=
  [.push 1, .push 1, .push 1, .op .add, .op .sub, .store "r"]

/-- info: some [-1] -/
#guard_msgs in
#eval machine ["r"] sumForOr (store [])

/-! ## The same code -/

theorem skip_first : (Com.seq .skip c).compile = c.compile := by
  simp [Com.compile, Com.code]

theorem skip_last : (Com.seq c .skip).compile = c.compile := by
  simp [Com.compile, Com.code]

theorem same_code (same : c.compile = d.compile) :
    Ev (c, σ) (.skip, σ') ↔ Ev (d, σ) (.skip, σ') := by
  rw [compile_iff, compile_iff]
  unfold Com.start Com.stop
  rw [same]

/-! ## An empty stack -/

theorem ends_empty {m : Stack.State c.compile}
    (h : Ev (c.start σ) m) : m.stack = [] := by
  obtain ⟨σ', same, _⟩ := compile_answer h
  rw [same]
  rfl

/-! ## Jumps stay inside -/

/-- The position that an instruction may jump to. -/
def target : Instr → Option Nat
  | .jump j | .jumpz j => some j
  | _ => none

theorem Exp.no_jumps (a : Exp Name) : ∀ x ∈ a.code, target x = none := by
  induction a <;> simp_all [Exp.code, target] <;> grind

theorem Cond.no_jumps (p : Cond Name) :
    ∀ x ∈ p.code, target x = none := by
  have := Exp.no_jumps
  induction p <;> simp_all [Cond.code, target] <;> grind

theorem jumps_inside (c : Com) (i : Nat) (x : Instr) (j : Nat)
    (inside : x ∈ c.code i) (jumps : target x = some j) :
    i ≤ j ∧ j ≤ i + (c.code i).length := by
  have hp := Cond.no_jumps
  have ha := Exp.no_jumps
  induction c generalizing i with
  | skip => cases inside
  | assign y a =>
    simp only [Com.code, List.mem_append, List.mem_singleton] at inside
    rcases inside with h | rfl
    · simp [ha a x h] at jumps
    · cases jumps
  | seq c d hc hd =>
    simp only [Com.code, List.mem_append, List.length_append] at inside ⊢
    rcases inside with h | h
    · have := hc _ h
      omega
    · have := hd _ h
      omega
  | ite b c d hc hd =>
    simp only [Com.code, List.mem_append, List.mem_cons,
      List.length_append, List.length_cons] at inside ⊢
    rcases inside with h | rfl | h | rfl | h
    · simp [hp b x h] at jumps
    · cases jumps
      omega
    · have := hc _ h
      omega
    · cases jumps
      omega
    · have := hd _ h
      omega
  | loop b _ _ c hc =>
    simp only [Com.code, List.mem_append, List.mem_cons,
      List.length_append, List.length_cons, List.not_mem_nil,
      List.length_nil, or_false] at inside ⊢
    rcases inside with h | rfl | h | rfl
    · simp [hp b x h] at jumps
    · cases jumps
      omega
    · have := hc _ h
      omega
    · cases jumps
      omega

end Book.Jumps
