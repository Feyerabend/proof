import Book.Loops

/-!
# Answers to the exercises of chapter 4
-/

open Proof Proof.While

namespace Book.Loops

variable {σ σ' : Store}

/-! ## Never by nothing -/

theorem divide_by_zero (start : 0 ≤ σ "a") (zero : σ "b" ≤ 0) :
    ¬ ∃ σ', Ev (divide, σ) (.skip, σ') := by
  intro ⟨σ', h⟩
  have := divide_right h start
  omega

/-! ## Odd numbers and squares -/

theorem root_round {r x y : Int}
    (square : x = (r + 1) * (r + 1)) (odd : y = 2 * r + 1) :
    x + (y + 2) = (r + 1 + 1) * (r + 1 + 1) ∧
      y + 2 = 2 * (r + 1) + 1 := by
  have : (r + 1 + 1) * (r + 1 + 1) =
      (r + 1) * (r + 1) + 2 * (r + 1) + 1 := by
    generalize r + 1 = s
    rw [Int.add_mul, Int.mul_add]
    omega
  omega

/-! ## Adding up -/

/-- `s := s + i; i := i + 1` -/
def addBody : Com :=
  .seq (.assign "s" (.add (.var "s") (.var "i")))
    (.assign "i" (.add (.var "i") (.lit 1)))

/-- `while i <= n do s := s + i; i := i + 1 end` -/
def addLoop : Com := .loop (.le (.var "i") (.var "n")) .tt none addBody

def AddKept (N : Int) (σ : Store) : Prop :=
  σ "n" = N ∧ σ "i" ≤ N + 1 ∧ 2 * σ "s" = σ "i" * (σ "i" - 1)

theorem add_right (h : Reach (addLoop, σ) (.skip, σ'))
    (positive : 0 ≤ σ "n") (one : σ "i" = 1) (zero : σ "s" = 0) :
    2 * σ' "s" = (σ "n" + 1) * σ "n" := by
  have ⟨⟨same, top, sum⟩, stop⟩ :=
    loop_keeps (I := AddKept (σ "n"))
      (fun σ₁ σ₂ ⟨same, top, sum⟩ more run => by
        have more : σ₁ "i" ≤ σ₁ "n" := of_decide_eq_true more
        cases congrArg Prod.snd
          (run.unique rfl (run_sound (k := 3) (c := addBody) rfl).2 rfl)
        refine ⟨same, ?_, ?_⟩
        · show σ₁ "i" + 1 ≤ σ "n" + 1
          omega
        · show 2 * (σ₁ "s" + σ₁ "i") = (σ₁ "i" + 1) * (σ₁ "i" + 1 - 1)
          rw [Int.add_sub_cancel, Int.add_mul]
          rw [Int.mul_sub] at sum
          omega)
      ⟨rfl, by omega, by simp [one, zero]⟩ h
  have stop : ¬ σ' "i" ≤ σ' "n" := of_decide_eq_false stop
  have last : σ' "i" = σ "n" + 1 := by omega
  rw [sum, last, Int.add_sub_cancel]

end Book.Loops
