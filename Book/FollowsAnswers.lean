import Book.Follows

/-!
# Answers to the exercises of chapter 5
-/

open Proof Proof.While Proof.Linear
open Book.Loops (read)

namespace Book.Follows

/-! ## Swapping without a third variable -/

def swapped : Cond Name :=
  .and (.eq (.var "x") (.var "B")) (.eq (.var "y") (.var "A"))

def at_start : Cond Name :=
  before "x" (.add (.var "x") (.var "y"))
    (before "y" (.sub (.var "x") (.var "y"))
      (before "x" (.sub (.var "x") (.var "y")) swapped))

/-- info: "x + y - (x + y - y) = B and x + y - y = A" -/
#guard_msgs in
#eval writeCond id at_start

/-! ## Three rows -/

/-- `x <= y`, `y <= z` and `z < x`, with `x` first. -/
def circle : List Row :=
  [([-1, 1, 0], 0), ([0, -1, 1], 0), ([1, 0, -1], -1)]

/-- info: [([-1, 1], 0), ([1, -1], -1)] -/
#guard_msgs in
#eval elim circle

/-- info: [([0], -1)] -/
#guard_msgs in
#eval elim (elim circle)

/-! ## A better answer about halves -/

/-- Divide a row by `m`, and round the constant down. -/
def shrink (m : Int) (r : Row) : Row := (r.1.map (· / m), r.2 / m)

theorem shrink_sat {r : Row} (positive : 0 < m)
    (even : ∀ a ∈ r.1, m ∣ a) (h : r.Sat x) : (shrink m r).Sat x := by
  obtain ⟨as, c⟩ := r
  have whole : dot as x = m * dot (as.map (· / m)) x := by
    rw [← dot_scale]
    congr 1
    rw [Linear.scale, List.map_map]
    refine (List.map_id' as).symm.trans (List.map_congr_left fun a h => ?_)
    exact (Int.mul_ediv_cancel' (even a h)).symm
  unfold Row.Sat at *
  simp only [whole] at h
  simp only [shrink]
  generalize dot (as.map (· / m)) x = d at *
  have : -d ≤ c / m := by
    rw [Int.le_ediv_iff_mul_le positive, Int.neg_mul, Int.mul_comm]
    omega
  omega

/-- info: true -/
#guard_msgs in
#eval refute (half.map (shrink 2))

/-! ## Multiplying -/

/-- info: true -/
#guard_msgs in
#eval (read (include_str "programs/multiply.while")).check

/-! ## Always no -/

def never (_ : Spec) : Bool := false

theorem never_sound {p : Spec} (h : never p = true)
    (_ : p.pre.eval σ = true) (_ : Ev (p.body, σ) (c, σ')) :
    p.post.eval σ' = true :=
  nomatch h

end Book.Follows
