import Book.Sorted

/-!
# Answers to the exercises of chapter 16
-/

open Proof Proof.Lark

namespace Book.Sorted
open Book.Stuck
open Proof.Lark.Lists hiding Sorted
open Proof.Lark.Quicksort (quick)

attribute [local instance] Lists.decls Lists.rdecls Lists.rdecls_sound

/-! ## All of them alike -/

def alike (n : Nat) : List Int := List.replicate n 1

/--
info: sort: [646, 1286, 2566, 5126]
quick: [4275, 15830, 60840, 238460]
-/
#guard_msgs in
#eval costs alike

/-! ## In order already -/

theorem already (hf : Sorts f) (hx : xs.Pairwise (· ≤ ·))
    (h : Gives f xs ys) : ys = xs :=
  one_way (hf.numbers _ _ h) (hf.order _ _ h) hx

/-! ## Without the types -/

theorem ins_order (x : Int) {xs : List Int}
    (h : xs.Pairwise (· ≤ ·)) : (ins x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .cons (by simp) .nil
  | cons k t ih =>
    obtain ⟨hk, ht⟩ := List.pairwise_cons.mp h
    unfold ins
    split
    next hx =>
      refine .cons (fun y hy => ?_) h
      cases hy with
      | head => exact hx
      | tail _ hy => exact Int.le_trans hx (hk y hy)
    next hx =>
      refine .cons (fun y hy => ?_) (ih ht)
      cases (ins_same x t).mem_iff.mp hy with
      | head => omega
      | tail _ hy => exact hk y hy

theorem isort_order (xs : List Int) : (isort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons h t ih => exact ins_order h ih

/-! ## The right total -/

/--
info: insert: accepted
sort: accepted
copy: rejected, a condition cannot be shown
-/
#guard_msgs in
#eval verdicts (include_str "programs/totals.lark")

/-- info: level [1, 3, 2]: [2, 2, 2] -/
#guard_msgs in
#eval tryAll [("level", level)] [1, 3, 2]

/-! ## Each number once -/

structure SortsOnce (f : OnLists) : Prop where
  answers : Answers f
  order : ∀ xs ys, Gives f xs ys → ys.Pairwise (· < ·)
  members : ∀ xs ys, Gives f xs ys → ∀ n, n ∈ ys ↔ n ∈ xs

theorem once_agree (hf : SortsOnce f) (hg : SortsOnce g)
    (h₁ : Gives f xs ys) (h₂ : Gives g xs zs) : ys = zs := by
  have hy := hf.order _ _ h₁
  have hz := hg.order _ _ h₂
  have p : ys.Perm zs :=
    (List.perm_ext_iff_of_nodup (hy.imp Int.ne_of_lt)
      (hz.imp Int.ne_of_lt)).mpr fun n =>
        (hf.members _ _ h₁ n).trans (hg.members _ _ h₂ n).symm
  exact p.eq_of_pairwise (fun _ _ _ _ h k => by omega) hy hz

theorem sort_not_once : ¬ SortsOnce sort := fun h =>
  absurd (h.order [1, 1] [1, 1] (gives _ _ 200 rfl)) (by decide)

end Book.Sorted
