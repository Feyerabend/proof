import While.Proof.Checker
import While.Check.Reader

/-!
# Loops, and what they keep

The code of chapter 4 of the book: two rules for loops, one about what a loop
keeps and one about when it halts, and division with a remainder proved right
by hand with them. The programs are the files in `programs/`.
-/

open Proof Proof.While

namespace Book.Loops

variable {σ σ' : Store} {b inv : Cond Name} {dec : Option (Exp Name)}
  {c d : Com}

/-! ## Division -/

/-- `r := r - b; q := q + 1` -/
def body : Com :=
  .seq (.assign "r" (.sub (.var "r") (.var "b")))
    (.assign "q" (.add (.var "q") (.lit 1)))

/-- `while b <= r do r := r - b; q := q + 1 end` -/
def loop : Com :=
  .loop (.le (.var "b") (.var "r")) .tt none body

/-- `q := 0; r := a;` and then the loop. -/
def divide : Com :=
  .seq (.assign "q" (.lit 0)) (.seq (.assign "r" (.var "a")) loop)

/-! It is what the reader makes of the file. -/

#guard (Read.file (include_str "programs/plain.while")).toOption =
  some ⟨.tt, divide, .tt⟩

/-- The store with these values, and 0 for all other variables. -/
def store (values : List (Name × Int)) : Store :=
  fun x => (values.lookup x).getD 0

/-- The values of some variables each time a loop is about to test whether to
go on, for at most `k` steps. -/
def watch (xs : List Name) : Nat → Com → Store → List (List Int)
  | 0, _, _ => []
  | k + 1, c, σ =>
    let now := match c with
      | .loop .. => [xs.map σ]
      | _ => []
    match next c σ with
    | none => now
    | some (c', σ') => now ++ watch xs k c' σ'

/-- info: [[0, 17], [1, 12], [2, 7], [3, 2]] -/
#guard_msgs in
#eval watch ["q", "r"] 100 divide (store [("a", 17), ("b", 5)])

/-- info: [[0, 17], [1, 17], [2, 17], [3, 17]] -/
#guard_msgs in
#eval watch ["q", "r"] 20 divide (store [("a", 17), ("b", 0)])

/-! ## Two rules for loops -/

/-- A run of `c; d` is a run of `c` and then a shorter one of `d`. -/
theorem split (h : Steps k (Com.seq c d, σ) (.skip, σ')) :
    ∃ σ₁ j, j < k ∧ Reach (c, σ) (.skip, σ₁) ∧
      Steps j (d, σ₁) (.skip, σ') := by
  induction k generalizing c σ with
  | zero => cases h
  | succ k ih =>
    cases h with
    | cons step rest =>
      cases step with
      | seq step =>
        obtain ⟨σ₁, j, less, first, second⟩ := ih rest
        exact ⟨σ₁, j, by omega, .step step first, second⟩
      | done => exact ⟨σ, k, by omega, .refl, rest⟩

/-- What each round keeps, the loop keeps. -/
theorem loop_keeps {I : Store → Prop}
    (round : ∀ σ σ', I σ → b.eval σ = true →
      Reach (c, σ) (.skip, σ') → I σ')
    (start : I σ)
    (h : Reach (Com.loop b inv dec c, σ) (.skip, σ')) :
    I σ' ∧ b.eval σ' = false := by
  obtain ⟨k, h⟩ := h
  induction k using Nat.strongRecOn generalizing σ with
  | ind k ih =>
    cases h with
    | cons step rest =>
      cases step with
      | leave no =>
        cases rest with
        | refl => exact ⟨start, no⟩
        | cons step _ => cases step
      | again yes =>
        obtain ⟨σ₁, j, less, first, second⟩ := split rest
        exact ih j (by omega) (round σ σ₁ start yes first) second

/-- If a number goes down in each round, and is never below 0 when a round
begins, then the loop halts. -/
theorem loop_halts {I : Store → Prop} (measure : Store → Int)
    (round : ∀ σ, I σ → b.eval σ = true → 0 ≤ measure σ ∧
      ∃ σ', Reach (c, σ) (.skip, σ') ∧ I σ' ∧ measure σ' < measure σ)
    (start : I σ) :
    ∃ σ', Reach (Com.loop b inv dec c, σ) (.skip, σ') := by
  generalize size : (measure σ + 1).toNat = n
  induction n using Nat.strongRecOn generalizing σ with
  | ind n ih =>
    cases test : b.eval σ with
    | false => exact ⟨σ, .step (Step.leave test) .refl⟩
    | true =>
      obtain ⟨floor, σ₁, first, keeps, less⟩ := round σ start test
      obtain ⟨σ', rest⟩ := ih _ (by omega) keeps rfl
      exact ⟨σ', .step (Step.again test)
        ((Reach.seq first _).trans (.step Step.done rest))⟩

/-! ## Division is right -/

/-- What stays true: with `A` and `B` for the numbers we began with. -/
def Kept (A B : Int) (σ : Store) : Prop :=
  σ "b" = B ∧ A = σ "q" * B + σ "r" ∧ 0 ≤ σ "r"

/-- One round of the loop. -/
def after (σ : Store) : Store :=
  (σ.set "r" (σ "r" - σ "b")).set "q" (σ "q" + 1)

theorem round_runs (σ : Store) : Reach (body, σ) (.skip, after σ) :=
  (run_sound (k := 3) rfl).2

theorem round_keeps (kept : Kept A B σ) (more : B ≤ σ "r") :
    Kept A B (after σ) := by
  obtain ⟨same, sum, floor⟩ := kept
  refine ⟨same, ?_, ?_⟩
  · show A = (σ "q" + 1) * B + (σ "r" - σ "b")
    rw [Int.add_mul]
    omega
  · show 0 ≤ σ "r" - σ "b"
    omega

/-- The store when the loop begins. -/
def begin (σ : Store) : Store := (σ.set "q" 0).set "r" (σ "a")

theorem begin_kept (h : 0 ≤ σ "a") : Kept (σ "a") (σ "b") (begin σ) := by
  refine ⟨rfl, ?_, h⟩
  show σ "a" = 0 * σ "b" + σ "a"
  omega

/-- The program is at its answer exactly when the loop is, from `begin σ`. -/
theorem to_loop (σ : Store) : Reach (divide, σ) (loop, begin σ) :=
  .step (Step.seq .assign) (.step Step.done
    (.step (Step.seq .assign) (.step Step.done .refl)))

/-- What a state computes to, a state further on also computes to. -/
theorem past {s t v : State} (h : Reach s t) : Ev s v → Ev t v := by
  obtain ⟨k, h⟩ := h
  induction h with
  | refl => exact id
  | cons step _ ih => exact fun e => ih (e.after step)

/-- If the division halts, the quotient and the remainder are right. -/
theorem divide_right (h : Ev (divide, σ) (.skip, σ'))
    (start : 0 ≤ σ "a") :
    σ "a" = σ' "q" * σ "b" + σ' "r" ∧ 0 ≤ σ' "r" ∧ σ' "r" < σ "b" := by
  have ⟨⟨same, sum, floor⟩, stop⟩ :=
    loop_keeps (I := Kept (σ "a") (σ "b"))
      (fun σ₁ σ₂ kept more run => by
        have more : σ₁ "b" ≤ σ₁ "r" := of_decide_eq_true more
        have : σ₂ = after σ₁ :=
          congrArg Prod.snd (run.unique rfl (round_runs σ₁) rfl)
        exact this ▸ round_keeps kept (kept.1 ▸ more))
      (begin_kept start) (past (to_loop σ) h).2
  have stop : ¬ σ' "b" ≤ σ' "r" := of_decide_eq_false stop
  exact ⟨sum, floor, by omega⟩

/-- And it does halt, if we do not divide by 0 or less. -/
theorem divide_halts (start : 0 ≤ σ "a") (positive : 0 < σ "b") :
    ∃ σ', Ev (divide, σ) (.skip, σ') := by
  have ⟨σ', h⟩ := loop_halts (I := Kept (σ "a") (σ "b"))
    (b := .le (.var "b") (.var "r")) (inv := .tt) (dec := none)
    (c := body) (measure := fun σ₁ => σ₁ "r")
    (fun σ₁ kept more => by
      have more : σ₁ "b" ≤ σ₁ "r" := of_decide_eq_true more
      refine ⟨kept.2.2, after σ₁, round_runs σ₁,
        round_keeps kept (kept.1 ▸ more), ?_⟩
      show σ₁ "r" - σ₁ "b" < σ₁ "r"
      have := kept.1
      omega)
    (begin_kept start)
  exact ⟨σ', rfl, (to_loop σ).trans h⟩

/-! ## A loop that never ends -/

/-- `while true do skip end` halts from no store at all. -/
theorem forever :
    ¬ ∃ σ', Ev (Com.loop .tt .tt none .skip, σ) (.skip, σ') :=
  fun ⟨_, h⟩ => by
    have := loop_keeps (I := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial h.2
    exact Bool.noConfusion this.2

/-! ## The square root -/

/-- The program in a file. If it cannot be read, a program that breaks its
promise. -/
def read (text : String) : Spec :=
  (Read.file text).toOption.getD ⟨.tt, .skip, .not .tt⟩

def root : Spec := read (include_str "programs/root.while")

/-- info: [[0, 1, 1], [1, 4, 3], [2, 9, 5], [3, 16, 7], [4, 25, 9]] -/
#guard_msgs in
#eval watch ["r", "x", "y"] 100 root.body (store [("n", 20)])

end Book.Loops
