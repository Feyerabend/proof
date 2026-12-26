import Book.Waiting
import Lark.Proof.Quicksort

/-!
# Sorted is not enough

The code of chapter 16 of the book: a type for sorted lists, a sort that has
it, others that have it and do not sort, what has to be said besides, and why
that is enough. The programs and most of the proofs are in
`Lark/Proof/Lists.lean` and `Lark/Proof/Quicksort.lean`.
-/

open Proof Proof.Lark

namespace Book.Sorted
open Book.Stuck
open Proof.Lark.Lists hiding Sorted
open Proof.Lark.Quicksort (quick quick_run qs qs_perm quick_sound)

attribute [local instance] Lists.decls Lists.rdecls Lists.rdecls_sound

/-- A program from a list of numbers to a list of numbers. -/
abbrev OnLists := Expr [] (.fn Lists.List Lists.List)

/-! ## What a program gives -/

/-- `f` gives the list `ys` for the list `xs`. -/
def Gives (f : OnLists) (xs ys : List Int) : Prop :=
  ∃ v, Halts (.app f (ofList xs)) v ∧ elems v.toExpr = ys

/-- Run the machine, and count its steps. -/
def runOn (f : OnLists) (xs : List Int) (limit : Nat := 100000) :
    Option (List Int) × Nat :=
  go limit (State.init (.app f (ofList xs))) 0
where
  go (limit : Nat) (s : State Lists.List) (taken : Nat) :
      Option (List Int) × Nat :=
    match limit, s.step with
    | _, none => match s with
      | .ret v _ => (some (elems v.toExpr), taken)
      | _ => (none, taken)
    | 0, _ => (none, taken)
    | n + 1, some s' => go n s' (taken + 1)

/-- Each program on the same list. -/
def tryAll (fs : List (String × OnLists)) (xs : List Int) : IO Unit :=
  for (name, f) in fs do
    IO.println <| s!"{name} {xs}: " ++ match runOn f xs with
      | (some ys, _) => toString ys
      | (none, n) => s!"no answer after {n} steps"

/-! ## Programs that have the type -/

/-- `fn nothing(xs) = Nil` -/
def nothing : OnLists := .lam nil

/-- `fn forever(xs) = forever(xs)` -/
def forever : OnLists := .recfn (.app (.var v₁) (.var v₀))

/-- What goes in the place of `insert` -/
abbrev Putting (g : Ctx) := Expr g (.fn .int (.fn Lists.List Lists.List))

/-- Insertion sort, with a `put` that puts a number into a list -/
def sortBy (put : ∀ {g}, Putting g) : OnLists :=
  .recfn (matchL (.var v₀) nil
    (.app (.app put (.var v₁)) (.app (.var v₅) (.var v₀))))

def add : Putting g :=
  .recfn (.lam (matchL (.var v₀) (cons (.var v₃) nil)
    (.ite (.cmp Examples.lt (.var v₅) (.var v₁))
      (cons (.var v₅) (cons (.var v₁) (.var v₀)))
      (.ite (.cmp Examples.lt (.var v₁) (.var v₅))
        (cons (.var v₁) (.app (.app (.var v₆) (.var v₅)) (.var v₀)))
        (cons (.var v₁) (.var v₀))))))

def copy : Putting g :=
  .lam (.lam (matchL (.var v₀) (cons (.var v₃) nil)
    (cons (.var v₁) (cons (.var v₁) (.var v₀)))))

def once : OnLists := sortBy add
def level : OnLists := sortBy copy

example : sort = sortBy insert := rfl

/-- `fn same(xs) = xs`, which does not have the type. -/
def same : OnLists := .lam (.var v₀)

def five : List (String × OnLists) :=
  [("sort", sort), ("nothing", nothing), ("forever", forever),
   ("once", once), ("level", level)]

/--
info: sort [3, 1, 2, 1]: [1, 1, 2, 3]
nothing [3, 1, 2, 1]: []
forever [3, 1, 2, 1]: no answer after 100000 steps
once [3, 1, 2, 1]: [1, 2, 3]
level [3, 1, 2, 1]: [1, 1, 1, 1]
-/
#guard_msgs in
#eval tryAll five [3, 1, 2, 1]

/-! ## The type -/

/-- An `insert` that always puts the number first is refused. -/
theorem first_refused : ¬ Checks badInsert insertTy := badInsert_refused

theorem nothing_type : Checks nothing sortTy := type_not_enough

theorem forever_type : Checks forever sortTy :=
  .recGen fun n => .app (ra := atLeast fun _ => n) (rb := sorted fun _ => n)
    (HasR.inst (r := sortAt) .var fun _ => n) .var

theorem add_type : HasR Φ rg add insertTy := by
  refine .recGen fun n => .lam (.open (q := 1) (i := fun _ => one n) .var
    (.case .var (cons_sorted .var .var nil_sorted)
      (.split .var (.iteCmp .var .var
        (cons_sorted .var .var
          (cons_sorted (.sub (.den .var) (.base ?_)) .var .var))
        (.iteCmp .var .var (cons_sorted .var .var ?_)
          (cons_sorted .var .var .var))))))
  · intro η h m hm
    have := h.2
    simp only [Examples.lt, decide_eq_true_eq] at this
    simp only [Var.pos] at this hm ⊢
    omega
  · refine .app (ra := sorted fun η => η p₁ 0) (rb := sorted fun η => η p₁ 0)
      (.app (ra := .int fun η v => η p₁ 0 ≤ v)
        (rb := .fn (sorted fun η => η p₁ 0) (sorted fun η => η p₂ 0))
        (HasR.inst (r := insertAt) .var fun η => η p₁ 0)
        (.sub (.den .var) (.base ?_))) .var
    intro η h m hm
    have := h.2
    simp only [Examples.lt, decide_eq_true_eq] at this
    simp only [Var.pos, p₁, p₀] at this hm ⊢
    omega

theorem copy_type : HasR Φ rg copy insertTy := by
  refine .gen fun n => .lam (.lam (.open (q := 1) (i := fun _ => one n) .var
    (.case .var (cons_sorted .var .var nil_sorted)
      (.split .var (cons_sorted .var .var
        (cons_sorted (.sub (.den .var) (.base ?_)) .var .var))))))
  intro η h m hm
  exact Int.le_of_eq hm.symm

/-- Whatever we put in the place of `insert`, its type is enough. -/
theorem sortBy_type {put : ∀ {g}, Putting g}
    (h : ∀ {g} {Φ : IEnv g → Prop} {rg}, HasR Φ rg put insertTy) :
    Checks (sortBy put) sortTy := by
  refine .recGen fun n => .open (q := 0) (i := fun _ => one n) .var
    (.case .var nil_sorted (.split .var ?_))
  exact .app (ra := sorted fun _ => n) (rb := sorted fun _ => n)
    (.app (ra := .int fun _ v => n ≤ v)
      (rb := .fn (sorted fun _ => n) (sorted fun _ => n))
      (h.inst fun _ => n) .var)
    (.app (ra := atLeast fun _ => n) (rb := sorted fun _ => n)
      (HasR.inst (r := sortAt) .var fun _ => n) .var)

theorem sort_type : Checks sort sortTy := sortBy_type insert_ok

theorem once_type : Checks once sortTy := sortBy_type add_type

theorem level_type : Checks level sortTy := sortBy_type copy_type

/-! ## What the type says -/

/-- If there is an answer, it is in order. -/
def InOrder (f : OnLists) : Prop :=
  ∀ xs ys, Gives f xs ys → ys.Pairwise (· ≤ ·)

theorem in_order (d : Checks f sortTy) : InOrder f := by
  rintro xs _ ⟨v, h, rfl⟩
  obtain ⟨n, hn⟩ := exists_lower xs
  exact (sorted_sound (i := fun _ => n)
    (.app (ra := atLeast fun _ => n) (rb := sorted fun _ => n)
      (d.inst fun _ => n) (ofList_ok xs hn)) h).pairwise

/-! ## The rest -/

/-- The answer has the numbers of the input, equally many times. -/
def SameNumbers (f : OnLists) : Prop :=
  ∀ xs ys, Gives f xs ys → ys.Perm xs

/-- There is an answer for each list. -/
def Answers (f : OnLists) : Prop :=
  ∀ xs, ∃ ys, Gives f xs ys

structure Sorts (f : OnLists) : Prop where
  answers : Answers f
  order : InOrder f
  numbers : SameNumbers f

/-- Two lists have the same numbers when each number is there equally
many times. -/
theorem perm_count {xs ys : List Int} :
    ys.Perm xs ↔ ∀ n, ys.count n = xs.count n :=
  List.perm_iff_count

theorem gives (f : OnLists) (xs : List Int) (steps : Nat)
    (h : ((State.init (.app f (ofList xs))).run steps).map
      (elems ·.toExpr) = some ys) : Gives f xs ys := by
  cases hr : (State.init (.app f (ofList xs))).run steps with
  | none => rw [hr] at h; cases h
  | some v => rw [hr] at h; cases h; exact ⟨v, State.run_sound _ hr, rfl⟩

theorem nothing_fails : ¬ SameNumbers nothing := fun h =>
  absurd (h [1] [] (gives _ _ 30 rfl)) (by decide)

theorem once_fails : ¬ SameNumbers once := fun h =>
  absurd (h [1, 1] [1] (gives _ _ 200 rfl)) (by decide)

theorem level_fails : ¬ SameNumbers level := fun h =>
  absurd (h [1, 2] [2, 2] (gives _ _ 200 rfl)) (by decide)

theorem same_fails : ¬ InOrder same := fun h =>
  absurd (h [2, 1] [2, 1] (gives _ _ 60 rfl)) (by decide)

theorem forever_fails : ¬ Answers forever := by
  intro h
  obtain ⟨_, v, h, _⟩ := h []
  obtain ⟨hs, hv⟩ := cek_iff_step.mp ⟨_, h, rfl⟩
  have again : Step (.app forever (ofList [])) (.app forever (ofList [])) :=
    .betaRec (ofList_val [])
  have stay : v.toExpr = .app forever (ofList []) :=
    Reach.keeps (I := (· = .app forever (ofList [])))
      (fun s h => (h ▸ s : Step (.app forever (ofList [])) _).det again)
      hs rfl
  exact hv.no_step (stay ▸ again)

/-! ## Following the run -/

/-- If the rules lead to `ys`, then the machine gives `ys` and nothing else. -/
theorem gives_iff {f : OnLists}
    (r : Proof.Reach (.app f (ofList xs)) (ofList zs)) :
    Gives f xs ys ↔ ys = zs := by
  constructor
  · rintro ⟨v, h, rfl⟩
    obtain ⟨hs, hv⟩ := cek_iff_step.mp ⟨v, h, rfl⟩
    rw [Reach.unique hs hv r (ofList_val _), elems_ofList]
  · rintro rfl
    obtain ⟨v, h, hv⟩ := cek_iff_step.mpr ⟨r, ofList_val _⟩
    exact ⟨v, h, by rw [hv, elems_ofList]⟩

theorem sort_gives : Gives sort xs ys ↔ ys = isort xs :=
  gives_iff (sort_run xs)

theorem ins_same (x : Int) (xs : List Int) :
    (ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons h t ih =>
    unfold ins
    split
    · exact .refl _
    · exact (ih.cons h).trans (.swap x h t)

theorem isort_same (xs : List Int) : (isort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons h t ih => exact (ins_same h (isort t)).trans (ih.cons h)

theorem sort_sorts : Sorts sort where
  answers xs := ⟨isort xs, sort_gives.mpr rfl⟩
  order := in_order sort_type
  numbers xs ys h := by
    rw [sort_gives.mp h]
    exact isort_same xs

/-! ## Is it enough now? -/

/-- Two lists in order, with the same numbers, are the same list. -/
theorem one_way {xs ys : List Int} (h : xs.Perm ys)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) : xs = ys :=
  h.eq_of_pairwise (fun _ _ _ _ => Int.le_antisymm) hx hy

/-- Two programs that sort give the same answers. -/
theorem same_answers (hf : Sorts f) (hg : Sorts g)
    (h₁ : Gives f xs ys) (h₂ : Gives g xs zs) : ys = zs :=
  one_way ((hf.numbers _ _ h₁).trans (hg.numbers _ _ h₂).symm)
    (hf.order _ _ h₁) (hg.order _ _ h₂)

/-! ## Another sort -/

theorem quick_gives : Gives quick xs ys ↔ ys = qs xs :=
  gives_iff (quick_run xs)

theorem quick_sorts : Sorts quick where
  answers xs := ⟨qs xs, quick_gives.mpr rfl⟩
  order := by
    rintro xs _ ⟨v, h, rfl⟩
    exact quick_sound h
  numbers xs ys h := by
    rw [quick_gives.mp h]
    exact qs_perm xs

theorem agree (h₁ : Gives sort xs ys) (h₂ : Gives quick xs zs) : ys = zs :=
  same_answers sort_sorts quick_sorts h₁ h₂

/-! ## What it costs -/

def rising (n : Nat) : List Int := (List.range n).map Int.ofNat
def falling (n : Nat) : List Int := (rising n).reverse
/-- The numbers below `n`, for an `n` that 7 does not divide -/
def mixed (n : Nat) : List Int :=
  (List.range n).map fun i => Int.ofNat ((i * 7 + 3) % n)

def steps (f : OnLists) (l : List (List Int)) : List Nat :=
  l.map fun xs => (runOn f xs 10000000).2

def costs (shape : Nat → List Int) : IO Unit := do
  let l := [10, 20, 40, 80].map shape
  IO.println s!"sort: {steps sort l}"
  IO.println s!"quick: {steps quick l}"

/-- info: [3, 0, 7, 4, 1, 8, 5, 2, 9, 6] -/
#guard_msgs in
#eval mixed 10

/--
info: sort: [646, 1286, 2566, 5126]
quick: [2835, 9750, 35880, 137340]
-/
#guard_msgs in
#eval costs rising

/--
info: sort: [2050, 7480, 28540, 111460]
quick: [4275, 15830, 60840, 238460]
-/
#guard_msgs in
#eval costs falling

/--
info: sort: [1142, 4332, 14112, 49992]
quick: [2043, 5556, 13340, 36108]
-/
#guard_msgs in
#eval costs mixed

/-! ## In a file -/

/--
info: insert: accepted
sort: accepted
-/
#guard_msgs in
#eval verdicts (include_str "programs/sorting.lark")

/--
info: nothing: accepted
forever: accepted
add: accepted
once: accepted
copy: accepted
level: accepted
-/
#guard_msgs in
#eval verdicts (include_str "programs/others.lark")

/--
info: insert: accepted
sort: accepted
nothing: rejected, a condition cannot be shown
same: accepted
-/
#guard_msgs in
#eval verdicts (include_str "programs/lengths.lark")

/--
info: copy: accepted
level: accepted
-/
#guard_msgs in
#eval verdicts (include_str "programs/levels.lark")

/-- info: 'Book.Sorted.sort_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sort_sorts

end Book.Sorted
