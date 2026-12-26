import Book.Receipts

/-! Answers to the exercises of chapter 20. -/

namespace Book.Receipts
open Book.Proofs Claim

/-! ## The strictest checker -/

def strictest (known : List Claim) (_ : Term) : Option (Shown known) :=
  none

theorem infer_same (t : Term) (known : List Claim) :
    (infer known t).map (·.val) = t.proves known := by
  induction t generalizing known with
  | var n =>
    simp only [infer, Term.proves]
    split <;> simp_all
  | fn a t h =>
    simp only [infer, Term.proves, ← h]
    cases infer (a :: known) t <;> rfl
  | call f x hf hx =>
    simp only [infer, Term.proves, ← hf, ← hx]
    rcases infer known f with _ | ⟨_ | _ | _ | _ | _, _⟩ <;>
    rcases infer known x with _ | ⟨c, _⟩ <;> try rfl
    rename_i a b _ _
    by_cases e : c = a <;> simp [e, Ne.symm]
  | pair s t hs ht =>
    simp only [infer, Term.proves, ← hs, ← ht]
    cases infer known s <;> cases infer known t <;> rfl
  | first t h | second t h | absurd t a h =>
    simp only [infer, Term.proves, ← h]
    rcases infer known t with _ | ⟨_ | _ | _ | _ | _, _⟩ <;> rfl
  | left t b h | right a t h =>
    simp only [infer, Term.proves, ← h]
    cases infer known t <;> rfl
  | cases t l r ht hl hr =>
    simp only [infer, Term.proves, ← ht, ← hl, ← hr]
    rcases infer known t with _ | ⟨_ | _ | _ | _ | _, _⟩ <;> try rfl
    rename_i a b _
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
    generalize infer (a :: known) l = x
    generalize infer (b :: known) r = y
    rcases x with _ | ⟨c, _⟩ <;> rcases y with _ | ⟨d, _⟩ <;> simp
    by_cases e : d = c <;> simp [e, Ne.symm]

/-! ## The right claim -/

def expects (known : List Claim) (t : Term) (a : Claim) :
    Option (PLift (Follows known a)) := do
  let ⟨b, h⟩ ← infer known t
  if same : b = a then return ⟨same ▸ h⟩ else none

/-- info: true -/
#guard_msgs in
#eval (expects [] both_turn (implies (both a b) (both b a))).isSome

/-- info: false -/
#guard_msgs in
#eval (expects [] both_turn (implies a b)).isSome

/-! ## A better comparison -/

namespace Sum

def plus' : (s t : Sum) → {u // Same (add s t) u}
  | s, zero => ⟨s, fun _ => rfl⟩
  | zero, t => ⟨t, fun row => by simp [value]⟩
  | succ s, t =>
    let ⟨u, h⟩ := plus' s t
    ⟨succ u, fun row => by have := h row; simp only [value] at *; omega⟩
  | s, t => ⟨add s t, fun _ => rfl⟩

def compute' : (t : Sum) → {u // Same t u}
  | var n => ⟨var n, fun _ => rfl⟩
  | zero => ⟨zero, fun _ => rfl⟩
  | succ t =>
    let ⟨u, h⟩ := compute' t
    ⟨succ u, fun row => by simp [value, h row]⟩
  | add s t =>
    let ⟨s', hs⟩ := compute' s
    let ⟨t', ht⟩ := compute' t
    let ⟨u, h⟩ := plus' s' t'
    ⟨u, fun row => by simp [← h row, value, hs row, ht row]⟩

/-- info: true -/
#guard_msgs in
#eval (add x zero).compute'.val = x.compute'.val

/-- info: false -/
#guard_msgs in
#eval (add x two).compute'.val = (add two x).compute'.val

end Sum

/-! ## A better searcher -/

abbrev no (a : Claim) := implies a never

mutual

def search' : (n : Nat) → List Claim → (goal : Claim) → Option Term
  | 0, _, _ => none
  | n + 1, known, implies a b =>
    (search' n (a :: known) b).map (.fn a)
  | n + 1, known, both a b => do
    return .pair (← search' n known a) (← search' n known b)
  | n + 1, known, goal =>
    known.zipIdx.findSome? (fun (k, i) => reach' n known goal (.var i) k)
    <|> match goal with
      | either a b =>
        (search' n known a).map (.left · b) <|>
        (search' n known b).map (.right a ·)
      | _ => none

def reach' : (n : Nat) → List Claim → (goal : Claim) → Term → Claim →
    Option Term
  | 0, _, _, _, _ => none
  | n + 1, known, goal, t, k =>
    if k = goal then some t else
    match k with
    | implies a b => do
      let x ← search' n known a
      reach' n known goal (.call t x) b
    | both a b =>
      reach' n known goal (.first t) a <|>
      reach' n known goal (.second t) b
    | either a b => do
      let l ← search' n (a :: known) goal
      let r ← search' n (b :: known) goal
      return .cases t l r
    | never => some (.absurd t goal)
    | _ => none

end

/-- info: fn x0 => cases x0 of x1 => right(x1) | left(x1) -/
#guard_msgs in
#eval ask (search' 6 []) (implies (either a b) (either b a))

/-- info: fn x0 => absurd(second(x0)(first(x0))) -/
#guard_msgs in
#eval ask (search' 10 []) (implies (both a (no a)) b)

/-- info: nothing found -/
#guard_msgs in
#eval ask (search' 10 []) (implies (implies a b) (implies b a))

/-- info: fn x0 => x0(right(fn x1 => x0(left(x1)))) -/
#guard_msgs in
#eval ask (search' 10 []) (no (no (either a (no a))))

/-! ## In the language of proofs -/

/--
info: either_way: rejected
  line 6: the two sides differ:
      cons x (append ys xs)
      append ys (cons x xs)
same_length: accepted
-/
#guard_msgs in
#eval written (include_str "programs/lengths.prove")

end Book.Receipts
