import Book.Rewrites

/-!
# Answers to the exercises of chapter 18
-/

namespace Book.Rewrites

/-! ## The size of a list -/

/--
info: size_append: proved
size_reverse: proved
-/
#guard_msgs in
#eval theorems (include_str "programs/sizes.lark")

/-! ## What remains -/

/-- That every list is the same backwards. -/
def same_backwards : Theorem where
  name := "same_backwards"
  claim := ⟨.reverse xs, xs⟩
  proof := .induction 0 [] [.again [xs]]

/--
info: Nil:
  Nil
    = Nil
Cons:
  append(reverse(xs), Cons(h, Nil))
    = Cons(h, xs)
  append(xs, Cons(h, Nil))
    = Cons(h, xs)
-/
#guard_msgs in
#eval same_backwards.show []

theorem same_backwards_false : ¬ same_backwards.claim.True :=
  fun all => by cases all 0 fun _ => [1, 2]

/-! ## A condition too few -/

/-- `check` without the condition that the claim is plain. -/
def careless (known : Known) (c : Claim) : Script → Bool
  | .direct steps => closes known none steps c
  | .induction n ifNil ifCons =>
    closes known none ifNil (c.put n .nil) &&
    closes known (some (c, n)) ifCons (c.put n (.cons (.var n)))

/-- That it does not matter at which end an element is put. -/
def either_end : Theorem where
  name := "either_end"
  claim := ⟨.append xs (.cons .nil), .cons xs⟩
  proof := .induction 0 [] [.again [xs]]

/-- info: true -/
#guard_msgs in
#eval careless [] either_end.claim either_end.proof

/-- info: false -/
#guard_msgs in
#eval check [] either_end.claim either_end.proof

theorem either_end_false : ¬ either_end.claim.True :=
  fun all => by cases all 1 fun _ => [2]

/-! ## From right to left -/

def Claim.flip (c : Claim) : Claim := ⟨c.right, c.left⟩

theorem flip_right {c : Claim} (true : c.True) : c.flip.True :=
  fun h lists => (true h lists).symm

/-- The theorems, and the same theorems from right to left. -/
def bothWays (known : Known) : Known :=
  known ++ known.map fun (name, c) => ("<- " ++ name, c.flip)

theorem bothWays_right (all : ∀ k ∈ known, k.2.True) :
    ∀ k ∈ bothWays known, k.2.True := by
  intro k m
  rcases List.mem_append.1 m with m | m
  · exact all k m
  · obtain ⟨k, old, rfl⟩ := List.mem_map.1 m
    exact flip_right (all k old)

/-- Three lists, turned round one by one. -/
def three : Claim :=
  ⟨.append (.reverse zs) (.append (.reverse ys) (.reverse xs)),
   .reverse (.append (.append xs ys) zs)⟩

def backwards : Script :=
  .direct [.use "<- reverse_append" [xs, ys],
    .use "<- reverse_append" [.append xs ys, zs]]

/-- info: false -/
#guard_msgs in
#eval check (accepted four []) three backwards

/-- info: true -/
#guard_msgs in
#eval check (bothWays (accepted four [])) three backwards

theorem three_right : three.True :=
  check_right (bothWays_right (accepted_right four [] (by simp)))
    (p := backwards) (by decide)

/-! ## With an accumulator -/

/--
info: too_little: not proved
  line 26: compute: the sides are different
      onto(t, Cons(h, Nil))
      append(reverse(t), Cons(h, Nil))
append_assoc: proved
append_nil: proved
onto_append: proved
onto_reverse: proved
-/
#guard_msgs in
#eval theorems (include_str "programs/onto.lark")

end Book.Rewrites
