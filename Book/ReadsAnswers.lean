import Book.Reads

/-!
# Answers to the exercises of chapter 7
-/

namespace Book.Reads

open Book.Sums (Exp)

/-! ## By hand -/

theorem by_hand :
    Sum grouped (.add (.num 1) (.add (.num 2) (.num 3))) :=
  .add (u := [_]) (.one .num)
    (.group (u := [_, _, _]) (.add (u := [_]) (.one .num) .num))

/-! ## Two minus signs -/

/-- info: Except.ok "1" -/
#guard_msgs in
#eval reads "1--1"

/-- info: Except.ok "(1 - -1)" -/
#guard_msgs in
#eval reads "1 - -1"

/-- info: Except.ok "((0 - a) * b)" -/
#guard_msgs in
#eval reads "-a * b"

/-! ## No reader -/

theorem no_reader (f : List Tok → Option Exp) :
    ¬ ∀ ts a, f ts = some a ↔ Loose ts a := by
  intro right
  have first := (right _ _).2 two_ways.1
  have second := (right _ _).2 two_ways.2
  rw [first] at second
  cases second

/-! ## Out and in again -/

def write : Exp → List Tok
  | .num n => [.num n]
  | .add a b => .left :: ((write a ++ .plus :: write b) ++ [.right])

theorem write_part (a : Exp) : Part (write a) a := by
  induction a with
  | num n => exact .num
  | add a b left right => exact .group (.add (.one left) right)

theorem read_write (a : Exp) : read (write a) = some a :=
  read_complete (.one (write_part a))

/-! ## As many of each -/

mutual
theorem part_pairs : Part u a → u.count .left = u.count .right
  | .num => rfl
  | .group h => by simp [sum_pairs h]
theorem sum_pairs : Sum u a → u.count .left = u.count .right
  | .one h => part_pairs h
  | .add h h' => by simp [sum_pairs h, part_pairs h']
end

theorem read_pairs (h : read ts = some a) :
    ts.count .left = ts.count .right :=
  sum_pairs (read_sound h)

end Book.Reads
