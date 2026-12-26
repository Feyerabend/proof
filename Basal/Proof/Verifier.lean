import Basal.Proof.Compile
import Enkel.Proof.Verifier

/-!
# When the verifier accepts the code of a basal program

A program can jump anywhere, and that is more than the verifier allows. It wants every instruction to
belong to one function. The main program is a function, and so is every label that a `GOSUB` calls. If
the main program runs into a subroutine, the same code belongs to two functions, and the verifier refuses.
The same goes for a `RETURN` in the main program.

So there is a rule for the programs, and it can be computed. `who l` is the function that label `l` belongs
to. The rule follows the program from the beginning to the end, and knows at every place which function it
is in, or that the program never gets there. `Program.who` finds a `who` by going through the program until
nothing new is found. The proofs do not depend on how it was found, only on the rule.

* `compile_verified`: the verifier accepts the code of every program that makes sense and follows the rule.
* `basal_forward`, `basal_backward`: so the machine without checks does what the program does.

A program that breaks the rule still runs on the machine with checks, and `compile_forward` and
`compile_backward` hold for it.
-/

namespace Proof.Basal
open Std Grow
open Enkel (Exp Rel BinOp Has Full Marks Row Good Fine Mark fine_push fine_zero good_call good_jz good_jmp good_ret
  good_halt good_load none_fine marks_verified)

/-! ## The rule -/

/-- One way to come to a place, `x`, agrees with what is known about the place, `y`. -/
def meets (x y : Option Nat) : Bool := x.isNone || x == y

section
variable (who : Nat → Option Nat)

/-- The function that the program is in after `s`, if it is in `f` before. `none` is for a place that the
program never gets to. -/
def Stmt.after (f : Option Nat) : Stmt → Option Nat
  | label l => who l
  | seq s t => t.after (s.after f)
  | when _ s => f.or (s.after f)
  | ite _ s t => (s.after f).or (t.after f)
  | loop _ s => f.or (s.after none)
  | goto _ | ret | stop => none
  | _ => f

/-- Every place belongs to one function, and `RETURN` is not in the main program. -/
def Stmt.sound (pos : Nat → Nat) (f : Option Nat) : Stmt → Bool
  | label l | goto l => meets f (who l)
  | gosub l => f.isNone || who l == some (pos l)
  | seq s t => s.sound pos f && t.sound pos (s.after who f)
  | when _ s =>
    s.sound pos f && meets (s.after who f) (f.or (s.after who f))
  | ite _ s t => s.sound pos f && t.sound pos f &&
    meets (t.after who f) ((s.after who f).or (t.after who f))
  | loop _ s =>
    let h := f.or (s.after who none)
    s.sound pos h && meets (s.after who h) h
  | ret => f != some 0
  | _ => true

end

/-- How many values the code has on the stack at most. -/
def Stmt.need : Stmt → Nat
  | skip | label _ | goto _ | gosub _ | ret | stop | text _ => 1
  | set _ e => e.need + 1
  | print e | put e => e.need
  | seq s t => max s.need t.need
  | when c s | loop c s => max c.need s.need
  | ite c s t => max c.need (max s.need t.need)

/-- Goes through `s` once, and adds the labels whose function can be seen. -/
def Stmt.learn (pos : Nat → Nat) (f : Option Nat) (m : HashMap Nat Nat) : Stmt → HashMap Nat Nat × Option Nat
  | label l =>
    let m := match f with
      | some r => m.insertIfNew l r
      | none => m
    (m, m[l]?)
  | goto l => (match f with
      | some r => m.insertIfNew l r
      | none => m, none)
  | gosub l => (if f.isSome then m.insertIfNew l (pos l) else m, f)
  | seq s t =>
    let (m, g) := s.learn pos f m
    t.learn pos g m
  | when _ s =>
    let (m, g) := s.learn pos f m
    (m, f.or g)
  | ite _ s t =>
    let (m, g) := s.learn pos f m
    let (m, h) := t.learn pos f m
    (m, g.or h)
  | loop _ s =>
    let (m, g) := s.learn pos f m
    match f, g with
    | none, some r => ((s.learn pos (some r) m).1, some r)
    | _, _ => (m, f.or g)
  | ret | stop => (m, none)
  | _ => (m, f)

/-- Goes through the program until nothing new is found. -/
def Program.learn (p : Program) : Nat → HashMap Nat Nat → HashMap Nat Nat
  | 0, m => m
  | n + 1, m =>
    let m' := (p.body.learn p.pos (some 0) m).1
    if m'.size = m.size then m else p.learn n m'

/-- The function that a label belongs to. -/
def Program.who (p : Program) : Nat → Option Nat :=
  let m := p.learn (p.body.size + 1) {}
  fun l => m[l]?

/-- The program follows the rule, and has room for its values. -/
def Program.Fits (p : Program) : Prop :=
  p.body.sound p.who p.pos (some 0) = true ∧ p.body.need ≤ limit

instance (p : Program) : Decidable p.Fits := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The marks beside the code -/

variable {who : Nat → Option Nat} {pos : Nat → Nat}

/-- The marks of `n` words in the function `f`. There are none if the program never gets there. -/
def alive (f : Option Nat) (n : Nat) (g : Nat → Marks) : Marks :=
  match f with
  | some r => g r
  | none => List.replicate n none

def testMarks (c : Exp) (f : Option Nat) : Marks := alive f (c.size + 2) fun r => c.marks r 0 ++ [some (1, r), none]
def jumpMarks (f : Option Nat) : Marks := alive f 2 fun r => [some (0, r), none]
def textMarks (r : Nat) (bs : List UInt8) : Marks := bs.flatMap fun _ => [some (0, r), none, some (1, r)]

/-- The stack is empty when the code begins and when it ends. -/
def Stmt.marks (who : Nat → Option Nat) (f : Option Nat) : Stmt → Marks
  | skip | label _ => []
  | set _ e => alive f (e.size + 3) fun r => [some (0, r), none] ++ e.marks r 1 ++ [some (2, r)]
  | print e => alive f (e.size + 1) fun r => e.marks r 0 ++ [some (1, r)]
  | put e => alive f (e.size + 4) fun r => e.marks r 0 ++ [some (1, r), none, none, some (1, r)]
  | text bs => alive f (3 * bs.length) fun r => textMarks r bs
  | seq s t => s.marks who f ++ t.marks who (s.after who f)
  | when c s => testMarks c f ++ s.marks who f
  | ite c s t => testMarks c f ++ s.marks who f ++ jumpMarks (s.after who f) ++ t.marks who f
  | loop c s =>
    let h := f.or (s.after who none)
    testMarks c h ++ s.marks who h ++ jumpMarks (s.after who h)
  | goto _ => jumpMarks f
  | gosub _ => alive f 4 fun r => [some (0, r), none, none, some (1, r)]
  | ret => alive f 3 fun r => [some (0, r), none, some (1, r)]
  | stop => alive f 1 fun r => [some (0, r)]

def putMarks (f : Nat) : Marks :=
  [some (1, f), none, some (2, f), none, some (3, f), some (2, f), none,
    some (1, f), none, some (2, f), some (1, f), none, some (2, f), none,
    some (1, f), none, some (2, f), none, some (3, f),
    some (2, f), none, none, some (2, f)]

def digitsMarks (f : Nat) : Marks :=
  [some (1, f), none, some (2, f), none, some (3, f), some (2, f), none,
    some (1, f), none, some (2, f), none, some (3, f), some (2, f), none, none, some (2, f),
    some (1, f), none, some (2, f), none, some (3, f), none, some (4, f), none, some (5, f), some (4, f),
    some (3, f), some (2, f), some (1, f), none, some (2, f)]

def Program.marks (p : Program) (who : Nat → Option Nat) : Marks :=
  p.body.marks who (some 0) ++ alive (p.body.after who (some 0)) 1 (fun r => [some (0, r)]) ++
    if p.body.puts then putMarks p.lib ++ digitsMarks (p.lib + 23) else []

/-! ## They stand where the instructions begin -/

theorem Row.dead (h : Row is ms) : Row is (List.replicate is.length none) := by
  induction h with
  | nil => exact .nil
  | zero o h _ ih => exact .zero o h ih
  | one o h _ ih => exact .one o h ih
  | two o h _ ih => exact .two o h ih

theorem Row.alive (h : ∀ r, Row is (g r)) (e : is.length = n) : Row is (alive f n g) := by
  cases f with
  | some r => exact h r
  | none => exact e ▸ Row.dead (h 0)

theorem test_row (c : Exp) : Row (c.code ++ [Op.jz.code, a]) (testMarks c f) :=
  Row.alive (fun _ => c.row.append (.one _ rfl .nil)) (by simp)

theorem jump_row : Row [Op.jmp.code, a] (jumpMarks f) := Row.alive (fun _ => .one _ rfl .nil) rfl

theorem text_row (bs : List UInt8) :
    Row (bs.flatMap fun b => [Op.push.code, (b.toNat : Int), Op.emit.code]) (textMarks r bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact .one .push rfl (.zero .emit rfl ih)

theorem Stmt.row (s : Stmt) : Row (s.code pos lib i) (s.marks who f) := by
  induction s generalizing i f with
  | skip | label => exact .nil
  | set _ e =>
    exact Row.alive (fun _ => ((Row.one _ rfl .nil).append e.row).append (.zero _ rfl .nil)) (by simp [size])
  | print e => exact Row.alive (fun _ => e.row.append (.zero _ rfl .nil)) (by simp [size])
  | put e => exact Row.alive (fun _ => e.row.append (.two _ rfl (.zero _ rfl .nil))) (by simp [size])
  | text bs => exact Row.alive (fun _ => text_row bs) (length_text bs)
  | seq _ _ ihs iht => exact ihs.append iht
  | when c _ ihs => exact (test_row c).append ihs
  | ite c _ _ ihs iht => exact (((test_row c).append ihs).append jump_row).append iht
  | loop c _ ihs => exact ((test_row c).append ihs).append jump_row
  | goto => exact jump_row
  | gosub => exact Row.alive (fun _ => .two _ rfl (.zero _ rfl .nil)) rfl
  | ret => exact Row.alive (fun _ => .one _ rfl (.zero _ rfl .nil)) rfl
  | stop => exact Row.alive (fun _ => .zero _ rfl .nil) rfl

theorem put_row : Row (putCode i) (putMarks f) :=
  .one .load rfl (.one .push rfl (.zero .lt rfl (.one .jz rfl (.one .push rfl (.zero .emit rfl (.one .load rfl
    (.one .jmp rfl (.one .push rfl (.one .load rfl (.zero .sub rfl (.two .call rfl (.zero .ret rfl .nil))))))))))))

theorem digits_row : Row (digitsCode i) (digitsMarks f) :=
  .one .load rfl (.one .push rfl (.zero .lt rfl (.one .jz rfl (.one .load rfl (.one .push rfl (.zero .div rfl
    (.two .call rfl (.zero .drop rfl (.one .push rfl (.one .push rfl (.one .load rfl (.one .push rfl (.zero .mod rfl
    (.zero .sub rfl (.zero .add rfl (.zero .emit rfl (.one .push rfl (.zero .ret rfl .nil))))))))))))))))))

theorem Program.row (p : Program) : Row p.compile.toList (p.marks who) := by
  refine (p.body.row.append (Row.alive (fun _ => .zero _ rfl .nil) rfl)).append ?_
  split
  · exact put_row.append digits_row
  · exact .nil

@[simp] theorem length_testMarks (c : Exp) : (testMarks c f).length = c.size + 2 := by
  simpa using (test_row (a := 0) (f := f) c).length
@[simp] theorem length_jumpMarks : (jumpMarks f).length = 2 := (jump_row (a := 0)).length
@[simp] theorem Stmt.length_marks (s : Stmt) : (s.marks who f).length = s.size := by
  simp [(s.row (pos := id) (lib := 0) (i := 0)).length]

/-! ## Every place fits its marks -/

section
variable {code : Array Int} {ms : Marks} {i j n : Nat} {f : Option Nat}

theorem _root_.Proof.Enkel.Fine.at (h : Fine code ms i n) (e : i = j) : Fine code ms j n := e ▸ h

variable (ms) in
/-- If the program gets to `i`, an instruction begins there, in the function `f`, and the stack is empty. -/
def Live (i : Nat) (f : Option Nat) : Prop := ∀ r, f = some r → Mark ms i 0 r

theorem Live.to (h : Live ms i f) (e : i = j) : Live ms j f := e ▸ h

theorem Live.meets (h : Live ms i g) (e : meets f g = true) : Live ms i f := by
  rintro r rfl
  simp only [Basal.meets, Option.isNone_some, Bool.false_or, beq_iff_eq] at e
  exact h r e.symm

theorem Live.or (h : Live ms i (f.or g)) : Live ms i f := by
  rintro r rfl
  exact h r rfl

theorem dead_fine (h : Has ms i (List.replicate n none)) : Fine code ms i n := by
  intro k h1 h2 d fn h3
  have := h (k - i) none (by simp [List.getElem?_replicate]; omega)
  rw [show i + (k - i) = k by omega, h3] at this
  cases this

/-- It is enough to look at the places that the program gets to. -/
theorem alive_fine (hm : Has ms i (alive f n g)) (h : ∀ r, f = some r → Has ms i (g r) → Fine code ms i n) :
    Fine code ms i n := by
  cases f with
  | some r => exact h r rfl hm
  | none => exact dead_fine hm

theorem test_live (c : Exp) (h : Has ms i (testMarks c f ++ ns)) : Live ms i f := by
  rintro r rfl
  exact c.mark h.left.left

theorem jump_live (h : Has ms i (jumpMarks f ++ ns)) : Live ms i f := by
  rintro r rfl
  exact h.left.head

theorem test_fine {c : Exp} {t : Nat} (hl : ms.length = code.size) (hk : plain c) (hr : c.need ≤ limit)
    (h : Has code.toList i (c.code ++ ([Op.jz.code, (t : Int)] ++ is))) (hm : Has ms i (testMarks c f ++ ns))
    (hn : Live ms (i + c.size + 2) f) (ht : Live ms t f) : Fine code ms i (c.size + 2) := by
  refine alive_fine hm.left fun r e hm => ?_
  have h1 := h.right (n := c.size) (by simp)
  have m1 := hm.right (n := c.size) (by simp)
  exact (c.fine hl (plain_ok hk) (Nat.le_refl _) (by omega) h.left hm.left m1.head).append
    ((good_jz hl h1.at h1.at' m1.head (hn r e) (ht r e) (Nat.zero_le _)).fine.append (none_fine m1.tail.head))

theorem jump_fine {t : Nat} (hl : ms.length = code.size) (h : Has code.toList i ([Op.jmp.code, (t : Int)] ++ is))
    (hm : Has ms i (jumpMarks f ++ ns)) (ht : Live ms t f) : Fine code ms i 2 :=
  alive_fine hm.left fun r e hm =>
    (good_jmp hl h.at h.at' hm.head (ht r e) (Nat.zero_le _)).fine.append (none_fine hm.tail.head)

/-- The marks of a statement begin with the function that it begins in. -/
theorem Stmt.live (s : Stmt) (hs : s.sound who pos f = true) (h : Has ms i (s.marks who f))
    (hn : Live ms (i + s.size) (s.after who f)) : Live ms i f := by
  induction s generalizing i f with
  | skip => exact hn
  | label => exact Live.meets hn hs
  | set => rintro r rfl; exact h.head
  | print e | put e => rintro r rfl; exact e.mark h.left
  | text bs =>
    cases bs with
    | nil => exact hn
    | cons => rintro r rfl; exact h.head
  | seq s t ihs iht =>
    simp only [sound, Bool.and_eq_true] at hs
    exact ihs hs.1 h.left (iht hs.2 (h.right (by simp)) (hn.to (by simp only [size]; omega)))
  | when c => exact test_live c h
  | ite c => simp only [marks, List.append_assoc] at h; exact test_live c h
  | loop c => simp only [marks, List.append_assoc] at h; exact (test_live c h).or
  | goto => rintro r rfl; exact h.head
  | gosub | ret | stop => rintro r rfl; exact h.head

/-- So do the marks after a label. -/
theorem Stmt.live_label (s : Stmt) (hs : s.sound who pos f = true) (h : Has ms i (s.marks who f))
    (hn : Live ms (i + s.size) (s.after who f)) (hj : s.pos l i = some j) : Live ms j (who l) := by
  induction s generalizing i f with
  | label l' =>
    simp only [Stmt.pos] at hj
    split at hj
    · next e => cases hj; exact e ▸ hn
    · cases hj
  | seq s t ihs iht =>
    simp only [sound, Bool.and_eq_true] at hs
    have m1 := h.right (n := s.size) (by simp)
    have hn := hn.to (j := i + s.size + t.size) (by simp only [size]; omega)
    simp only [Stmt.pos] at hj
    split at hj
    · next e => cases hj; exact ihs hs.1 h.left (t.live hs.2 m1 hn) e
    · exact iht hs.2 m1 hn hj
  | when c s ihs =>
    simp only [sound, Bool.and_eq_true] at hs
    exact ihs hs.1 (h.right (n := c.size + 2) (by simp))
      ((hn.to (by simp only [size]; omega)).meets hs.2) hj
  | loop c s ihs =>
    simp only [sound, Bool.and_eq_true] at hs
    simp only [marks, List.append_assoc] at h
    have m1 := h.right (n := c.size + 2) (by simp)
    exact ihs hs.1 m1.left (jump_live (ns := []) (by simpa using m1.right (n := s.size) (by simp))) hj
  | ite c s t ihs iht =>
    simp only [sound, Bool.and_eq_true] at hs
    simp only [marks, List.append_assoc] at h
    have m1 := h.right (n := c.size + 2) (by simp)
    have m2 := m1.right (n := s.size) (by simp)
    simp only [Stmt.pos] at hj
    split at hj
    · next e => cases hj; exact ihs hs.1.1 m1.left (jump_live m2) e
    · exact iht hs.1.2 (m2.right (n := 2) (by simp)) ((hn.to (by simp only [size]; omega)).meets hs.2) hj
  | _ => cases hj

theorem text_fine (hl : ms.length = code.size) (bs : List UInt8)
    (h : Has code.toList i (bs.flatMap fun b => [Op.push.code, (b.toNat : Int), Op.emit.code]))
    (hm : Has ms i (textMarks r bs)) (hn : Mark ms (i + 3 * bs.length) 0 r) : Fine code ms i (3 * bs.length) := by
  induction bs generalizing i with
  | nil => exact .zero
  | cons b bs ih =>
    have h' : Has code.toList (i + 3) (bs.flatMap fun b => [Op.push.code, (b.toNat : Int), Op.emit.code]) := h.tail.tail.tail
    have m' : Has ms (i + 3) (textMarks r bs) := hm.tail.tail.tail
    have hn := hn.to (j := i + 3 + 3 * bs.length) (by simp; omega)
    have next : Mark ms (i + 3) 0 r := by
      cases bs with
      | nil => exact hn
      | cons => exact m'.head
    exact (((fine_push hl h hm hm.tail.tail.head (by decide)).append
      (fine_zero .emit hl h.tail.tail hm.tail.tail next (by decide) (by decide))).append (ih h' m' hn)).to (by simp; omega)

theorem Stmt.fits {p : Program} (s : Stmt) (hl : ms.length = code.size)
    (hp : ∀ l, p.has l → Live ms (p.pos l) (who l)) (hb : s.puts → Mark ms lib 1 lib)
    (hk : s.ok p = true) (hs : s.sound who p.pos f = true) (hr : s.need ≤ limit)
    (h : Has code.toList i (s.code p.pos lib i)) (hm : Has ms i (s.marks who f))
    (hn : Live ms (i + s.size) (s.after who f)) : Fine code ms i s.size := by
  induction s generalizing i f with
  | skip | label => exact .zero
  | set a e =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [need] at hr
    simp only [Stmt.code, List.append_assoc] at h
    refine alive_fine hm fun r e' hm => ?_
    simp only [List.append_assoc] at hm
    have h1 := h.right (n := 2) rfl
    have m1 := hm.right (n := 2) rfl
    have h2 := h1.right (n := e.size) (by simp)
    have m2 := m1.right (n := e.size) (by simp)
    exact ((fine_push hl h hm (e.mark m1.left) (by omega)).append
      ((e.fine hl (plain_ok hk.2) (Nat.zero_le _) (by omega) h1.left m1.left m2.head).append
      (fine_zero .storem hl h2 m2 ((hn r e').to (by simp only [size]; omega)) (by simp [Op.takes]) (by omega)))).to
        (by simp only [size]; omega)
  | print e =>
    refine alive_fine hm fun r e' hm => ?_
    have h1 := h.right (n := e.size) (by simp)
    have m1 := hm.right (n := e.size) (by simp)
    exact (e.fine hl (plain_ok hk) (Nat.le_refl _) (by simpa [need] using hr) h.left hm.left m1.head).append
      (fine_zero .print hl h1 m1 (hn r e') (by decide) (by decide))
  | put e =>
    refine alive_fine hm fun r e' hm => ?_
    have h1 := h.right (n := e.size) (by simp)
    have m1 := hm.right (n := e.size) (by simp)
    exact (e.fine hl (plain_ok hk) (Nat.le_refl _) (by simpa [need] using hr) h.left hm.left m1.head).append
      (((good_call (d := 0) (k := 1) hl h1.at h1.at' h1.tail.tail.at m1.head m1.tail.tail.tail.head (hb rfl)).fine.append
        ((none_fine m1.tail.head).append (none_fine m1.tail.tail.head))).append
      (fine_zero .drop hl h1.tail.tail.tail m1.tail.tail.tail (hn r e') (by decide) (by decide)))
  | text bs => exact alive_fine hm fun r e' hm => text_fine hl bs h hm (hn r e')
  | seq s t ihs iht =>
    simp only [Stmt.ok, sound, Bool.and_eq_true] at hk hs
    simp only [need] at hr
    simp only [puts, Bool.or_eq_true] at hb
    have m1 := hm.right (n := s.size) (by simp)
    have hn := hn.to (j := i + s.size + t.size) (by simp only [size]; omega)
    exact (ihs (hb ∘ .inl) hk.1 hs.1 (by omega) h.left hm.left (t.live hs.2 m1 hn)).append
      (iht (hb ∘ .inr) hk.2 hs.2 (by omega) (h.right (by simp)) m1 hn)
  | when c s ihs =>
    simp only [Stmt.ok, sound, Bool.and_eq_true] at hk hs
    simp only [need] at hr
    simp only [Stmt.code, List.append_assoc] at h
    have h2 := (h.right (n := c.size) (by simp)).right (n := 2) rfl
    have m2 : Has ms (i + c.size + 2) _ := hm.right (n := c.size + 2) (by simp)
    have hn := hn.to (j := i + c.size + 2 + s.size) (by simp only [size]; omega)
    have hn' := hn.meets hs.2
    exact (test_fine hl hk.1 (by omega) h hm (s.live hs.1 m2 hn') hn.or).append
      (ihs hb hk.2 hs.1 (by omega) h2 m2 hn')
  | ite c s t ihs iht =>
    simp only [Stmt.ok, sound, Bool.and_eq_true] at hk hs
    simp only [need] at hr
    simp only [puts, Bool.or_eq_true] at hb
    simp only [Stmt.code, marks, List.append_assoc] at h hm
    have h2 := (h.right (n := c.size) (by simp)).right (n := 2) rfl
    have m2 : Has ms (i + c.size + 2) _ := hm.right (n := c.size + 2) (by simp)
    have h3 := h2.right (n := s.size) (by simp)
    have m3 := m2.right (n := s.size) (by simp)
    have h4 := h3.right (n := 2) rfl
    have m4 := m3.right (n := 2) (by simp)
    have hn := hn.to (j := i + c.size + 2 + s.size + 2 + t.size) (by simp only [size]; omega)
    have hn' := hn.meets hs.2
    exact ((test_fine hl hk.1.1 (by omega) h hm (s.live hs.1.1 m2.left (jump_live m3)) (t.live hs.1.2 m4 hn')).append
      ((ihs (hb ∘ .inl) hk.1.2 hs.1.1 (by omega) h2.left m2.left (jump_live m3)).append
      ((jump_fine hl h3 m3 hn.or).append (iht (hb ∘ .inr) hk.2 hs.1.2 (by omega) h4 m4 hn')))).to
        (by simp only [size]; omega)
  | loop c s ihs =>
    simp only [Stmt.ok, sound, Bool.and_eq_true] at hk hs
    simp only [need] at hr
    simp only [Stmt.code, marks, List.append_assoc] at h hm
    have h2 := (h.right (n := c.size) (by simp)).right (n := 2) rfl
    have m2 : Has ms (i + c.size + 2) _ := hm.right (n := c.size + 2) (by simp)
    have h3 := h2.right (n := s.size) (by simp)
    have m3 := m2.right (n := s.size) (by simp)
    have hn := hn.to (j := i + c.size + 2 + s.size + 2) (by simp only [size]; omega)
    have hj := jump_live (ns := []) (by simpa using m3)
    exact ((test_fine hl hk.1 (by omega) h hm (s.live hs.1 m2.left hj) hn).append
      ((ihs hb hk.2 hs.1 (by omega) h2.left m2.left hj).append
      (jump_fine (is := []) (ns := []) hl (by simpa using h3) (by simpa using m3) ((test_live c hm).meets hs.2)))).to
        (by simp only [size]; omega)
  | goto l => exact jump_fine (is := []) (ns := []) hl h (by simpa [marks] using hm) ((hp l hk).meets hs)
  | gosub l =>
    refine alive_fine hm fun r e' hm => ?_
    subst e'
    simp only [sound, Option.isNone_some, Bool.false_or, beq_iff_eq] at hs
    exact ((good_call (d := 0) (k := 0) hl h.at h.at' h.tail.tail.at hm.head hm.tail.tail.tail.head (hp l hk _ hs)).fine.append
        ((none_fine hm.tail.head).append (none_fine hm.tail.tail.head))).append
      (fine_zero .drop hl h.tail.tail.tail hm.tail.tail.tail (hn r rfl) (by decide) (by decide))
  | ret =>
    refine alive_fine hm fun r e' hm => ?_
    subst e'
    simp only [sound, bne_iff_ne, ne_eq, Option.some.injEq] at hs
    exact (fine_push hl h hm hm.tail.tail.head (by decide)).append
      (good_ret h.tail.tail.at hm.tail.tail.head hs (by decide)).fine
  | stop => exact alive_fine hm fun r _ hm => (good_halt h.at hm.head (Nat.zero_le _)).fine

/-! ## The code that writes a number -/

theorem good_first (hl : ms.length = code.size) (h : Has code.toList i (Op.load.code :: 0 :: is))
    (hm : Has ms i (some (d, r) :: none :: ns)) (hn : Mark ms (i + 2) (d + 1) r) (hd : 0 < d) (hr : d + 1 ≤ limit) :
    Fine code ms i 2 :=
  (good_load (k := 0) hl h.at h.at' hm.head hn hd hr).fine.append (none_fine hm.tail.head)

theorem put_fine (hl : ms.length = code.size) (hi : i ≠ 0) (h : Has code.toList i (putCode i))
    (hm : Has ms i (putMarks i)) (hd : Mark ms (i + 23) 1 (i + 23)) : Fine code ms i 23 := by
  have h2 := h.tail.tail
  have m2 := hm.tail.tail
  have h4 := h2.tail.tail
  have m4 := m2.tail.tail
  have h5 := h4.tail
  have m5 := m4.tail
  have h7 := h5.tail.tail
  have m7 := m5.tail.tail
  have h9 := h7.tail.tail
  have m9 := m7.tail.tail
  have h10 := h9.tail
  have m10 := m9.tail
  have h12 := h10.tail.tail
  have m12 := m10.tail.tail
  have h14 := h12.tail.tail
  have m14 := m12.tail.tail
  have h16 := h14.tail.tail
  have m16 := m14.tail.tail
  have h18 := h16.tail.tail
  have m18 := m16.tail.tail
  have h19 := h18.tail
  have m19 := m18.tail
  exact (good_first hl h hm m2.head (by decide) (by decide)).append
    ((fine_push hl h2 m2 m4.head (by decide)).append
    ((fine_zero .lt hl h4 m4 m5.head (by decide) (by decide)).append
    (((good_jz hl h5.at h5.at' m5.head m7.head m14.head (by decide)).fine.append (none_fine m5.tail.head)).append
    ((fine_push hl h7 m7 m9.head (by decide)).append
    ((fine_zero .emit hl h9 m9 m10.head (by decide) (by decide)).append
    ((good_first hl h10 m10 m12.head (by decide) (by decide)).append
    (((good_jmp hl h12.at h12.at' m12.head m19.head (by decide)).fine.append (none_fine m12.tail.head)).append
    ((fine_push hl h14 m14 m16.head (by decide)).append
    ((good_first hl h16 m16 m18.head (by decide) (by decide)).append
    ((fine_zero .sub hl h18 m18 m19.head (by decide) (by decide)).append
    (((good_call (d := 1) (k := 1) hl h19.at h19.at' h19.tail.tail.at m19.head m19.tail.tail.tail.head hd).fine.append
        ((none_fine m19.tail.head).append (none_fine m19.tail.tail.head))).append
    (good_ret h19.tail.tail.tail.at m19.tail.tail.tail.head hi (by decide)).fine)))))))))))

theorem digits_fine (hl : ms.length = code.size) (hi : i ≠ 0) (h : Has code.toList i (digitsCode i))
    (hm : Has ms i (digitsMarks i)) : Fine code ms i 31 := by
  have h2 := h.tail.tail
  have m2 := hm.tail.tail
  have h4 := h2.tail.tail
  have m4 := m2.tail.tail
  have h5 := h4.tail
  have m5 := m4.tail
  have h7 := h5.tail.tail
  have m7 := m5.tail.tail
  have h9 := h7.tail.tail
  have m9 := m7.tail.tail
  have h11 := h9.tail.tail
  have m11 := m9.tail.tail
  have h12 := h11.tail
  have m12 := m11.tail
  have h15 := h12.tail.tail.tail
  have m15 := m12.tail.tail.tail
  have h16 := h15.tail
  have m16 := m15.tail
  have h18 := h16.tail.tail
  have m18 := m16.tail.tail
  have h20 := h18.tail.tail
  have m20 := m18.tail.tail
  have h22 := h20.tail.tail
  have m22 := m20.tail.tail
  have h24 := h22.tail.tail
  have m24 := m22.tail.tail
  have h25 := h24.tail
  have m25 := m24.tail
  have h26 := h25.tail
  have m26 := m25.tail
  have h27 := h26.tail
  have m27 := m26.tail
  have h28 := h27.tail
  have m28 := m27.tail
  exact (good_first hl h hm m2.head (by decide) (by decide)).append
    ((fine_push hl h2 m2 m4.head (by decide)).append
    ((fine_zero .lt hl h4 m4 m5.head (by decide) (by decide)).append
    (((good_jz hl h5.at h5.at' m5.head m7.head m16.head (by decide)).fine.append (none_fine m5.tail.head)).append
    ((good_first hl h7 m7 m9.head (by decide) (by decide)).append
    ((fine_push hl h9 m9 m11.head (by decide)).append
    ((fine_zero .div hl h11 m11 m12.head (by decide) (by decide)).append
    (((good_call (d := 1) (k := 1) hl h12.at h12.at' h12.tail.tail.at m12.head m15.head hm.head).fine.append
        ((none_fine m12.tail.head).append (none_fine m12.tail.tail.head))).append
    ((fine_zero .drop hl h15 m15 m16.head (by decide) (by decide)).append
    ((fine_push hl h16 m16 m18.head (by decide)).append
    ((fine_push hl h18 m18 m20.head (by decide)).append
    ((good_first hl h20 m20 m22.head (by decide) (by decide)).append
    ((fine_push hl h22 m22 m24.head (by decide)).append
    ((fine_zero .mod hl h24 m24 m25.head (by decide) (by decide)).append
    ((fine_zero .sub hl h25 m25 m26.head (by decide) (by decide)).append
    ((fine_zero .add hl h26 m26 m27.head (by decide) (by decide)).append
    ((fine_zero .emit hl h27 m27 m28.head (by decide) (by decide)).append
    ((fine_push hl h28 m28 m28.tail.tail.head (by decide)).append
    (good_ret h28.tail.tail.at m28.tail.tail.head hi (by decide)).fine)))))))))))))))))
end

/-! ## The whole program -/

/-- A label that the program can jump to is in the code. -/
theorem pos_some {s : Stmt} (h : (s.find l k).isSome) : (s.pos l i).isSome := by
  induction s generalizing i k with
  | label => simp only [Stmt.find, Stmt.pos] at *; split <;> simp_all
  | seq s t ihs iht | ite _ s t ihs iht =>
    simp only [Stmt.find] at h
    simp only [Stmt.pos]
    split
    · rfl
    · next h' =>
      split at h
      · next h2 => cases (congrArg Option.isSome h').symm.trans (ihs (Option.isSome_iff_exists.2 ⟨_, h2⟩))
      · exact iht h
  | when _ _ ih | loop _ _ ih => exact ih h
  | _ => cases h

theorem Program.marks_body (p : Program) : Has (p.marks who) 0 (p.body.marks who (some 0) ++
    alive (p.body.after who (some 0)) 1 fun r => [some (0, r)]) := Has.left .all

theorem Program.marks_lib (p : Program) (h : p.body.puts) :
    Has (p.marks who) p.lib (putMarks p.lib ++ digitsMarks (p.lib + 23)) := by
  have := Has.all (l := p.marks who)
  have hl : (alive (p.body.after who (some 0)) 1 fun r => [some (0, r)]).length = 1 := by
    cases p.body.after who (some 0) <;> rfl
  simpa [h, lib] using Has.right (n := p.body.size + 1) this (by simp [hl])

theorem Program.last (p : Program) : Live (p.marks who) (0 + p.body.size) (p.body.after who (some 0)) := fun r e => by
  have := (p.marks_body (who := who)).right (n := p.body.size) (by simp)
  rw [e] at this
  exact this.head

theorem Program.good (p : Program) (ok : p.Ok) (hs : p.body.sound who p.pos (some 0) = true) (hr : p.body.need ≤ limit)
    (i : Nat) : Good p.compile (p.marks who) i := by
  have hl : (p.marks who).length = p.compile.size := by simpa using p.row.length
  have h := p.has_body
  have hm := p.marks_body (who := who)
  have hp : ∀ l, p.has l → Live (p.marks who) (p.pos l) (who l) := fun l h => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (pos_some (i := 0) h)
    have := p.body.live_label hs hm.left p.last hj
    simpa [Program.pos, hj] using this
  have body := (p.body.fits (lib := p.lib) hl hp (fun h => (p.marks_lib h).left.head) ok hs hr h.left hm.left p.last).append
    (alive_fine (hm.right (by simp)) fun r _ hm =>
      (good_halt (h.right (n := p.body.size) (by simp)).at hm.head (Nat.zero_le _)).fine)
  intro d fn hi
  have hi' := (List.getElem?_eq_some_iff.1 hi).1
  rw [p.row.length] at hi'
  by_cases hb : p.body.puts
  · have h2 := p.has_lib hb
    have m2 := p.marks_lib (who := who) hb
    have h3 := h2.right (n := 23) rfl
    have m3 := m2.right (n := 23) rfl
    have h0 : p.lib ≠ 0 := by simp [Program.lib]
    refine ((body.append ((put_fine hl h0 h2.left m2.left m3.head).at ?_)).append
      ((digits_fine hl (by omega) h3 m3).at ?_)) i (Nat.zero_le _) ?_ d fn hi
    · simp [Program.lib]
    · simp [Program.lib]
    · simp [Program.compile, hb, putCode, digitsCode] at hi'; omega
  · refine body i (Nat.zero_le _) ?_ d fn hi
    simp [Program.compile, hb] at hi'; omega

/-- The verifier accepts the code of every program that makes sense and follows the rule. -/
theorem compile_verified {p : Program} (ok : p.Ok) (fits : p.Fits) :
    ∃ t, verify p.compile = .ok t :=
  marks_verified p.row (p.good ok fits.1 fits.2) (p.body.live fits.1 p.marks_body.left p.last 0 rfl)

/-! ## The machine without checks -/

variable {p : Program} {room : Mem → Nat → Bool}

/-- What the program does, the machine without checks does too, unless it is full first. Then it has
printed the beginning of what the program prints. -/
theorem basal_forward (ok : p.Ok) (fits : p.Fits) {s : State p} (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room false) m ∧ (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) :=
  have ⟨_, hv⟩ := compile_verified ok fits
  unchecked_forward ok hv r

/-- What the machine without checks does, the program does too. The program comes to `s`, and `s'` is that
state or the next one. The machine has printed what the program had printed at `s`, and nothing that the
program has not printed at `s'`. If the machine has stopped, the program has stopped at `s` for the same
reason, and they have printed the same, unless the machine is full. -/
theorem basal_backward (ok : p.Ok) (fits : p.Fits) {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) :
    ∃ s s', Reach (start p) s ∧ (s' = s ∨ Language.Step s s') ∧
      s.conf.out <:+ m.mem.out ∧ m.mem.out <:+ s'.conf.out ∧
      (m.status = .running ∨ Alike s m ∨ Full m) :=
  have ⟨_, hv⟩ := compile_verified ok fits
  unchecked_backward ok hv r

end Proof.Basal
