import While.Check.Grammar

/-!
# The While reader follows the grammar

* `file_iff`: the reader gives the program `p` for a text exactly when the text is a way of writing
  `p` by the rules in `Grammar.lean`.
* `Text.unique`, `Program.unique`: a text consists of tokens in only one way, and tokens are a way of
  writing only one program.

The reader works with values that are a number or a condition. `Is A C` is the rule for such a value,
when `A` is the rule for a number and `C` for a condition.
-/

namespace Proof.While.Read.Grammar

open Proof.Reading

/-! ## The pieces: what is read is allowed -/

theorem no {f : Toks Tok → String} (h : Run (fun s => .error (f s) : R α) t r b) : False := h.no

theorem notFail (h : Run (fail s : R α) t r b) : False := no (f := fun _ => _) h

theorem Run.peek {f : Option Tok → R β} (h : Run (peek >>= f) t r b) : Run (f t.head?) t r b := by
  obtain ⟨s, s', h1, h2, h3⟩ := h
  refine ⟨s, s', h1, ?_, h3⟩
  subst h1
  cases s <;> exact h2

theorem Run.sym {f : Unit → R β} (h : Run (sym w >>= f) t r b) :
    ∃ t', t = .sym w :: t' ∧ Run (f ()) t' r b := by
  unfold Read.sym sym? at h
  replace h := h.bind
  obtain ⟨_, t1, h1, h⟩ := h
  replace h1 := h1.tryT
  rcases h1 with ⟨t', rfl, h1⟩ | ⟨-, h1⟩
  · obtain ⟨rfl, rfl⟩ := h1.ret; exact ⟨_, rfl, h⟩
  · exact (notFail h1).elim

theorem Run.key {f : Unit → R β} (h : Run (key w >>= f) t r b) :
    ∃ t', t = .word w :: t' ∧ Run (f ()) t' r b := by
  unfold Read.key key? at h
  replace h := h.bind
  obtain ⟨_, t1, h1, h⟩ := h
  replace h1 := h1.tryT
  rcases h1 with ⟨t', rfl, h1⟩ | ⟨-, h1⟩
  · obtain ⟨rfl, rfl⟩ := h1.ret; exact ⟨_, rfl, h⟩
  · exact (notFail h1).elim

theorem Run.number {f : Exp Name → R β} (h : Run (number l v >>= f) t r b) :
    ∃ a, v = .exp a ∧ Run (f a) t r b := by
  cases v with
  | exp a => exact ⟨a, rfl, h⟩
  | cond p => obtain ⟨_, _, h, -⟩ := h.bind; exact (no (f := fun _ => _) h).elim

theorem Run.truth {f : Cond Name → R β} (h : Run (truth l v >>= f) t r b) :
    ∃ p, v = .cond p ∧ Run (f p) t r b := by
  cases v with
  | cond p => exact ⟨p, rfl, h⟩
  | exp a => obtain ⟨_, _, h, -⟩ := h.bind; exact (no (f := fun _ => _) h).elim

theorem Run.oper {f : Option α → R β} (h : Run (oper ops >>= f) t r b) :
    (∃ s g t', t = .sym s :: t' ∧ (s, g) ∈ ops ∧ Run (f (some g)) t' r b) ∨ Run (f none) t r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  unfold Read.oper at h2
  split at h2
  · split at h2
    · next g hg =>
      cases h2; subst h1 h3
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 hg
      exact .inl ⟨_, _, _, rfl, by simp, h⟩
    · cases h2; subst h1 h3; exact .inr h
  · cases h2; subst h1 h3; exact .inr h

theorem Run.end (h : Run (p : R α) t r b) : Run (p >>= pure) t r b := by simpa using h

/-! ## What is read is allowed -/

def Is (A : List Tok → Exp Name → Prop) (C : List Tok → Cond Name → Prop) (u : List Tok) :
    Value → Prop
  | .exp a => A u a
  | .cond p => C u p

/-- The conditions that `atom` reads. -/
inductive Closed : List Tok → Cond Name → Prop
  | true : Closed [.word "true"] .tt
  | false : Closed [.word "false"] (.not .tt)
  | group : Condition u p → Closed (.sym "(" :: (u ++ [.sym ")"])) p

theorem Closed.test (h : Closed u p) : Test u p := by
  cases h with
  | true => exact .true
  | false => exact .false
  | group h => exact .group h

theorem atom_sound {V : R Value} (hV : Sound V (Is Number Condition)) :
    ∀ n, Sound (atom V n) (Is Factor Closed)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r v h
    unfold atom at h
    replace h := h.line
    obtain ⟨l, h⟩ := h
    replace h := Run.peek h
    split at h
    all_goals try exact (notFail h).elim
    all_goals next hd =>
      try (split at h; · exact (notFail h).elim)
      replace h := h.pop
      obtain ⟨a, t', rfl, h⟩ := h
      cases hd
      first
      | obtain ⟨rfl, rfl⟩ := h.ret
        first
        | exact ⟨[_], rfl, .num⟩
        | exact ⟨[_], rfl, .true⟩
        | exact ⟨[_], rfl, .false⟩
        | exact ⟨[_], rfl, .var (by simp_all)⟩
      | replace h := h.snd hV
        obtain ⟨v, u, t', rfl, hv, h⟩ := h
        replace h := Run.sym h
        obtain ⟨t', rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        refine ⟨.sym "(" :: (u ++ [.sym ")"]), by simp, ?_⟩
        cases v with
        | exp => exact .group hv
        | cond => exact .group hv
      | replace h := h.snd (atom_sound hV n)
        obtain ⟨v, u, t', rfl, hv, h⟩ := h
        replace h := Run.number h
        obtain ⟨a, rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_ :: u, rfl, .minus hv⟩

theorem leftGo_sound {P : R Value} (hP : Sound P (Is A C)) : ∀ n u v t r w,
    Is (Left A ops) C u v → Run (leftGo P ops l n v) t r w →
      ∃ u', t = u' ++ r ∧ Is (Left A ops) C (u ++ u') w
  | 0, _, _, _, _, _, _, h => h.notDeep.elim
  | n + 1, u, v, t, r, w, hu, h => by
    unfold leftGo at h
    replace h := Run.oper h
    rcases h with ⟨s, f, t', rfl, hm, h⟩ | h
    · replace h := Run.number h
      obtain ⟨a, rfl, h⟩ := h
      replace h := h.snd hP
      obtain ⟨v, u1, t', rfl, hv, h⟩ := h
      replace h := Run.number h
      obtain ⟨b, rfl, h⟩ := h
      replace h := leftGo_sound hP n (u ++ .sym s :: u1) (.exp (f a b)) _ _ _ (Left.op hu hm hv) h
      obtain ⟨u2, rfl, h⟩ := h
      exact ⟨.sym s :: (u1 ++ u2), by simp, by simpa using h⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, by simpa using hu⟩

theorem left_sound {P : R Value} (hP : Sound P (Is A C)) : Sound (left P ops n) (Is (Left A ops) C) := by
  intro t r w h
  unfold left at h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.snd hP
  obtain ⟨v, u, t', rfl, hv, h⟩ := h
  replace h := leftGo_sound (ops := ops) hP _ u v _ _ _
    (by cases v with | exp => exact .one hv | cond => exact hv) h
  obtain ⟨u', rfl, h⟩ := h
  exact ⟨u ++ u', by simp, h⟩

theorem comparison_sound {P : R Value} (hP : Sound P (Is Number Closed)) :
    ∀ n, Sound (comparison P n) (Is Number Test)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r w h
    unfold comparison key? at h
    replace h := h.line
    obtain ⟨l, h⟩ := h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (comparison_sound hP n)
      obtain ⟨v, u, t', rfl, hv, h⟩ := h
      replace h := Run.truth h
      obtain ⟨p, rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_ :: u, rfl, .not hv⟩
    · replace h := h.snd hP
      obtain ⟨v, u, t', rfl, hv, h⟩ := h
      replace h := Run.oper h
      rcases h with ⟨s, f, t', rfl, hm, h⟩ | h
      · replace h := Run.number h
        obtain ⟨a, rfl, h⟩ := h
        replace h := h.snd hP
        obtain ⟨v, u1, t', rfl, hv', h⟩ := h
        replace h := Run.number h
        obtain ⟨b, rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨u ++ .sym s :: u1, by simp, .compare hv hm hv'⟩
      · obtain ⟨rfl, rfl⟩ := h.ret
        refine ⟨u, rfl, ?_⟩
        cases v with
        | exp => exact hv
        | cond => exact Closed.test hv

theorem chain_sound {P : R Value} (hP : Sound P (Is A C)) :
    ∀ n, Sound (chain P w f n) (Is A (Chain C w f))
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r b h
    unfold chain key? at h
    replace h := h.line
    obtain ⟨l, h⟩ := h
    replace h := h.snd hP
    obtain ⟨v, u, t', rfl, hv, h⟩ := h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := Run.truth h
      obtain ⟨p, rfl, h⟩ := h
      replace h := h.snd (chain_sound hP n)
      obtain ⟨v, u1, t', rfl, hv', h⟩ := h
      replace h := Run.truth h
      obtain ⟨q, rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨u ++ .word w :: u1, by simp, .more hv hv'⟩
    · obtain ⟨rfl, rfl⟩ := h.ret
      refine ⟨u, rfl, ?_⟩
      cases v with
      | exp => exact hv
      | cond => exact .one hv

theorem value_sound : ∀ n, Sound (value n) (Is Number Condition)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => chain_sound (chain_sound (comparison_sound
      (left_sound (left_sound (atom_sound (value_sound n) _))) _) _) _

theorem exp_sound (n) : Sound (exp n) Number := by
  intro t r a h
  unfold exp at h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.snd (value_sound n)
  obtain ⟨v, u, t', rfl, hv, h⟩ := h
  replace h := Run.number (Run.end h)
  obtain ⟨a, rfl, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret
  exact ⟨u, rfl, hv⟩

theorem cond_sound (n) : Sound (cond n) Condition := by
  intro t r a h
  unfold cond at h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.snd (value_sound n)
  obtain ⟨v, u, t', rfl, hv, h⟩ := h
  replace h := Run.truth (Run.end h)
  obtain ⟨a, rfl, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret
  exact ⟨u, rfl, hv⟩

theorem every_sound : ∀ m, Sound (every w n m) (Every w)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | m + 1 => by
    intro t r ps h
    unfold every key? at h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (cond_sound n)
      obtain ⟨p, u, t', rfl, hp, h⟩ := h
      replace h := h.snd (every_sound m)
      obtain ⟨ps, v, t', rfl, hps, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_ :: (u ++ v), by simp, .cons hp hps⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, .nil⟩

theorem command_sound {P : R Com} (hP : Sound P Commands) : Sound (command P n) Command := by
  intro t r c h
  unfold command key? at h
  replace h := Run.peek h
  split at h
  · next hd =>
    replace h := h.pop
    obtain ⟨a, t', rfl, h⟩ := h
    cases hd
    obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[_], rfl, .skip⟩
  · next hd =>
    replace h := h.pop
    obtain ⟨a, t', rfl, h⟩ := h
    cases hd
    replace h := h.snd (cond_sound n)
    obtain ⟨b, u, t', rfl, hb, h⟩ := h
    replace h := Run.key h
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd hP
    obtain ⟨c, v, t', rfl, hc, h⟩ := h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd hP
      obtain ⟨d, w, t', rfl, hd, h⟩ := h
      replace h := Run.key h
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .ite hb hc hd⟩
    · replace h := Run.key h
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .ite1 hb hc⟩
  · next hd =>
    replace h := h.pop
    obtain ⟨a, t', rfl, h⟩ := h
    cases hd
    replace h := h.snd (cond_sound n)
    obtain ⟨b, u, t', rfl, hb, h⟩ := h
    replace h := h.snd (every_sound n)
    obtain ⟨ps, i, t', rfl, hi, h⟩ := h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (exp_sound n)
      obtain ⟨e, m, t', rfl, he, h⟩ := h
      replace h := Run.key h
      obtain ⟨t', rfl, h⟩ := h
      replace h := h.snd hP
      obtain ⟨c, v, t', rfl, hc, h⟩ := h
      replace h := Run.key h
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .loop hb hi (.some he) hc⟩
    · replace h := Run.key h
      obtain ⟨t', rfl, h⟩ := h
      replace h := h.snd hP
      obtain ⟨c, v, t', rfl, hc, h⟩ := h
      replace h := Run.key h
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .loop hb hi .none hc⟩
  · next hd =>
    split at h
    · exact (notFail h).elim
    · next hk =>
      replace h := h.pop
      obtain ⟨a, t', rfl, h⟩ := h
      cases hd
      replace h := Run.sym h
      obtain ⟨t', rfl, h⟩ := h
      replace h := h.snd (exp_sound n)
      obtain ⟨e, u, t', rfl, he, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_ :: _ :: u, rfl, .assign (by simpa using hk) he⟩
  · exact (notFail h).elim

theorem commands_sound : ∀ n, Sound (commands n) Commands
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r c h
    unfold commands sym? at h
    replace h := h.snd (command_sound (commands_sound n))
    obtain ⟨c, u, t', rfl, hc, h⟩ := h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (commands_sound n)
      obtain ⟨d, v, t', rfl, hd, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨u ++ .sym ";" :: v, by simp, .seq hc hd⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨u, rfl, .one hc⟩

theorem program_sound (h : Run (program n) t r p) : Program t p := by
  unfold program at h
  replace h := h.snd (every_sound n)
  obtain ⟨ps, u, t', rfl, hp, h⟩ := h
  replace h := h.snd (every_sound n)
  obtain ⟨qs, v, t', rfl, hq, h⟩ := h
  replace h := h.snd (commands_sound n)
  obtain ⟨c, w, t', rfl, hc, h⟩ := h
  replace h := Run.peek h
  split at h
  · next hd =>
    obtain ⟨rfl, rfl⟩ := h.ret
    cases t' with
    | nil => simpa using Program.mk hp hq hc
    | cons => cases hd
  · exact (notFail h).elim

/-! ## The pieces: what is allowed is read -/

/-- `r` does not begin with any of these. -/
def Stop (ws : List Tok) (r : List Tok) : Prop := ∀ w ∈ ws, r.head? ≠ some w

theorem Stop.mono (h : Stop ws r) (hs : ∀ w ∈ vs, w ∈ ws) : Stop vs r := fun w hw => h w (hs w hw)

theorem Stop.cons (h : t ∉ ws) : Stop ws (t :: r) := by
  intro w hw; simp; rintro rfl; exact h hw

theorem Eats.peek {f : Option Tok → R β} (h : Eats (f t.head?) t r b) :
    Eats (peek >>= f) t r b := by
  intro s hs
  obtain ⟨s', h1, h2⟩ := h s hs
  refine ⟨s', ?_, h2⟩
  subst hs
  cases s <;> exact h1

theorem Eats.sym {f : Unit → R β} (h : Eats (f ()) t r b) : Eats (sym w >>= f) (.sym w :: t) r b :=
  .bind (a := ()) (t' := t) (.tryY .ret) h

theorem Eats.key {f : Unit → R β} (h : Eats (f ()) t r b) : Eats (key w >>= f) (.word w :: t) r b :=
  .bind (a := ()) (t' := t) (.tryY .ret) h

theorem oper_yes {ops : List (String × α)} (h : ops.lookup s = some g) :
    Eats (oper ops) (.sym s :: r) r (some g) := by
  intro t ht
  cases t with
  | nil => cases ht
  | cons x t =>
    obtain ⟨x, l⟩ := x
    simp only [toks, List.map_cons, List.cons.injEq] at ht
    obtain ⟨rfl, ht⟩ := ht
    exact ⟨t, by simp [oper, h], ht⟩

theorem oper_no {ops : List (String × α)} (h : Stop (ops.map fun x => .sym x.1) r) :
    Eats (oper ops) r r none := by
  intro t ht
  subst ht
  refine ⟨t, ?_, rfl⟩
  unfold oper
  split
  · next s l ts =>
    split
    · next o ho =>
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 ho
      exact absurd rfl (h (.sym s) (by simp))
    · rfl
  · rfl

macro "len" : tactic => `(tactic|
  (try simp only [List.length_cons, List.length_append, List.length_nil] at *) <;> omega)
macro "norm" : tactic => `(tactic|
  simp only [List.cons_append, List.append_assoc, List.nil_append])

/-! ## What is allowed is read -/

theorem Factor.pos (h : Factor u a) : 0 < u.length := by cases h <;> simp
theorem Closed.pos (h : Closed u a) : 0 < u.length := by cases h <;> simp
theorem Left.pos (hA : ∀ u a, A u a → 0 < u.length) (h : Left A ops u a) : 0 < u.length := by
  cases h with
  | one h => exact hA _ _ h
  | op => len

theorem Is.pos (hA : ∀ u a, A u a → 0 < u.length) (hC : ∀ u a, C u a → 0 < u.length) :
    ∀ u v, Is A C u v → 0 < u.length := by
  intro u v h
  cases v with
  | exp => exact hA _ _ h
  | cond => exact hC _ _ h

theorem Factor.head (h : Factor u a) : (u ++ r).head? ≠ some (.word "not") := by
  cases h <;> simp
  rintro rfl; simp_all [keywords]

theorem Left.head (hA : ∀ u a r, A u a → (u ++ r).head? ≠ some (.word "not"))
    (h : Left A ops u a) : ∀ r, (u ++ r).head? ≠ some (.word "not") := by
  induction h with
  | one h => exact fun _ => hA _ _ _ h
  | op _ _ _ ih => intro r; norm; exact ih _

theorem Number.head (h : Number u a) : (u ++ r).head? ≠ some (.word "not") :=
  Left.head (fun _ _ r h => Left.head (fun _ _ _ h => h.head) h r) h r

theorem Closed.head (h : Closed u p) : (u ++ r).head? ≠ some (.word "not") := by
  cases h <;> simp

theorem atom_comp {V : R Value} {ws : List Tok} (hV : Comp V (Is Number Condition) (Stop ws) N)
    (hw : .sym ")" ∉ ws) : ∀ n, n ≤ N + 1 → Comp (atom V n) (Is Factor Closed) (Stop []) n
  | 0, _ => by
    intro u r v h hn
    have := Is.pos (fun _ _ h => Factor.pos h) (fun _ _ h => Closed.pos h) _ _ h
    omega
  | n + 1, hN => by
    intro u r v h hn _
    unfold atom
    refine .line fun l => Eats.peek ?_
    cases v with
    | exp a =>
      cases h with
      | num => exact .pop .ret
      | var hx =>
        simp only [List.cons_append, List.head?_cons]
        split
        all_goals first
          | next h => cases h; done
          | next h => cases h; rw [ite_eq_right (by simpa using hx)]; exact .pop .ret
          | next h => cases h; exact absurd hx (by simp [keywords])
          | simp_all
      | minus h =>
        norm
        exact .pop (.bind (atom_comp hV hw n (by omega) _ _ (.exp _) h (by len) (by simp [Stop]))
          (.bind .ret .ret))
      | group h =>
        norm
        exact .pop (.bind (hV _ _ (.exp _) h (by len) (.cons hw)) (Eats.sym .ret))
    | cond p =>
      cases h with
      | true => exact .pop .ret
      | false => exact .pop .ret
      | group h =>
        norm
        exact .pop (.bind (hV _ _ (.cond _) h (by len) (.cons hw)) (Eats.sym .ret))

/-- The operators as tokens. -/
abbrev syms (ops : List (String × α)) : List Tok := ops.map fun x => .sym x.1

theorem left_comp {P : R Value} (hP : Comp P (Is A C) (Stop ws) N)
    (hA : ∀ u a, A u a → 0 < u.length) (hC : ∀ u a, C u a → 0 < u.length)
    (ho : ∀ x ∈ ops, ops.lookup x.1 = some x.2 ∧ Tok.sym x.1 ∉ ws) (hn : N ≤ n) :
    Comp (left P ops n) (Is (Left A ops) C) (Stop (ws ++ syms ops)) N := by
  have key : ∀ l u a, Left A ops u a → u.length ≤ N → ∃ k, k < u.length ∧
      ∀ m r r' b, Stop ws r → Eats (leftGo P ops l m (.exp a)) r r' b →
        Eats (P >>= leftGo P ops l (m + k)) (u ++ r) r' b := by
    intro l u a h
    induction h with
    | one h => exact fun hl => ⟨0, hA _ _ h, fun m r r' b hr h' => .bind (hP _ _ (.exp _) h hl hr) h'⟩
    | op _ hs h ih =>
      intro hl
      obtain ⟨k, hk, ih⟩ := ih (by len)
      refine ⟨k + 1, by len, fun m r r' b hr h' => ?_⟩
      have := ho _ hs
      norm
      have := ih (m + 1) (.sym _ :: _) r' b (.cons this.2)
        (.bind (oper_yes this.1) (.bind .ret (.bind (hP _ _ (.exp _) h (by len) hr) (.bind .ret h'))))
      rwa [Nat.add_right_comm] at this
  intro u r v h hl hr
  have hr1 : Stop ws r := hr.mono (by simp_all)
  have hr2 : Stop (syms ops) r := hr.mono (by simp_all)
  refine .line fun l => ?_
  cases v with
  | exp a =>
    obtain ⟨k, hk, h⟩ := key l u a h hl
    have := h (n - k - 1 + 1) r r _ hr1 (.bind (oper_no hr2) .ret)
    rwa [show n - k - 1 + 1 + k = n by omega] at this
  | cond p =>
    have := hC _ _ h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact .bind (hP _ _ (.cond _) h hl hr1) (.bind (oper_no hr2) .ret)

theorem comparison_comp {P : R Value} (hP : Comp P (Is Number Closed) (Stop ws) N)
    (ho : ∀ x ∈ comparisons, Tok.sym x.1 ∉ ws) :
    ∀ n u r v, Is Number Test u v → u.length ≤ n → u.length ≤ N → Stop (ws ++ syms comparisons) r →
      Eats (comparison P n) (u ++ r) r v := by
  have hl : ∀ x ∈ comparisons, comparisons.lookup x.1 = some x.2 := by simp [comparisons, List.lookup]
  have hN : ∀ u a, Number u a → 0 < u.length :=
    fun _ _ => Left.pos fun _ _ => Left.pos fun _ _ => Factor.pos
  intro n
  induction n with
  | zero =>
    intro u r v h hn
    have := Is.pos hN (fun _ _ h => by cases h <;> len) _ _ h
    omega
  | succ n ih =>
    intro u r v h hn hl' hr
    have hr1 : Stop ws r := hr.mono (by simp_all)
    have hr2 : Stop (syms comparisons) r := hr.mono (by simp_all)
    unfold comparison
    refine .line fun l => ?_
    have closed : ∀ p, Closed u p → Eats (comparison P (n + 1)) (u ++ r) r (.cond p) := fun p h => by
      unfold comparison
      exact .line fun l => .tryF h.head (.bind (hP _ _ (.cond _) h hl' hr1) (.bind (oper_no hr2) .ret))
    cases v with
    | exp a =>
      exact .tryF (Number.head h) (.bind (hP _ _ (.exp _) h hl' hr1) (.bind (oper_no hr2) .ret))
    | cond p =>
      cases h with
      | not h => exact .tryY (.bind (ih _ _ (.cond _) h (by len) (by len) hr) (.bind .ret .ret))
      | compare h hm h' =>
        norm
        refine .tryF (Number.head h) (.bind (hP _ _ (.exp _) h (by len) (.cons (ho _ hm))) ?_)
        exact .bind (oper_yes (hl _ hm)) (.bind .ret
          (.bind (hP _ _ (.exp _) h' (by len) hr1) (.bind .ret .ret)))
      | true => exact .tryF (by simp) (.bind (hP _ _ (.cond _) .true hl' hr1) (.bind (oper_no hr2) .ret))
      | false => exact .tryF (by simp) (.bind (hP _ _ (.cond _) .false hl' hr1) (.bind (oper_no hr2) .ret))
      | group h =>
        exact .tryF (by simp) (.bind (hP _ _ (.cond _) (.group h) hl' hr1) (.bind (oper_no hr2) .ret))

theorem chain_comp {P : R Value} (hP : Comp P (Is A C) (Stop ws) N)
    (hA : ∀ u a, A u a → 0 < u.length) (hC : ∀ u a, C u a → 0 < u.length) (hw : Tok.word w ∉ ws) :
    ∀ n u r v, Is A (Chain C w f) u v → u.length ≤ n → u.length ≤ N → Stop (ws ++ [.word w]) r →
      Eats (chain P w f n) (u ++ r) r v := by
  intro n
  induction n with
  | zero =>
    intro u r v h hn
    have := Is.pos hA (fun _ _ h => by cases h with | one h => exact hC _ _ h | more => len) _ _ h
    omega
  | succ n ih =>
    intro u r v h hn hl hr
    have hr1 : Stop ws r := hr.mono (by simp_all)
    have hr2 : r.head? ≠ some (.word w) := hr _ (by simp)
    unfold chain
    refine .line fun l => ?_
    cases v with
    | exp a => exact .bind (hP _ _ (.exp _) h hl hr1) (.tryF hr2 .ret)
    | cond p =>
      cases h with
      | one h => exact .bind (hP _ _ (.cond _) h hl hr1) (.tryF hr2 .ret)
      | more h h' =>
        norm
        exact .bind (hP _ _ (.cond _) h (by len) (.cons hw)) (.tryY (.bind .ret
          (.bind (ih _ _ (.cond _) h' (by len) (by len) hr) (.bind .ret .ret))))

/-- What may not come after a number or a condition, since it would be a part of it. -/
def follow : List Tok :=
  [] ++ syms mulOps ++ syms addOps ++ syms comparisons ++ [.word "and"] ++ [.word "or"]

theorem Number.pos (h : Number u a) : 0 < u.length := Left.pos (fun _ _ => Left.pos fun _ _ => Factor.pos) h
theorem Test.pos (h : Test u p) : 0 < u.length := by cases h <;> len

theorem Condition.pos (h : Condition u p) : 0 < u.length := by
  cases h with
  | one h => cases h with
    | one h => exact h.pos
    | more => len
  | more => len

theorem value_comp : ∀ n, Comp (value n) (Is Number Condition) (Stop follow) n
  | 0 => by
    intro u r v h hn
    have := Is.pos (fun _ _ => Number.pos) (fun _ _ h => Condition.pos h) _ _ h
    omega
  | n + 1 => by
    have both : ∀ u p, Chain Test "and" .and u p → 0 < u.length := fun _ _ h => by
      cases h with | one h => exact h.pos | more => len
    have h1 := atom_comp (value_comp n) (by simp [follow, syms, mulOps, addOps, comparisons]) (n + 1) (Nat.le_refl _)
    have h2 := left_comp (ops := mulOps) h1 (fun _ _ => Factor.pos) (fun _ _ => Closed.pos)
      (by simp [mulOps, List.lookup]) (Nat.le_refl _)
    have h3 := left_comp (ops := addOps) h2 (fun _ _ => Left.pos fun _ _ => Factor.pos)
      (fun _ _ => Closed.pos) (by simp [mulOps, addOps, List.lookup]) (Nat.le_refl _)
    have h4 := comparison_comp h3 (by simp [mulOps, addOps, comparisons]) (n + 1)
    have h5 := chain_comp (w := "and") (f := .and) (N := n + 1) (fun u r v h hl => h4 u r v h hl hl)
      (fun _ _ => Number.pos) (fun _ _ => Test.pos) (by simp [mulOps, addOps, comparisons]) (n + 1)
    have h6 := chain_comp (w := "or") (f := .or) (N := n + 1) (fun u r v h hl => h5 u r v h hl hl)
      (fun _ _ => Number.pos) both (by simp [mulOps, addOps, comparisons]) (n + 1)
    exact fun u r v h hl => h6 u r v h hl hl

theorem exp_comp (n) : Comp (exp n) Number (Stop follow) n := fun _ _ _ h hl hr =>
  .line fun _ => .bind (value_comp n _ _ (.exp _) h hl hr) .ret

theorem cond_comp (n) : Comp (cond n) Condition (Stop follow) n := fun _ _ _ h hl hr =>
  .line fun _ => .bind (value_comp n _ _ (.cond _) h hl hr) .ret

theorem word_follow (h : w ∉ ["and", "or"]) : Tok.word w ∉ follow := by
  simpa [follow, mulOps, addOps, comparisons] using h

theorem every_comp (hw : w ∉ ["and", "or"]) (h : Every w u ps) :
    ∀ m r, u.length < m → u.length ≤ n → Stop follow r → r.head? ≠ some (.word w) →
      Eats (every w n m) (u ++ r) r ps := by
  induction h with
  | nil =>
    intro m r h1 h2 h3 h4
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .tryF h4 .ret
  | cons h hm ih =>
    intro m r h1 h2 h3 h4
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    norm
    refine .tryY (.bind (cond_comp n _ _ _ h (by len) ?_) (.bind (ih m r (by len) (by len) h3 h4) .ret))
    cases hm with
    | nil => exact h3
    | cons => exact .cons (word_follow hw)

theorem command_comp {P : R Com} (hP : Comp P Commands (Stop (follow ++ [.sym ";"])) n) :
    ∀ u r c, Command u c → u.length ≤ n + 1 → Stop follow r → Eats (command P n) (u ++ r) r c := by
  intro u r c h hl hr
  have stop : ∀ {w r}, w ∉ ["and", "or"] → Stop (follow ++ [.sym ";"]) (.word w :: r) := fun hw =>
    .cons (by simpa using word_follow hw)
  have stop' : ∀ {w r}, w ∉ ["and", "or"] → Stop follow (.word w :: r) := fun hw => .cons (word_follow hw)
  unfold command
  refine Eats.peek ?_
  cases h with
  | skip => exact .pop .ret
  | assign hx h =>
    simp only [List.cons_append, List.head?_cons]
    split
    all_goals first
      | next h => cases h; done
      | next h' =>
        cases h'
        rw [ite_eq_right (by simpa using hx)]
        exact .pop (Eats.sym (.bind (exp_comp n _ _ _ h (by len) hr) .ret))
      | next h => cases h; exact absurd hx (by simp [keywords])
      | next h => exact (h _ rfl).elim
  | ite h1 h2 h3 =>
    norm
    exact .pop (.bind (cond_comp n _ _ _ h1 (by len) (stop' (by simp))) (Eats.key
      (.bind (hP _ _ _ h2 (by len) (stop (by simp))) (.tryY
      (.bind (hP _ _ _ h3 (by len) (stop (by simp))) (Eats.key .ret))))))
  | ite1 h1 h2 =>
    norm
    exact .pop (.bind (cond_comp n _ _ _ h1 (by len) (stop' (by simp))) (Eats.key
      (.bind (hP _ _ _ h2 (by len) (stop (by simp))) (.tryF (by simp) (Eats.key .ret)))))
  | loop h1 h2 h3 h4 =>
    norm
    cases h3 with
    | none =>
      refine .pop (.bind (cond_comp n _ _ _ h1 (by len) ?_)
        (.bind (every_comp (by simp) h2 _ _ (by len) (by len) (stop' (by simp)) (by simp)) ?_))
      · cases h2 <;> exact stop' (by simp)
      · exact .tryF (by simp) (Eats.key (.bind (hP _ _ _ h4 (by len) (stop (by simp))) (Eats.key .ret)))
    | some h3 =>
      refine .pop (.bind (cond_comp n _ _ _ h1 (by len) ?_)
        (.bind (every_comp (by simp) h2 _ _ (by len) (by len) (stop' (by simp)) (by simp)) ?_))
      · cases h2 <;> exact stop' (by simp)
      · exact .tryY (.bind (exp_comp n _ _ _ h3 (by len) (stop' (by simp)))
          (Eats.key (.bind (hP _ _ _ h4 (by len) (stop (by simp))) (Eats.key .ret))))

theorem Command.pos (h : Command u c) : 0 < u.length := by cases h <;> len

theorem Commands.start (h : Commands u c) :
    Stop (follow ++ [.word "requires", .word "ensures"]) (u ++ r) := by
  have key : ∀ {u c r}, Command u c → Stop (follow ++ [.word "requires", .word "ensures"]) (u ++ r) := by
    intro u c r h
    cases h with
    | assign hx =>
      refine .cons fun h => hx ?_
      simp [follow, mulOps, addOps, comparisons] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [keywords]
    | _ => exact .cons (by simp [follow, mulOps, addOps, comparisons])
  cases h with
  | one h => exact key h
  | seq h => norm; exact key h

theorem commands_comp : ∀ n, Comp (commands n) Commands (Stop (follow ++ [.sym ";"])) n
  | 0 => by
    intro u r c h hn
    have : 0 < u.length := by
      cases h with
      | one h => exact h.pos
      | seq => len
    omega
  | n + 1 => by
    intro u r c h hl hr
    have hr1 : Stop follow r := hr.mono (by simp_all)
    unfold commands
    cases h with
    | one h => exact .bind (command_comp (commands_comp n) _ _ _ h hl hr1) (.tryF (hr _ (by simp)) .ret)
    | seq h h' =>
      norm
      have := h.pos
      exact .bind (command_comp (commands_comp n) _ _ _ h (by len)
        (.cons (by simp [follow, mulOps, addOps, comparisons])))
        (.tryY (.bind (commands_comp n _ _ _ h' (by len) hr) .ret))

theorem program_comp (h : Program t p) (hn : t.length < n) : Eats (program n) t [] p := by
  obtain ⟨h1, h2, h3⟩ := h
  have start := fun r => Commands.start (r := r) h3
  have hs := start []
  simp only [List.append_nil] at hs
  refine .bind (every_comp (by simp) h1 _ _ (by len) (by len) ?_ ?_)
    (.bind (every_comp (by simp) h2 _ _ (by len) (by len) (hs.mono (by simp_all)) (hs _ (by simp)))
    (.bind (t' := []) (by simpa using commands_comp n _ [] _ h3 (by len) (by simp [Stop])) (Eats.peek .ret)))
  · cases h2 with
    | nil => exact hs.mono (by simp_all)
    | cons => exact .cons (word_follow (by simp))
  · cases h2 with
    | nil => exact hs _ (by simp)
    | cons => simp

/-- The tokens are read as `p` exactly when they are a way of writing `p`. -/
theorem program_iff (hn : ts.length < n) :
    (∃ s, program n ts = .ok (p, s)) ↔ Program (toks ts) p := by
  constructor
  · rintro ⟨s, h⟩
    exact program_sound ⟨ts, s, rfl, h, rfl⟩
  · intro h
    obtain ⟨s, h, -⟩ := program_comp h (n := n) (by simpa using hn) ts rfl
    exact ⟨s, h⟩

/-- Tokens are a way of writing only one program. -/
theorem Program.unique (h : Program t p) (h' : Program t p') : p = p' := by
  have ht : t = toks (t.map (·, 0)) := by simp [toks, Function.comp_def]
  rw [ht] at h h'
  obtain ⟨s, h⟩ := (program_iff (Nat.lt_succ_self _)).2 h
  obtain ⟨s', h'⟩ := (program_iff (Nat.lt_succ_self _)).2 h'
  rw [h] at h'; cases h'; rfl

/-! ## Tokens -/

theorem white (h : c.isWhitespace) : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by
  simpa [Char.isWhitespace, or_assoc] using h

theorem start_plain (h : isStart c) : c ≠ '\n' ∧ c ≠ '-' ∧ c.isWhitespace = false := by
  refine ⟨by rintro rfl; revert h; decide, by rintro rfl; revert h; decide, ?_⟩
  rw [← Bool.not_eq_true]
  intro hw
  rcases white hw with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem start_word (h : isStart c) : isWord c := by
  simp [isWord, Char.isAlphanum, show c.isAlpha = true from h]

theorem digit_plain (h : c.isDigit) :
    c ≠ '\n' ∧ c ≠ '-' ∧ c.isWhitespace = false ∧ isStart c = false := by
  refine ⟨by rintro rfl; revert h; decide, by rintro rfl; revert h; decide, ?_, ?_⟩
  · rw [← Bool.not_eq_true]
    intro hw
    rcases white hw with rfl | rfl | rfl | rfl <;> revert h <;> decide
  · simp only [isStart, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.and_eq_true,
      decide_eq_true_eq, UInt32.le_iff_toNat_le, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at *
    simp at *
    omega

theorem two_cases (h : String.ofList [c, d] ∈ two) :
    d = '=' ∧ (c = ':' ∨ c = '<' ∨ c = '>' ∨ c = '!') := by
  have h := List.mem_map_of_mem (f := String.toList) h
  simp [two] at h
  rcases h with h | h | h | h <;> simp [h]

theorem one_plain : ∀ c ∈ one,
    c ≠ '\n' ∧ c.isWhitespace = false ∧ isStart c = false ∧ c.isDigit = false := by decide

theorem token_sound (h : token l (c :: cs) = .ok (t, l', cs')) (ht : Text cs' ts) :
    Text (c :: cs) (t.toList ++ ts) := by
  unfold token at h
  split at h
  · next h' => cases h'
  · next h' => cases h'; cases h; exact .blank (by decide) ht
  · next r h' =>
    cases h'; cases h
    rw [← List.takeWhile_append_dropWhile (p := (· != '\n')) (l := r)]
    refine .comment (fun c hc => ?_) (fun c hc => ?_) ht
    · simpa using List.all_eq_true.1 List.all_takeWhile c hc
    · have := List.head?_dropWhile_not (· != '\n') r
      rw [hc] at this; simpa using this
  · next c cs hn hd' h' =>
    cases h'
    split at h
    · next hw => cases h; exact .blank hw ht
    split at h
    · next hs =>
      have hl := longest_span (p := isWord) (cs := c :: cs)
        ⟨c, cs, rfl, start_word hs⟩
      have he : c :: cs = (c :: cs).takeWhile isWord ++ (c :: cs).dropWhile isWord :=
        List.takeWhile_append_dropWhile.symm
      have hw := start_word hs
      rw [span_eq] at h
      rw [List.takeWhile_cons_of_pos hw] at h hl he
      cases h
      rw [he]
      exact .token (.word hs hl) ht
    split at h
    · next hs hg =>
      have hl := longest_span (p := Char.isDigit) (cs := c :: cs) ⟨c, cs, rfl, hg⟩
      have he : c :: cs = (c :: cs).takeWhile Char.isDigit ++ (c :: cs).dropWhile Char.isDigit :=
        List.takeWhile_append_dropWhile.symm
      rw [span_eq] at h
      dsimp only at h
      split at h
      · cases h
      · next ha =>
        cases h
        have := Text.token (.num hl (by intro x hx; simp [hx] at ha; exact ha)) ht
        rw [← he] at this; exact this
    dsimp only at h
    split at h
    · next hk =>
      cases h
      have hk := List.contains_iff_mem.1 hk
      cases cs with
      | nil => exact absurd hk (by simp [two, ← String.toList_inj])
      | cons d cs => exact .token (u := [c, d]) (.two (by simpa using hk)) (by simpa using ht)
    next hk =>
    split at h
    · next ho =>
      cases h
      refine .token (u := [c]) (.one (List.contains_iff_mem.1 ho) ?_ ?_) ht
      · intro d hd hm
        cases cs with
        | nil => cases hd
        | cons x _ => cases hd; exact hk (by simpa using hm)
      · rintro rfl hd
        cases cs with
        | nil => cases hd
        | cons x r => cases hd; exact hd' _ rfl rfl
    · cases h

theorem token_comp (h : Token u t v) : token l (u ++ v) = .ok (some t, l, v) := by
  cases h with
  | word hs hl =>
    obtain ⟨h1, h2, h3⟩ := start_plain hs
    have := hl.span
    simp only [List.cons_append] at this ⊢
    unfold token
    split
    all_goals simp_all
  | num hl ha =>
    obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hl.1
    have hg := hl.2.1 c (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := digit_plain hg
    have := hl.span
    simp only [List.cons_append] at this ⊢
    have hv : v.head?.any isStart = false := by
      cases v with
      | nil => rfl
      | cons x v => simpa using ha x rfl
    unfold token
    split
    all_goals simp_all
  | two h =>
    obtain ⟨rfl, rfl | rfl | rfl | rfl⟩ := two_cases h <;>
      simp [token, Char.isWhitespace, isStart, Char.isAlpha, Char.isUpper, Char.isLower,
        Char.isDigit, two]
  | @one c _ h h1 h2 =>
    obtain ⟨h3, h4, h5, h6⟩ := one_plain _ h
    have hk : String.ofList ((c :: v).take 2) ∉ two := by
      cases v with
      | nil => simp [two, ← String.toList_inj]
      | cons d v => simpa using h1 d rfl
    simp only [List.cons_append, List.nil_append]
    unfold token
    split
    all_goals simp_all

theorem tokens_sound : ∀ n l cs ts, tokens n l cs = .ok ts → Text cs (toks ts) := by
  intro n l cs
  fun_induction tokens n l cs with
  | case1 => intro ts h; cases h; exact .nil
  | case2 => intro ts h; cases h
  | case3 n l c cs ih =>
    intro ts h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · next v hv =>
      obtain ⟨t, l', cs'⟩ := v
      dsimp only at h
      split at h
      · cases h
      · next us hu =>
        have := token_sound hv (ih _ _ _ hu)
        cases h
        cases t <;> exact this

theorem tokens_step (ht : token l (c :: cs) = .ok (t, l', cs')) (h : tokens n l' cs' = .ok s) :
    ∃ s', tokens (n + 1) l (c :: cs) = .ok s' ∧ toks s' = t.toList ++ toks s := by
  unfold tokens
  simp only [Bind.bind, Except.bind, ht, h]
  cases t <;> exact ⟨_, rfl, rfl⟩

theorem tokens_comp (h : Text cs ts) :
    ∀ n l, cs.length ≤ n → ∃ s, tokens n l cs = .ok s ∧ toks s = ts := by
  induction h with
  | nil => intro n l _; cases n <;> exact ⟨[], rfl, rfl⟩
  | @blank v ts c hc _ ih =>
    intro n l hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by len⟩
    have : ∃ l', token l (c :: v) = .ok (none, l', v) := by
      rcases white hc with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨l', ht⟩ := this
    obtain ⟨s, h1, rfl⟩ := ih n l' (by len)
    exact tokens_step ht h1
  | @comment u v ts hu hv _ ih =>
    intro n l hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by len⟩
    obtain ⟨s, h1, rfl⟩ := ih n l (by len)
    refine tokens_step (t := none) ?_ h1
    have : (u ++ v).dropWhile (· != '\n') = v := by
      rw [List.dropWhile_append_of_pos (by simpa using hu)]
      cases v with
      | nil => rfl
      | cons c v => simp [hv c rfl]
    simp [token, this]
  | @token u t v ts h _ ih =>
    intro n l hn
    have hu : u ≠ [] := by
      cases h with
      | num h => exact h.1
      | _ => simp
    obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by len⟩
    obtain ⟨s, h1, rfl⟩ := ih n l (by len)
    exact tokens_step (token_comp h) h1

/-- A text consists of tokens in only one way. -/
theorem Text.unique (h : Text cs ts) (h' : Text cs ts') : ts = ts' := by
  obtain ⟨s, h1, rfl⟩ := tokens_comp h _ 1 (Nat.le_refl _)
  obtain ⟨s', h2, rfl⟩ := tokens_comp h' _ 1 (Nat.le_refl _)
  rw [h1] at h2; cases h2; rfl

/-! ## The whole way, from the characters -/

/-- The reader gives `p` for a text exactly when the text is a way of writing `p`. -/
theorem file_iff :
    file s = .ok p ↔ ∃ ts, Text s.toList ts ∧ Program ts p := by
  constructor
  · intro h
    simp only [file, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · next ts ht =>
      split at h
      · cases h
      · next v hv =>
        cases h
        exact ⟨toks ts, tokens_sound _ _ _ _ ht, (program_iff (Nat.lt_succ_self _)).1 ⟨v.2, hv⟩⟩
  · rintro ⟨ts, h1, h2⟩
    obtain ⟨us, h3, rfl⟩ := tokens_comp h1 s.length 1 (Nat.le_of_eq String.length_toList)
    obtain ⟨r, h4⟩ := (program_iff (Nat.lt_succ_self _)).2 h2
    simp only [file, Bind.bind, Except.bind, h3, h4]
    rfl

/-- info: 'Proof.While.Read.Grammar.file_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_iff

/-- info: 'Proof.While.Read.Grammar.Program.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Program.unique

/-- info: 'Proof.While.Read.Grammar.Text.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Text.unique

end Proof.While.Read.Grammar
