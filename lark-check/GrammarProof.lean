import Grammar

/-!
# The reader follows the grammar

`parse_sound` and `parseThms_sound`: what the reader gives for a text is what the rules in
`Grammar.lean` allow, all the way from the characters. It covers the declarations and the
statements of the theorems, but not the steps of their proofs. A step that is read wrongly can
only make a proof fail.

`program_iff`: for the tokens of a program the converse holds too. The reader gives `ds` exactly
when the rules say that the tokens are a way of writing `ds`, so they have at most one meaning
(`Program.unique`).

Not proved: that every text that the rules divide into tokens is divided so by the reader, and the
converse for theorems. If either failed, the reader would turn down a file that it should take.
-/

namespace LarkCheck.Grammar

/-! ## What a reader takes and what it leaves -/

abbrev toks (s : Toks) : List Tok := s.map (·.1)

/-- `p` can go from the tokens `t` to the tokens `r` with the answer `a`. -/
def Run (p : Ps α) (t r : List Tok) (a : α) : Prop :=
  ∃ s s', toks s = t ∧ p s = .ok (a, s') ∧ toks s' = r

/-- `p` always goes from `t` to `r` with the answer `a`. -/
def Eats (p : Ps α) (t r : List Tok) (a : α) : Prop :=
  ∀ s, toks s = t → ∃ s', p s = .ok (a, s') ∧ toks s' = r

def Sound (p : Ps α) (R : List Tok → α → Prop) : Prop :=
  ∀ t r a, Run p t r a → ∃ u, t = u ++ r ∧ R u a

theorem Run.bind {p : Ps α} {f : α → Ps β} (h : Run (p >>= f) t r b) :
    ∃ a t', Run p t t' a ∧ Run (f a) t' r b := by
  obtain ⟨s, s', h1, h2, h3⟩ := h
  simp only [Bind.bind, StateT.bind, Except.bind] at h2
  split at h2
  · cases h2
  · next v hv => exact ⟨v.1, _, ⟨s, v.2, h1, hv, rfl⟩, ⟨v.2, s', rfl, h2, h3⟩⟩

theorem Run.ret {a : α} (h : Run (pure a : Ps α) t r b) : a = b ∧ t = r := by
  obtain ⟨s, s', h1, h2, h3⟩ := h
  cases h2; exact ⟨rfl, h1.symm.trans h3⟩

theorem Run.no {f : Toks → String} (h : Run (fun s => .error (f s) : Ps α) t r b) : False := by
  obtain ⟨s, s', h1, h2, h3⟩ := h; cases h2

theorem Run.notBad (h : Run (bad l w u : Ps α) t r b) : False := h.no (f := fun _ => _)

theorem Run.line {f : Nat → Ps β} (h : Run (line >>= f) t r b) : ∃ l, Run (f l) t r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  cases h2; subst h1 h3; exact ⟨_, h⟩

theorem Run.notDeep (h : Run (deep : Ps α) t r b) : False := by
  replace h := h.line
  obtain ⟨l, h⟩ := h
  exact h.no (f := fun _ => _)

theorem Run.pop {f : Tok → Ps β} (h : Run (pop >>= f) t r b) : ∃ a t', t = a :: t' ∧ Run (f a) t' r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  cases s with
  | nil => cases h2
  | cons x s => cases h2; exact ⟨_, _, by rw [← h1, ← h3]; rfl, h⟩

theorem Run.snd {p : Ps α} {f : α → Ps β} (hp : Sound p R) (h : Run (p >>= f) t r b) :
    ∃ a u t', t = u ++ t' ∧ R u a ∧ Run (f a) t' r b := by
  replace h := h.bind
  obtain ⟨a, t', h1, h⟩ := h
  obtain ⟨u, h2, h3⟩ := hp _ _ _ h1
  exact ⟨a, u, t', h2, h3, h⟩

theorem Run.tryT {f : Bool → Ps β} (h : Run (tryT u >>= f) t r b) :
    (∃ t', t = u :: t' ∧ Run (f true) t' r b) ∨ (t.head? ≠ some u ∧ Run (f false) t r b) := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  cases s with
  | nil => cases h2; subst h1 h3; exact .inr ⟨by simp, h⟩
  | cons x s =>
    simp only [LarkCheck.tryT] at h2
    split at h2
    · next he => cases h2; subst h1 h3; exact .inl ⟨_, by simp_all, h⟩
    · next he => cases h2; subst h1 h3; exact .inr ⟨by simp_all, h⟩

theorem Run.tryS {f : Bool → Ps β} (h : Run (tryS u >>= f) t r b) :
    (∃ t', t = .sym u :: t' ∧ Run (f true) t' r b) ∨ (t.head? ≠ some (.sym u) ∧ Run (f false) t r b) :=
  h.tryT

theorem want_sound : Sound (want w) (fun u _ => u = [.sym w]) := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · next hx => obtain ⟨_, rfl⟩ := h.ret; exact ⟨[x], rfl, by simpa using hx⟩
  · exact h.notBad.elim

theorem Run.want {f : Unit → Ps β} (h : Run (want w >>= f) t r b) :
    ∃ t', t = .sym w :: t' ∧ Run (f ()) t' r b := by
  replace h := h.snd want_sound
  obtain ⟨_, _, t', rfl, rfl, h⟩ := h
  exact ⟨t', rfl, h⟩

theorem name_sound : Sound name (fun u x => u = [.name x]) := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, rfl⟩
  · exact h.notBad.elim

theorem Run.name {f : String → Ps β} (h : Run (name >>= f) t r b) :
    ∃ x t', t = .name x :: t' ∧ Run (f x) t' r b := by
  replace h := h.snd name_sound
  obtain ⟨x, _, t', rfl, rfl, h⟩ := h
  exact ⟨x, t', rfl, h⟩

theorem upper_sound : Sound upper (fun u x => u = [.upper x]) := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, rfl⟩
  · exact h.notBad.elim

theorem Run.upper {f : String → Ps β} (h : Run (upper >>= f) t r b) :
    ∃ x t', t = .upper x :: t' ∧ Run (f x) t' r b := by
  replace h := h.snd upper_sound
  obtain ⟨x, _, t', rfl, rfl, h⟩ := h
  exact ⟨x, t', rfl, h⟩

theorem sep_sound {p : Ps α} (hp : Sound p R) : ∀ n, Sound (sep p n) (Sep R)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r a h
    replace h := h.snd hp
    obtain ⟨x, u, t', rfl, hx, h⟩ := h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (sep_sound hp n)
      obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .more hx hxs⟩
    · obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, rfl, .one hx⟩

theorem many_sound {p : Ps α} (hp : Sound p R) : ∀ n, Sound (many w p n) (Many w R)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r a h
    replace h := h.tryT
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd hp
      obtain ⟨x, u, t', rfl, hx, h⟩ := h
      replace h := h.snd (many_sound hp n)
      obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .cons hx hxs⟩
    · obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨[], rfl, .nil⟩

theorem pattern_sound : ∀ n, Sound (pattern n) PatR
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r a h
    unfold pattern at h
    replace h := h.line
    obtain ⟨l, h⟩ := h
    replace h := h.pop
    obtain ⟨x, t', rfl, h⟩ := h
    try dsimp only at h
    split at h
    · replace h := h.line
      obtain ⟨l, h⟩ := h
      replace h := h.pop
      obtain ⟨x, t', rfl, h⟩ := h
      try dsimp only at h
      split at h
      · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .negInt⟩
      · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .negFlt⟩
      · exact h.notBad.elim
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .wild⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .var⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .int⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .flt⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .str⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .true⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .false⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .unit⟩
    · replace h := h.tryS
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := h.snd (sep_sound (pattern_sound n) _)
        obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_, by simp, .con hxs⟩
      · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .con0⟩
    · replace h := h.snd (sep_sound (pattern_sound n) _)
      obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
      replace h := h.want
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .group hxs⟩
    · exact h.notBad.elim

/-! ## What is read is allowed: expressions and types -/

theorem Run.oper1 {f : Option Bin → Ps β} (h : Run (oper1 ops >>= f) t r b) :
    (∃ s o t', t = .sym s :: t' ∧ (s, o) ∈ ops ∧ Run (f (some o)) t' r b) ∨ Run (f none) t r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  unfold LarkCheck.oper1 at h2
  split at h2
  · split at h2
    · next o ho =>
      cases h2; subst h1 h3
      exact .inl ⟨_, o, _, rfl, by
        obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 ho
        simp, h⟩
    · cases h2; subst h1 h3; exact .inr h
  · cases h2; subst h1 h3; exact .inr h

section
variable {E : Ps Ex} {T : Ps Typ} (hE : Sound E Se) (hT : Sound T St)
include hE

theorem leftGo_sound : ∀ n a, Left Se ops u a →
    ∀ t r b, Run (leftGo E ops n a) t r b → ∃ v, t = v ++ r ∧ Left Se ops (u ++ v) b
  | 0, _, _ => fun _ _ _ h => h.notDeep.elim
  | n + 1, a, ha => by
    intro t r b h
    replace h := h.oper1
    rcases h with ⟨s, o, t', rfl, ho, h⟩ | h
    · replace h := h.snd hE
      obtain ⟨x, v, t', rfl, hx, h⟩ := h
      obtain ⟨w, rfl, hw⟩ := leftGo_sound n _ (.op ha ho hx) _ _ _ h
      exact ⟨.sym s :: (v ++ w), by simp, by simpa using hw⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, by simpa using ha⟩

theorem left_sound : Sound (left E ops n) (Left Se ops) := by
  intro t r b h
  replace h := h.snd hE
  obtain ⟨x, v, t', rfl, hx, h⟩ := h
  obtain ⟨w, rfl, hw⟩ := leftGo_sound hE n _ (.one hx) _ _ _ h
  exact ⟨_, by simp, hw⟩

theorem argsR_sound : Run (argsR E n) t r a → ∃ u, t = u ++ r ∧ ArgsR Se (.sym "(" :: u) a := by
  intro h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .none⟩
  · replace h := h.snd (sep_sound hE _)
    obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .some hxs⟩

theorem atom_sound : Sound (atom E n) (AtomR Se) := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .int⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .flt⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .str⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .true⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .false⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .unit⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .var⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .con⟩
  · replace h := h.snd (sep_sound hE _)
    obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .group hxs⟩
  · exact h.notBad.elim

theorem calls_sound : ∀ m f, CallR Se u f →
    ∀ t r b, Run (calls E n m f) t r b → ∃ v, t = v ++ r ∧ CallR Se (u ++ v) b
  | 0, _, _ => fun _ _ _ h => h.notDeep.elim
  | m + 1, f, hf => by
    intro t r b h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · obtain ⟨w, rfl, hw⟩ := calls_sound m _ (.call hf .unit) _ _ _ h
      exact ⟨_ :: w, rfl, by simpa using hw⟩
    · replace h := Run.tryS h
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := h.bind
        obtain ⟨as, t', h1, h⟩ := h
        obtain ⟨v, rfl, hv⟩ := argsR_sound hE h1
        obtain ⟨w, rfl, hw⟩ := calls_sound m _ (.call hf hv) _ _ _ h
        exact ⟨.sym "(" :: (v ++ w), by simp, by simpa using hw⟩
      · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, by simpa using hf⟩

theorem unary_sound : ∀ m, Sound (unary E n m) (UnaryR Se)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | m + 1 => by
    intro t r b h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (unary_sound m)
      obtain ⟨x, v, t', rfl, hx, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .neg hx⟩
    replace h := Run.tryS h
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := h.snd (unary_sound m)
      obtain ⟨x, v, t', rfl, hx, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .not hx⟩
    · replace h := h.snd (atom_sound hE)
      obtain ⟨x, v, t', rfl, hx, h⟩ := h
      obtain ⟨w, rfl, hw⟩ := calls_sound hE _ _ (.atom hx) _ _ _ h
      exact ⟨_, by simp, .call hw⟩

theorem arm_sound : Sound (arm E n) (ArmR Se) := by
  intro t r a h
  replace h := h.snd (pattern_sound _)
  obtain ⟨p, v, t', rfl, hp, h⟩ := h
  replace h := h.want
  obtain ⟨t', rfl, h⟩ := h
  replace h := h.snd hE
  obtain ⟨e, w, t', rfl, he, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret
  exact ⟨_, by simp, .mk hp he⟩

include hT in
/-- A capitalised name takes a following `(`, so none is left. -/
theorem atomT_stop (h : Run (atomT E T n) t r a) : ∃ u, t = u ++ r ∧ AtomTR Se St u a ∧
    ∀ c, u = [.upper c] → r.head? ≠ some (.sym "(") := by
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · replace h := h.name
    obtain ⟨x, t', rfl, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd hT
    obtain ⟨ty, u, t', rfl, hu, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd hE
    obtain ⟨e, v, t', rfl, hv, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .refine hu hv, by simp⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .unit, by simp⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .var, by simp⟩
  · replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨hne, h⟩
    · replace h := h.snd (sep_sound hT _)
      obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
      replace h := h.want
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .con hxs, by simp⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .con0, fun _ _ => hne⟩
  · replace h := h.snd (sep_sound hT _)
    obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .group hxs, by simp⟩
  · exact h.notBad.elim

include hT in
theorem atomT_sound : Sound (atomT E T n) (AtomTR Se St) := by
  intro t r a h
  obtain ⟨u, h1, h2, -⟩ := atomT_stop hE hT h
  exact ⟨u, h1, h2⟩

omit hE
include hT

theorem optTyp_sound : Sound (optTyp T) (OptR St) := by
  intro t r a h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · replace h := h.snd hT
    obtain ⟨x, v, t', rfl, hx, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .some hx⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, .none⟩

theorem param_sound : Sound (param T) (ParamR St) := by
  intro t r a h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .wild⟩
  · replace h := Run.name h
    obtain ⟨x, t', rfl, h⟩ := h
    replace h := h.snd (optTyp_sound hT)
    obtain ⟨o, v, t', rfl, ho, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .name ho⟩

theorem params_sound : Sound (params T n) (ParamsR St) := by
  intro t r a h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .unit⟩
  replace h := Run.want h
  obtain ⟨t', rfl, h⟩ := h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .none⟩
  replace h := Run.snd (sep_sound (param_sound hT) _) h
  obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
  replace h := h.want
  obtain ⟨t', rfl, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret
  exact ⟨_, by simp, .some hxs⟩
end

theorem both_sound : ∀ n, Sound (expr n) Sentence ∧ Sound (typ n) TypR
  | 0 => ⟨fun _ _ _ h => (by unfold expr at h; exact h.notDeep.elim),
      fun _ _ _ h => (by unfold typ at h; exact h.notDeep.elim)⟩
  | n + 1 => by
    obtain ⟨hE, hT⟩ := both_sound n
    constructor
    · intro t r a h
      unfold expr at h
      replace h := h.tryS
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := Run.name h
        obtain ⟨x, t', rfl, h⟩ := h
        replace h := h.snd (optTyp_sound hT)
        obtain ⟨o, w, t', rfl, ho, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        replace h := h.snd hE
        obtain ⟨e, u, t', rfl, he, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        replace h := h.snd hE
        obtain ⟨b, v, t', rfl, hb, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_, by simp, .letE ho he hb⟩
      replace h := Run.tryS h
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := Run.snd hE h
        obtain ⟨c, w, t', rfl, hc, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        replace h := h.snd hE
        obtain ⟨e, u, t', rfl, he, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        replace h := h.snd hE
        obtain ⟨b, v, t', rfl, hb, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_, by simp, .ite hc he hb⟩
      replace h := Run.tryS h
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := Run.snd hE h
        obtain ⟨c, w, t', rfl, hc, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        replace h := h.snd (many_sound (arm_sound hE) _)
        obtain ⟨as, u, t', rfl, has, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_, by simp, .matchE hc has⟩
      replace h := Run.tryS h
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := Run.snd (params_sound hT) h
        obtain ⟨ps, w, t', rfl, hp, h⟩ := h
        replace h := h.want
        obtain ⟨t', rfl, h⟩ := h
        replace h := h.snd hE
        obtain ⟨b, v, t', rfl, hb, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_, by simp, .lam hp hb⟩
      · obtain ⟨u, h1, h2⟩ := left_sound (left_sound (left_sound (left_sound (left_sound
          (unary_sound hE _))))) _ _ _ h
        exact ⟨u, h1, .ops h2⟩
    · intro t r a h
      unfold typ at h
      replace h := h.snd (atomT_sound hE hT)
      obtain ⟨x, u, t', rfl, hx, h⟩ := h
      replace h := h.tryS
      rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
      · replace h := h.snd hT
        obtain ⟨y, v, t', rfl, hy, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, by simp, .fn hx hy⟩
      · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .atom hx⟩

theorem expr_sound (n : Nat) : Sound (expr n) Sentence := (both_sound n).1
theorem typ_sound (n : Nat) : Sound (typ n) TypR := (both_sound n).2

/-! ## What is read is allowed: declarations -/

theorem namesR_sound : ∀ n, Sound (namesR n) (fun u xs => u = xs.map .name)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | n + 1 => by
    intro t r a h
    obtain ⟨s, s', h1, h2, h3⟩ := h
    unfold namesR at h2
    split at h2
    · next x l s =>
      have h : Run (namesR n >>= fun xs => pure (x :: xs)) (toks s) r a := ⟨s, s', rfl, h2, h3⟩
      replace h := h.snd (namesR_sound n)
      obtain ⟨xs, v, t', h4, rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by rw [← h1]; simp [toks] at h4 ⊢; exact h4, rfl⟩
    · cases h2; exact ⟨[], by rw [← h1, ← h3]; rfl, rfl⟩

theorem boundR_sound : Sound boundR (fun v (_ : Unit) => ∃ c x, v = [.upper c, .name x]) := by
  intro t r a h
  replace h := h.upper
  obtain ⟨c, t', rfl, h⟩ := h
  replace h := h.bind
  obtain ⟨x, t', h1, h⟩ := h
  obtain ⟨u, rfl, rfl⟩ := name_sound _ _ _ h1
  obtain ⟨-, rfl⟩ := h.ret
  exact ⟨[.upper c, .name x], rfl, c, x, rfl⟩

theorem constr_sound : Sound (constr (typ n) m) ConstrR := by
  intro t r a h
  replace h := h.upper
  obtain ⟨c, t', rfl, h⟩ := h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · replace h := h.snd (sep_sound (typ_sound n) _)
    obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .of hxs⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[.upper c], rfl, .plain⟩

theorem exposed_sound : Sound exposed ExposedR := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[_], rfl, .upper⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[_], rfl, .name⟩
  · exact h.notBad.elim

theorem method_sound : Sound (method (typ n)) MethodR := by
  intro t r a h
  replace h := h.name
  obtain ⟨c, t', rfl, h⟩ := h
  replace h := h.want
  obtain ⟨t', rfl, h⟩ := h
  replace h := h.snd (typ_sound n)
  obtain ⟨x, v, t', rfl, hx, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .mk hx⟩

theorem methodI_sound : Sound (methodI (expr n) (typ n) m) MethodIR := by
  intro t r a h
  replace h := h.name
  obtain ⟨c, t', rfl, h⟩ := h
  replace h := h.snd (params_sound (typ_sound n))
  obtain ⟨ps, u, t', rfl, hp, h⟩ := h
  replace h := h.want
  obtain ⟨t', rfl, h⟩ := h
  replace h := h.snd (expr_sound n)
  obtain ⟨x, v, t', rfl, hx, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, by simp, .mk hp hx⟩

theorem heads_sound : ∀ m, Sound (heads (atomT (expr n) (typ n) k) m)
    (fun u _ => ∃ v, u = v ++ [.sym "for"] ∧ HeadsR v)
  | 0 => fun _ _ _ h => h.notDeep.elim
  | m + 1 => by
    intro t r a h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · obtain ⟨-, rfl⟩ := h.ret; exact ⟨[.sym "for"], rfl, [], rfl, .nil⟩
    · replace h := Run.bind h
      obtain ⟨x, t', h1, h⟩ := h
      obtain ⟨u, rfl, hu, hs⟩ := atomT_stop (expr_sound n) (typ_sound n) h1
      obtain ⟨w, rfl, v, rfl, hv⟩ := heads_sound m _ _ _ h
      refine ⟨u ++ (v ++ [.sym "for"]), by simp, u ++ v, by simp, .cons hu hv fun c hc => ?_⟩
      have := hs c hc
      cases v <;> simp_all

theorem bounds_sound : Sound (bounds n) BoundsR := by
  intro t r a h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · replace h := h.snd (sep_sound boundR_sound _)
    obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, by simp, .some hxs⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, .none⟩

theorem body_sound : Sound (body n) DeclR := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  try dsimp only at h
  split at h
  · replace h := h.name
    obtain ⟨f, t', rfl, h⟩ := h
    replace h := h.snd (bounds_sound)
    obtain ⟨b, z, t', rfl, hb, h⟩ := h
    replace h := h.snd (params_sound (typ_sound n))
    obtain ⟨ps, u, t', rfl, hp, h⟩ := h
    replace h := h.snd (optTyp_sound (typ_sound n))
    obtain ⟨o, w, t', rfl, ho, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (expr_sound n)
    obtain ⟨e, v, t', rfl, he, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .fn hb hp ho he⟩
  · replace h := h.name
    obtain ⟨x, t', rfl, h⟩ := h
    replace h := h.snd (optTyp_sound (typ_sound n))
    obtain ⟨o, w, t', rfl, ho, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (expr_sound n)
    obtain ⟨e, v, t', rfl, he, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .letD ho he⟩
  · replace h := h.upper
    obtain ⟨c, t', rfl, h⟩ := h
    replace h := h.snd (namesR_sound _)
    obtain ⟨zs, _, t', rfl, rfl, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (many_sound constr_sound _)
    obtain ⟨cs, v, t', rfl, hcs, h⟩ := h
    split at h
    · next hn =>
      cases cs with
      | cons => simp at hn
      | nil =>
        cases hcs
        replace h := h.snd (typ_sound n)
        obtain ⟨e, v, t', rfl, he, h⟩ := h
        obtain ⟨rfl, rfl⟩ := h.ret
        exact ⟨_, by simp, .alias he⟩
    · next hn =>
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .data hcs (by rintro rfl; simp at hn)⟩
  · replace h := h.upper
    obtain ⟨c, t', rfl, h⟩ := h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := Run.want h
      obtain ⟨t', rfl, h⟩ := h
      replace h := h.snd (sep_sound exposed_sound _)
      obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
      replace h := h.want
      obtain ⟨t', rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .import hxs⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[_, _], rfl, .import0⟩
  · replace h := h.upper
    obtain ⟨c, t', rfl, h⟩ := h
    replace h := h.snd (namesR_sound _)
    obtain ⟨zs, _, t', rfl, rfl, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (many_sound method_sound _)
    obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .trait (xs := zs) hxs⟩
  · replace h := h.upper
    obtain ⟨c, t', rfl, h⟩ := h
    replace h := h.snd (heads_sound _)
    obtain ⟨_, _, t', rfl, ⟨v, rfl, hv⟩, h⟩ := h
    replace h := h.snd (atomT_sound (expr_sound n) (typ_sound n))
    obtain ⟨t, u, t', rfl, ht, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (many_sound methodI_sound _)
    obtain ⟨xs, w, t', rfl, hxs, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .impl hv ht hxs⟩
  · replace h := h.name
    obtain ⟨m, t', rfl, h⟩ := h
    replace h := h.snd (params_sound (typ_sound n))
    obtain ⟨ps, u, t', rfl, hp, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (typ_sound n)
    obtain ⟨t, v, t', rfl, ht, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (expr_sound n)
    obtain ⟨e, w, t', rfl, he, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret
    exact ⟨_, by simp, .measure hp ht he⟩
  · exact h.notBad.elim

theorem decl_sound : Sound (decl n) ExportR := by
  intro t r a h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨u, rfl, hu⟩ := body_sound _ _ _ h; exact ⟨_, rfl, .export hu⟩
  · obtain ⟨u, rfl, hu⟩ := body_sound _ _ _ h; exact ⟨_, rfl, .plain hu⟩

theorem Run.atEnd {f : Bool → Ps β} (h : Run (atEnd >>= f) t r b) :
    (t = [.eof] ∧ Run (f true) t r b) ∨ Run (f false) t r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  simp only [LarkCheck.atEnd] at h2
  split at h2 <;> cases h2 <;> subst h1 h3
  · exact .inl ⟨rfl, h⟩
  · exact .inr h

theorem decls_sound : ∀ m t r ds, Run (decls n m) t r ds → r = [.eof] ∧ DeclsR t ds
  | 0 => fun _ _ _ h => h.notDeep.elim
  | m + 1 => by
    intro t r a h
    replace h := h.atEnd
    rcases h with ⟨rfl, h⟩ | h
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨rfl, .nil⟩
    · replace h := Run.snd decl_sound h
      obtain ⟨d, u, t', rfl, hd, h⟩ := h
      replace h := h.bind
      obtain ⟨ds, t', h1, h⟩ := h
      obtain ⟨rfl, hds⟩ := decls_sound m _ _ _ h1
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨rfl, .cons hd hds⟩

theorem Run.header {f : Unit → Ps β} (h : Run (header >>= f) t r b) :
    (∃ m t', t = .sym "module" :: .upper m :: t' ∧ Run (f ()) t' r b) ∨ Run (f ()) t r b := by
  replace h := h.bind
  obtain ⟨_, t', h1, h⟩ := h
  replace h1 := h1.tryS
  rcases h1 with ⟨t', rfl, h1⟩ | ⟨-, h1⟩
  · replace h1 := Run.upper h1
    obtain ⟨m, t', rfl, h1⟩ := h1
    obtain ⟨-, rfl⟩ := h1.ret
    exact .inl ⟨m, _, rfl, h⟩
  · obtain ⟨-, rfl⟩ := h1.ret; exact .inr h

theorem program_sound (h : Run (program n) t r ds) : Program t ds := by
  replace h := h.header
  rcases h with ⟨m, t', rfl, h⟩ | h
  · exact .named (decls_sound _ _ _ _ h).2
  · exact .plain (decls_sound _ _ _ _ h).2

/-! ## What is read is allowed: theorems -/

theorem wantN_sound : Sound (wantN w) (fun u _ => u = [.name w]) := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  split at h
  · next hx =>
    obtain ⟨_, rfl⟩ := h.ret
    exact ⟨[x], rfl, by simpa using hx⟩
  · exact h.notBad.elim

theorem side_sound : Sound (side n) SideR := by
  intro t r a h
  replace h := h.tryS
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · replace h := Run.snd (expr_sound n) h
    obtain ⟨c, u, t', rfl, hc, h⟩ := h
    replace h := h.want
    obtain ⟨t', rfl, h⟩ := h
    replace h := h.snd (expr_sound n)
    obtain ⟨e, v, t', rfl, he, h⟩ := h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := Run.snd (expr_sound n) h
      obtain ⟨b, w, t', rfl, hb, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .plain (.ite hc he hb)⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, by simp, .cond hc he⟩
  · replace h := Run.snd (expr_sound n) h
    obtain ⟨e, u, t', rfl, he, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨_, rfl, .plain he⟩

theorem Run.tryN {f : Bool → Ps β} (h : Run (tryN u >>= f) t r b) :
    (∃ t', t = .name u :: t' ∧ Run (f true) t' r b) ∨ (t.head? ≠ some (.name u) ∧ Run (f false) t r b) :=
  h.tryT

/-- The reader only takes tokens from the front. -/
abbrev Front (p : Ps α) : Prop := Sound p fun _ _ => True

theorem Front.ret (a : α) : Front (pure a : Ps α) := fun _ _ _ h => ⟨[], h.ret.2, trivial⟩
theorem Front.bind {p : Ps α} {f : α → Ps β} (hp : Front p) (hf : ∀ a, Front (f a)) :
    Front (p >>= f) := by
  intro t r b h
  replace h := h.snd hp
  obtain ⟨a, u, t', rfl, -, h⟩ := h
  obtain ⟨v, rfl, -⟩ := hf a _ _ _ h
  exact ⟨u ++ v, by simp, trivial⟩
theorem Sound.front {p : Ps α} (h : Sound p R) : Front p := fun _ _ _ g =>
  let ⟨u, h, _⟩ := h _ _ _ g; ⟨u, h, trivial⟩
theorem Front.line : Front line := fun t r _ ⟨_, _, h1, h2, h3⟩ => by
  cases h2; exact ⟨[], h1.symm.trans h3, trivial⟩
theorem Front.pop : Front pop := fun t r a h => by
  replace h : Run (LarkCheck.pop >>= pure) t r a := by simpa using h
  replace h := h.pop
  obtain ⟨x, t', rfl, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[x], rfl, trivial⟩
theorem Front.tryT : Front (tryT w) := fun t r a h => by
  replace h : Run (LarkCheck.tryT w >>= pure) t r a := by simpa using h
  replace h := h.tryT
  rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[w], rfl, trivial⟩
  · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[], rfl, trivial⟩
theorem Front.bad : Front (bad l w u : Ps α) := fun _ _ _ h => h.notBad.elim
theorem Front.deep : Front (deep : Ps α) := fun _ _ _ h => h.notDeep.elim
theorem Front.ite {p q : Ps α} [Decidable c] (hp : Front p) (hq : Front q) :
    Front (if c then p else q) := by split <;> assumption

macro "front" : tactic => `(tactic| repeat first
  | assumption
  | exact Front.ret _
  | exact Front.line
  | exact Front.pop
  | exact Front.tryT
  | exact Front.bad
  | exact Front.deep
  | exact want_sound.front
  | exact name_sound.front
  | exact (expr_sound _).front
  | exact (pattern_sound _).front
  | exact (sep_sound (expr_sound _) _).front
  | refine Front.bind ?_ fun _ => ?_
  | refine Front.ite ?_ ?_)

theorem armsPf_front (hP : Front P) : Front (armsPf P n) := by
  have : Front (armPf P n) := by unfold armPf; front
  have : Front (many (.sym "|") (armPf P n) n) := (many_sound this n).front
  unfold armsPf; front

theorem proof_front : ∀ n, Front (proof n)
  | 0 => .deep
  | n + 1 => by
    have h := proof_front n
    have h' : Front (armsPf (proof n) n) := armsPf_front h
    unfold proof tryN tryS
    front

theorem thm_sound : Sound (thm n) ThmR := by
  intro t r a h
  replace h := h.line
  obtain ⟨l, h⟩ := h
  replace h := h.snd wantN_sound
  obtain ⟨_, _, t', rfl, rfl, h⟩ := h
  replace h := h.name
  obtain ⟨x, t', rfl, h⟩ := h
  replace h := h.snd (params_sound (typ_sound n))
  obtain ⟨ps, p, t', rfl, hp, h⟩ := h
  replace h := h.want
  obtain ⟨t', rfl, h⟩ := h
  replace h := h.snd side_sound
  obtain ⟨⟨c, e⟩, u, t', rfl, hu, h⟩ := h
  replace h := h.want
  obtain ⟨t', rfl, h⟩ := h
  replace h := h.snd (expr_sound n)
  obtain ⟨e', v, t', rfl, hv, h⟩ := h
  replace h := h.snd wantN_sound
  obtain ⟨_, _, t', rfl, rfl, h⟩ := h
  replace h := h.snd (proof_front n)
  obtain ⟨pf, w, t', rfl, -, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h.ret
  exact ⟨_, by simp, .mk (w := w) hp hu hv⟩

theorem thms_sound : ∀ m, Sound (thms n m) ThmsR
  | 0 => fun _ _ _ h => h.notDeep.elim
  | m + 1 => by
    intro t r a h
    replace h := h.tryS
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · obtain ⟨rfl, rfl⟩ := h.ret; exact ⟨[_], rfl, .nil⟩
    · replace h := Run.snd thm_sound h
      obtain ⟨x, u, t', rfl, hx, h⟩ := h
      replace h := h.snd (thms_sound m)
      obtain ⟨xs, v, t', rfl, hxs, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact ⟨_, by simp, .cons hx hxs⟩

theorem withThms_sound : ∀ m t r a, Run (withThms n m) t r a → MixedR t a
  | 0 => fun _ _ _ h => h.notDeep.elim
  | m + 1 => by
    intro t r a h
    replace h := h.atEnd
    rcases h with ⟨rfl, h⟩ | h
    · obtain ⟨rfl, rfl⟩ := h.ret; exact .nil
    replace h := Run.tryS h
    rcases h with ⟨t', rfl, h⟩ | ⟨-, h⟩
    · replace h := Run.snd (thms_sound _) h
      obtain ⟨ts, u, t', rfl, hu, h⟩ := h
      replace h := h.bind
      obtain ⟨⟨ds, us⟩, t', h1, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact .thms hu (withThms_sound m _ _ _ h1)
    · replace h := Run.snd decl_sound h
      obtain ⟨d, u, t', rfl, hu, h⟩ := h
      replace h := h.bind
      obtain ⟨⟨ds, us⟩, t', h1, h⟩ := h
      obtain ⟨rfl, rfl⟩ := h.ret
      exact .decl hu (withThms_sound m _ _ _ h1)

theorem programT_sound (h : Run (programT n) t r a) : ProgramT t a := by
  replace h := h.header
  rcases h with ⟨m, t', rfl, h⟩ | h
  · exact .named (withThms_sound _ _ _ _ h)
  · exact .plain (withThms_sound _ _ _ _ h)

/-! ## What is allowed is read: the pieces -/

/-- `r` does not begin with any of these. -/
def Stop (ws : List String) (r : List Tok) : Prop := ∀ w ∈ ws, r.head? ≠ some (.sym w)

theorem Stop.mono (h : Stop ws r) (hs : ∀ w ∈ vs, w ∈ ws) : Stop vs r := fun w hw => h w (hs w hw)

/-- `u` is not empty and does not begin with any of these. -/
def Starts (ws : List String) (u : List Tok) : Prop := u ≠ [] ∧ Stop ws u

theorem Starts.append (h : Starts ws u) : Starts ws (u ++ v) := by
  obtain ⟨h1, h2⟩ := h
  cases u with
  | nil => exact absurd rfl h1
  | cons => exact ⟨by simp, by simpa [Stop] using h2⟩
theorem Starts.stop (h : Starts ws u) : Stop ws (u ++ v) := h.append.2
theorem Starts.mono (h : Starts ws u) (hs : ∀ w ∈ vs, w ∈ ws) : Starts vs u := ⟨h.1, h.2.mono hs⟩
theorem Starts.pos (h : Starts ws u) : 0 < u.length := List.length_pos_iff.2 h.1

/-- `p` reads all that `R` allows, up to `N` tokens, when `F` holds for what follows. -/
def Comp (p : Ps α) (R : List Tok → α → Prop) (F : List Tok → Prop) (N : Nat) : Prop :=
  ∀ u r a, R u a → u.length ≤ N → F r → Eats p (u ++ r) r a

theorem Eats.ret : Eats (pure a : Ps α) r r a := fun s h => ⟨s, rfl, h⟩

theorem Eats.bind {p : Ps α} {f : α → Ps β} (h : Eats p t t' a) (h' : Eats (f a) t' r b) :
    Eats (p >>= f) t r b := by
  intro s hs
  obtain ⟨s1, h1, h2⟩ := h s hs
  obtain ⟨s2, h3, h4⟩ := h' s1 h2
  exact ⟨s2, by simp only [Bind.bind, StateT.bind, Except.bind, h1]; exact h3, h4⟩

theorem Eats.line {f : Nat → Ps β} (h : ∀ l, Eats (f l) t r b) : Eats (line >>= f) t r b := by
  intro s hs
  obtain ⟨s', h1, h2⟩ := h _ s hs
  exact ⟨s', h1, h2⟩

theorem Eats.pop {f : Tok → Ps β} (h : Eats (f a) t r b) : Eats (pop >>= f) (a :: t) r b := by
  intro s hs
  cases s with
  | nil => cases hs
  | cons x s =>
    simp only [toks, List.map_cons, List.cons.injEq] at hs
    obtain ⟨rfl, hs⟩ := hs
    exact h s hs

theorem Eats.tryY {f : Bool → Ps β} (h : Eats (f true) t r b) : Eats (tryT w >>= f) (w :: t) r b := by
  refine .bind (a := true) (t' := t) (fun s hs => ?_) h
  cases s with
  | nil => cases hs
  | cons x s =>
    simp only [toks, List.map_cons, List.cons.injEq] at hs
    exact ⟨s, by simp [tryT, hs.1], hs.2⟩

theorem Eats.tryF {f : Bool → Ps β} (hw : t.head? ≠ some w) (h : Eats (f false) t r b) :
    Eats (tryT w >>= f) t r b := by
  refine .bind (a := false) (t' := t) (fun s hs => ?_) h
  cases s with
  | nil => exact ⟨[], rfl, hs⟩
  | cons x s => subst hs; exact ⟨x :: s, by simp_all [tryT], rfl⟩

theorem Eats.tryNo {f : Bool → Ps β} (hw : Stop ws t) (hm : w ∈ ws) (h : Eats (f false) t r b) :
    Eats (tryS w >>= f) t r b := .tryF (hw w hm) h

theorem Eats.want {f : Unit → Ps β} (h : Eats (f ()) t r b) : Eats (want w >>= f) (.sym w :: t) r b := by
  refine .bind (a := ()) (t' := t) (.line fun l => .pop ?_) h
  simp only [beq_self_eq_true, ite_true]; exact .ret

theorem Eats.name {f : String → Ps β} (h : Eats (f x) t r b) : Eats (name >>= f) (.name x :: t) r b :=
  .bind (a := x) (t' := t) (.line fun _ => .pop .ret) h

theorem Eats.upper {f : String → Ps β} (h : Eats (f x) t r b) :
    Eats (upper >>= f) (.upper x :: t) r b :=
  .bind (a := x) (t' := t) (.line fun _ => .pop .ret) h

macro "len" : tactic => `(tactic|
  (try simp only [List.length_cons, List.length_append, List.length_nil, List.length_map] at *) <;> omega)
macro "norm" : tactic => `(tactic|
  simp only [List.cons_append, List.append_assoc, List.nil_append])
macro "stop" : tactic => `(tactic| simp_all [Stop])

theorem sep_comp {p : Ps α} (hp : Comp p R (Stop ws) N) (hc : "," ∉ ws) (h : Sep R u xs) :
    ∀ n r, u.length < n → u.length ≤ N → Stop ("," :: ws) r → Eats (sep p n) (u ++ r) r xs := by
  induction h with
  | one h =>
    intro n r h1 h2 h3
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact .bind (hp _ _ _ h h2 (h3.mono (by simp_all))) (.tryNo h3 (by simp) .ret)
  | more h _ ih =>
    intro n r h1 h2 h3
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    norm
    exact .bind (hp _ _ _ h (by len) (by simp only [Stop]; intro w hw; simp; rintro rfl; exact hc hw))
      (.tryY (.bind (ih n r (by len) (by len) h3) .ret))

theorem many_comp {p : Ps α} (hp : Comp p R (Stop ws) N) (hc : w ∉ ws) (h : Many (.sym w) R u xs) :
    ∀ n r, u.length < n → u.length ≤ N → Stop (w :: ws) r →
      Eats (many (.sym w) p n) (u ++ r) r xs := by
  induction h with
  | nil =>
    intro n r h1 h2 h3
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact .tryNo h3 (by simp) .ret
  | cons h hm ih =>
    intro n r h1 h2 h3
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    norm
    refine .tryY (.bind (hp _ _ _ h (by len) ?_) (.bind (ih n r (by len) (by len) h3) .ret))
    cases hm with
    | nil => exact h3.mono (by simp_all)
    | cons => simp only [Stop]; intro w hw; simp; rintro rfl; exact hc hw

theorem many_none {p : Ps α} (hr : Stop ws r) (hw : w ∈ ws) (hn : 0 < n) :
    Eats (many (.sym w) p n) r r [] := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact .tryNo hr hw .ret

theorem pattern_comp : ∀ n, Comp (pattern n) PatR (Stop ["("]) n
  | 0 => by intro u r a h hn; cases h <;> len
  | n + 1 => by
    intro u r a h hn hr
    unfold pattern
    refine .line fun l => ?_
    cases h with
    | negInt | negFlt => exact .pop (.line fun _ => .pop .ret)
    | con0 => exact .pop (.tryNo hr (by simp) .ret)
    | con h =>
      norm
      exact .pop (.tryY (.bind (sep_comp (pattern_comp n) (by simp) h _ _ (by len) (by len) (by stop))
        (.want .ret)))
    | group h =>
      norm
      exact .pop (.bind (sep_comp (pattern_comp n) (by simp) h _ _ (by len) (by len) (by stop))
        (.want .ret))
    | _ => exact .pop .ret

/-! ## What is allowed is read: expressions and types -/

theorem oper1_yes (h : ops.lookup s = some o) : Eats (oper1 ops) (.sym s :: r) r (some o) := by
  intro t ht
  cases t with
  | nil => cases ht
  | cons x t =>
    obtain ⟨x, l⟩ := x
    simp only [toks, List.map_cons, List.cons.injEq] at ht
    obtain ⟨rfl, ht⟩ := ht
    exact ⟨t, by simp [oper1, h], ht⟩

theorem oper1_no (h : Stop (ops.map (·.1)) r) : Eats (oper1 ops) r r none := by
  intro t ht
  subst ht
  refine ⟨t, ?_, rfl⟩
  unfold oper1
  split
  · next s l ts =>
    split
    · next o ho =>
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 ho
      exact absurd rfl (h s (by simp))
    · rfl
  · rfl

theorem left_comp {p : Ps Ex} (hp : Comp p R (Stop ws) N) (hb : ∀ u e, R u e → Starts bs u)
    (ho : ∀ x ∈ ops, ops.lookup x.1 = some x.2 ∧ x.1 ∉ ws) (hn : N ≤ n) :
    Comp (left p ops n) (Left R ops) (Stop (ws ++ ops.map (·.1))) N := by
  have key : ∀ u e, Left R ops u e → u.length ≤ N → ∃ k, k < u.length ∧
      ∀ m r r' b, Stop ws r → Eats (leftGo p ops m e) r r' b →
        Eats (p >>= leftGo p ops (m + k)) (u ++ r) r' b := by
    intro u e h
    induction h with
    | one h => exact fun hl => ⟨0, (hb _ _ h).pos, fun m r r' b hr h' => .bind (hp _ _ _ h hl hr) h'⟩
    | op _ hs h ih =>
      intro hl
      obtain ⟨k, hk, ih⟩ := ih (by len)
      refine ⟨k + 1, by len, fun m r r' b hr h' => ?_⟩
      have := ho _ hs
      norm
      have := ih (m + 1) (.sym _ :: _) r' b (by intro w hw; simp; rintro rfl; exact this.2 hw)
        (.bind (oper1_yes this.1) (.bind (hp _ _ _ h (by len) hr) h'))
      rwa [Nat.add_right_comm] at this
  intro u r e h hl hr
  obtain ⟨k, hk, h⟩ := key u e h hl
  have := h (n - k - 1 + 1) r r e (hr.mono (by simp_all)) (.bind (oper1_no (hr.mono (by simp_all))) .ret)
  rwa [show n - k - 1 + 1 + k = n by omega] at this

theorem left_starts (hb : ∀ u e, R u e → Starts bs u) (h : Left R ops u e) : Starts bs u := by
  induction h with
  | one h => exact hb _ _ h
  | op _ _ _ ih => exact ih.append

theorem atomR_starts (h : AtomR Se u e) :
    Starts [")", "let", "if", "match", "fn", "-", "not"] u := by
  cases h <;> simp [Starts, Stop]

theorem callR_starts (h : CallR Se u e) :
    Starts [")", "let", "if", "match", "fn", "-", "not"] u := by
  induction h with
  | atom h => exact atomR_starts h
  | call _ _ ih => exact ih.append

theorem unaryR_starts (h : UnaryR Se u e) : Starts [")", "let", "if", "match", "fn"] u := by
  cases h with
  | call h => exact (callR_starts h).mono (by simp_all)
  | _ => simp [Starts, Stop]

theorem ops_starts (h : Left (Left (Left (Left (Left (UnaryR Se) o₁) o₂) o₃) o₄) o₅ u e) :
    Starts [")", "let", "if", "match", "fn"] u :=
  left_starts (fun _ _ => left_starts fun _ _ => left_starts fun _ _ => left_starts fun _ _ =>
    left_starts fun _ _ => unaryR_starts) h

theorem sentence_starts (h : Sentence u e) : Starts [")"] u := by
  cases h with
  | ops h => exact (ops_starts h).mono (by simp_all)
  | _ => simp [Starts, Stop]

theorem atomTR_starts (h : AtomTR Se St u e) : Starts [")", "|", "for"] u := by
  cases h <;> simp [Starts, Stop]

theorem typR_starts (h : TypR u e) : Starts [")", "|", "for"] u := by
  cases h with
  | atom h => exact atomTR_starts h
  | fn h => exact (atomTR_starts h).append

/-- What may not follow an expression. -/
abbrev exS : List String :=
  ["(", "()"] ++ mulOps.map (·.1) ++ addOps.map (·.1) ++ cmpOps.map (·.1) ++ andOps.map (·.1) ++
    orOps.map (·.1)
/-- What may not follow a type. -/
abbrev tyS : List String := ["->", "("]

section
variable {E : Ps Ex} {T : Ps Typ} (hE : Comp E Sentence (Stop exS) n) (hT : Comp T TypR (Stop tyS) n)
include hE

theorem argsR_comp (h : ArgsR Sentence u as) (hu : u.length ≤ n + 1) {f : List Ex → Ps β}
    (h' : Eats (f as) r r' b) (hne : u ≠ [.sym "()"]) :
    ∃ v, u = .sym "(" :: v ∧ Eats (argsR E (n + 1) >>= f) (v ++ r) r' b := by
  cases h with
  | unit => exact absurd rfl hne
  | none => exact ⟨_, rfl, .bind (.tryY .ret) h'⟩
  | @some u _ h =>
    refine ⟨_, rfl, .bind (t' := r) ?_ h'⟩
    norm
    have hs : Starts [")"] u := by
      cases h with
      | one h => exact sentence_starts h
      | more h => exact (sentence_starts h).append
    exact .tryNo hs.stop (by simp) (.bind (sep_comp hE (by decide) h _ _ (by len) (by len)
      (by simp [Stop, mulOps, addOps, cmpOps, andOps, orOps])) (.want .ret))

theorem atom_comp : Comp (atom E (n + 1)) (AtomR Sentence) (fun _ => True) (n + 1) := by
  intro u r a h hn _
  unfold atom
  refine .line fun l => ?_
  cases h with
  | group h =>
    norm
    exact .pop (.bind (sep_comp hE (by decide) h _ _ (by len) (by len)
      (by simp [Stop, mulOps, addOps, cmpOps, andOps, orOps])) (.want .ret))
  | _ => exact .pop .ret

theorem calls_comp : ∀ u e, CallR Sentence u e → u.length ≤ n + 1 → ∃ k, k < u.length ∧
    ∀ m r r' b, Eats (calls E (n + 1) m e) r r' b →
      Eats (atom E (n + 1) >>= calls E (n + 1) (m + k)) (u ++ r) r' b := by
  intro u e h
  induction h with
  | atom h =>
    exact fun hl => ⟨0, (atomR_starts h).pos, fun m r r' b h' => .bind (atom_comp hE _ _ _ h hl trivial) h'⟩
  | @call u f v as hf h ih =>
    intro hl
    obtain ⟨k, hk, ih⟩ := ih (by len)
    have hv : 0 < v.length := by cases h <;> simp
    refine ⟨k + 1, by len, fun m r r' b h' => ?_⟩
    norm
    have := ih (m + 1) (v ++ r) r' b (by
      have hc : (v = [.sym "()"] ∧ as = []) ∨ v ≠ [.sym "()"] := by cases h <;> simp
      rcases hc with ⟨rfl, rfl⟩ | hne
      · exact .tryY h'
      · obtain ⟨w, rfl, h1⟩ := argsR_comp hE h (by len) (f := fun as => calls E (n + 1) m (.app f as)) h' hne
        exact .tryNo (ws := ["()"]) (by simp [Stop]) (by simp) (.tryY h1))
    rwa [Nat.add_right_comm] at this

theorem unary_comp : ∀ m, m ≤ n + 1 → Comp (unary E (n + 1) m) (UnaryR Sentence) (Stop ["(", "()"]) m
  | 0, _ => by intro u r a h hn; have := (unaryR_starts h).pos; omega
  | m + 1, hm => by
    intro u r a h hn hr
    cases h with
    | neg h => exact .tryY (.bind (unary_comp m (by omega) _ _ _ h (by len) hr) .ret)
    | not h =>
      exact .tryNo (ws := ["-"]) (by simp [Stop]) (by simp)
        (.tryY (.bind (unary_comp m (by omega) _ _ _ h (by len) hr) .ret))
    | call h =>
      have hs := (callR_starts h).stop (v := r)
      obtain ⟨k, hk, h⟩ := calls_comp hE _ _ h (by omega)
      have := h (n - k + 1) r r a (.tryNo hr (by simp) (.tryNo hr (by simp) .ret))
      rw [show n - k + 1 + k = n + 1 by omega] at this
      exact .tryNo hs (by simp) (.tryNo hs (by simp) this)

theorem orE_comp : Comp (orE E (n + 1)) (Left (Left (Left (Left (Left (UnaryR Sentence)
    mulOps) addOps) cmpOps) andOps) orOps) (Stop exS) (n + 1) := by
  refine left_comp (left_comp (left_comp (left_comp (left_comp (unary_comp hE _ (Nat.le_refl _))
    (fun _ _ => unaryR_starts) (by decide) (Nat.le_refl _))
    (fun _ _ => left_starts fun _ _ => unaryR_starts) (by decide) (Nat.le_refl _))
    (fun _ _ => left_starts fun _ _ => left_starts fun _ _ => unaryR_starts) (by decide) (Nat.le_refl _))
    (fun _ _ => left_starts fun _ _ => left_starts fun _ _ => left_starts fun _ _ => unaryR_starts)
    (by decide) (Nat.le_refl _))
    (fun _ _ => left_starts fun _ _ => left_starts fun _ _ => left_starts fun _ _ =>
      left_starts fun _ _ => unaryR_starts) (by decide) (Nat.le_refl _)

theorem arm_comp : Comp (arm E (n + 1)) (ArmR Sentence) (Stop exS) (n + 1) := by
  intro u r a h hn hr
  cases h with
  | mk hp he =>
    norm
    exact .bind (pattern_comp _ _ _ _ hp (by len) (by simp [Stop])) (.want
      (.bind (hE _ _ _ he (by len) hr) .ret))

include hT in
theorem atomT_comp (h : AtomTR Sentence TypR u a) (hm : u.length ≤ m) (hn : u.length ≤ n + 1)
    (hr : ∀ c, u = [.upper c] → r.head? ≠ some (.sym "(")) :
    Eats (atomT E T m) (u ++ r) r a := by
  unfold atomT
  refine .line fun l => ?_
  cases h with
  | con0 => exact .pop (.tryF (hr _ rfl) .ret)
  | con h =>
    norm
    exact .pop (.tryY (.bind (sep_comp hT (by simp) h _ _ (by len) (by len) (by simp [Stop]))
      (.want .ret)))
  | group h =>
    norm
    exact .pop (.bind (sep_comp hT (by simp) h _ _ (by len) (by len) (by simp [Stop])) (.want .ret))
  | refine h1 h2 =>
    norm
    exact .pop (.name (.want (.bind (hT _ _ _ h1 (by len) (by simp [Stop])) (.want
      (.bind (hE _ _ _ h2 (by len) (by simp [Stop, mulOps, addOps, cmpOps, andOps, orOps]))
        (.want .ret))))))
  | _ => exact .pop .ret

omit hE
include hT

theorem optTyp_comp : Comp (optTyp T) (OptR TypR) (Stop (":" :: tyS)) (n + 1) := by
  intro u r a h hn hr
  cases h with
  | none => exact .tryNo hr (by simp) .ret
  | some h => exact .tryY (.bind (hT _ _ _ h (by len) (hr.mono (by simp_all))) .ret)

theorem param_comp : Comp (param T) (ParamR TypR) (Stop (":" :: tyS)) (n + 1) := by
  intro u r a h hn hr
  cases h with
  | wild => exact .tryY .ret
  | name h =>
    exact .tryNo (ws := ["_"]) (by simp [Stop]) (by simp)
      (.name (.bind (optTyp_comp hT _ _ _ h (by len) hr) .ret))

theorem params_comp (h : ParamsR TypR u ps) (hm : u.length ≤ m) (hn : u.length ≤ n + 1) :
    Eats (params T m) (u ++ r) r ps := by
  cases h with
  | unit => exact .tryY .ret
  | none => exact .tryNo (ws := ["()"]) (by simp [Stop]) (by simp) (.want (.tryY .ret))
  | @some u ps h =>
    norm
    have hs : Starts [")"] u := by
      cases h with
      | one h => cases h <;> simp [Starts, Stop]
      | more h => cases h <;> simp [Starts, Stop]
    exact .tryNo (ws := ["()"]) (by simp [Stop]) (by simp) (.want (.tryNo hs.stop (by simp)
      (.bind (sep_comp (param_comp hT) (by simp) h _ _ (by len) (by len) (by simp [Stop])) (.want .ret))))
end

theorem both_comp : ∀ n, Comp (expr n) Sentence (Stop exS) n ∧ Comp (typ n) TypR (Stop tyS) n
  | 0 => ⟨fun _ _ _ h hn => by have := (sentence_starts h).pos; omega,
      fun _ _ _ h hn => by have := (typR_starts h).pos; omega⟩
  | n + 1 => by
    obtain ⟨hE, hT⟩ := both_comp n
    constructor
    · intro u r a h hn hr
      unfold expr
      have st : ∀ {s : String} {t}, s ∉ exS → Stop exS (.sym s :: t) := by
        intro s t h w hw; simp; rintro rfl; exact h hw
      cases h with
      | letE h1 h2 h3 =>
        norm
        exact .tryY (.name (.bind (optTyp_comp hT _ _ _ h1 (by len) (by simp [Stop])) (.want
          (.bind (hE _ _ _ h2 (by len) (st (by decide))) (.want
            (.bind (hE _ _ _ h3 (by len) hr) .ret))))))
      | ite h1 h2 h3 =>
        norm
        exact .tryNo (ws := ["let"]) (by simp [Stop]) (by simp) (.tryY
          (.bind (hE _ _ _ h1 (by len) (st (by decide))) (.want
            (.bind (hE _ _ _ h2 (by len) (st (by decide))) (.want
              (.bind (hE _ _ _ h3 (by len) hr) .ret))))))
      | matchE h1 h2 =>
        norm
        exact .tryNo (ws := ["let", "if"]) (by simp [Stop]) (by simp) (.tryNo (ws := ["let", "if"])
          (by simp [Stop]) (by simp) (.tryY (.bind (hE _ _ _ h1 (by len) (st (by decide))) (.want
            (.bind (many_comp (arm_comp hE) (by decide) h2 _ _ (by len) (by len)
              (by simp [Stop, mulOps, addOps, cmpOps, andOps, orOps])) (.want .ret))))))
      | lam h1 h2 =>
        norm
        have hs : ∀ t, Stop ["let", "if", "match"] (.sym "fn" :: t) := by simp [Stop]
        exact .tryNo (hs _) (by simp) (.tryNo (hs _) (by simp) (.tryNo (hs _) (by simp) (.tryY
          (.bind (params_comp hT h1 (by len) (by len)) (.want
            (.bind (hE _ _ _ h2 (by len) hr) .ret))))))
      | ops h =>
        have hs := (ops_starts h).stop (v := r)
        exact .tryNo hs (by simp) (.tryNo hs (by simp) (.tryNo hs (by simp) (.tryNo hs (by simp)
          (orE_comp hE _ _ _ h hn hr))))
    · intro u r a h hn hr
      unfold typ
      cases h with
      | atom h =>
        exact .bind (atomT_comp hE hT h hn hn fun _ _ => hr _ (by simp)) (.tryNo hr (by simp) .ret)
      | fn h1 h2 =>
        norm
        exact .bind (atomT_comp hE hT h1 (by len) (by len) (by simp)) (.tryY
          (.bind (hT _ _ _ h2 (by len) hr) .ret))

theorem expr_comp (n : Nat) : Comp (expr n) Sentence (Stop exS) n := (both_comp n).1
theorem typ_comp (n : Nat) : Comp (typ n) TypR (Stop tyS) n := (both_comp n).2

/-! ## What is allowed is read: declarations -/

/-- What may not follow a declaration. -/
abbrev declS : List String := ["|", "of", ",", "exposing"] ++ tyS ++ exS

theorem namesR_comp (hr : ∀ x, r.head? ≠ some (.name x)) : ∀ (xs : List String) n, xs.length < n →
    Eats (namesR n) (xs.map .name ++ r) r xs
  | _, 0, h => by omega
  | [], n + 1, _ => by
    intro s hs
    refine ⟨s, ?_, hs⟩
    unfold namesR
    split
    · next x l s => subst hs; exact absurd rfl (hr x)
    · rfl
  | x :: xs, n + 1, h => by
    intro s hs
    cases s with
    | nil => cases hs
    | cons y s =>
      obtain ⟨y, l⟩ := y
      simp only [toks, List.map_cons, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      exact (Eats.bind (f := fun xs => pure (x :: xs)) (namesR_comp hr xs n (by len)) .ret) s hs

theorem bounds_comp (h : BoundsR u b) (hn : u.length ≤ n) (hr : Stop ["["] r) :
    Eats (bounds n) (u ++ r) r b := by
  cases h with
  | none => exact .tryNo hr (by simp) .ret
  | some h =>
    norm
    refine .tryY (.bind (sep_comp (ws := []) (N := n) ?_ (by simp) h _ _ (by len) (by len)
      (by simp [Stop])) (.want .ret))
    rintro u r a ⟨c, x, rfl⟩ - -
    exact .upper (.name .ret)

theorem constr_comp : Comp (constr (typ n) n) ConstrR (Stop ("of" :: "," :: tyS)) n := by
  intro u r a h hn hr
  cases h with
  | plain => exact .upper (.tryNo hr (by simp) .ret)
  | of h =>
    exact .upper (.tryY (.bind (sep_comp (typ_comp n) (by simp) h _ _ (by len) (by len)
      (hr.mono (by simp_all))) .ret))

theorem exposed_comp : Comp exposed ExposedR (Stop []) n := by
  intro u r a h _ _
  cases h <;> exact .line fun _ => .pop .ret

theorem method_comp : Comp (method (typ n)) MethodR (Stop tyS) n := by
  intro u r a h hn hr
  cases h with
  | mk h => exact .name (.want (.bind (typ_comp n _ _ _ h (by len) hr) .ret))

theorem methodI_comp : Comp (methodI (expr n) (typ n) n) MethodIR (Stop exS) n := by
  intro u r a h hn hr
  cases h with
  | mk h1 h2 =>
    norm
    exact .name (.bind (params_comp (typ_comp n) h1 (by len) (by len)) (.want (.bind (expr_comp n _ _ _ h2 (by len) hr) .ret)))

theorem heads_comp (h : HeadsR u) : ∀ m, u.length < m → u.length ≤ n →
    Eats (heads (atomT (expr n) (typ n) n) m) (u ++ .sym "for" :: r) r () := by
  induction h with
  | nil =>
    intro m hm _
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .tryY .ret
  | @cons u t v h hv hs ih =>
    intro m hm hn
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hu := atomTR_starts h
    have := hu.pos
    norm
    refine .tryNo hu.stop (by simp) (.bind (atomT_comp (expr_comp n) (typ_comp n) h (by len) (by len)
      fun c hc => ?_) (ih m (by len) (by len)))
    have := hs c hc
    cases v <;> simp_all

theorem body_comp : Comp (body n) DeclR (Stop declS) n := by
  intro u r a h hn hr
  have st : ∀ {s : String} {t}, s ∉ exS → Stop exS (.sym s :: t) := by
    intro s t h w hw; simp; rintro rfl; exact h hw
  have he : Stop exS r := hr.mono (by simp only [declS, List.mem_append]; exact fun _ h => .inr h)
  have ht : Stop tyS r := hr.mono (by
    simp only [declS, List.mem_append]; exact fun _ h => .inl (.inr h))
  unfold body
  refine .line fun l => ?_
  cases h with
  | @fn b b' u ps t r v e f h1 h2 h3 h4 =>
    norm
    have hs : Starts ["["] u := by cases h2 <;> simp [Starts, Stop]
    exact .pop (.name (.bind (bounds_comp h1 (by len) hs.stop) (.bind (params_comp (typ_comp n) h2
      (by len) (by len)) (.bind (optTyp_comp (typ_comp n) _ _ _ h3 (by len) (by simp [Stop])) (.want
        (.bind (expr_comp n _ _ _ h4 (by len) he) .ret))))))
  | letD h1 h2 =>
    norm
    exact .pop (.name (.bind (optTyp_comp (typ_comp n) _ _ _ h1 (by len) (by simp [Stop])) (.want
      (.bind (expr_comp n _ _ _ h2 (by len) he) .ret))))
  | alias h =>
    norm
    exact .pop (.upper (.bind (namesR_comp (by simp) _ _ (by len)) (.want
      (.bind (many_none (typR_starts h).stop (by simp) (by len))
        (.bind (typ_comp n _ _ _ h (by len) ht) .ret)))))
  | @data u cs c xs h hne =>
    norm
    have : cs.isEmpty = false := by cases cs <;> simp_all
    refine .pop (.upper (.bind (namesR_comp (by simp) _ _ (by len)) (.want
      (.bind (many_comp (constr_comp (n := n)) (by simp) h _ _ (by len) (by len) (hr.mono (by simp_all))) ?_))))
    simp only [this]; exact .ret
  | import0 => exact .pop (.upper (.tryNo hr (by simp) .ret))
  | «import» h =>
    norm
    exact .pop (.upper (.tryY (.want (.bind (sep_comp (exposed_comp (n := n)) (by simp) h _ _ (by len)
      (by len) (by simp [Stop])) (.want .ret)))))
  | trait h =>
    norm
    exact .pop (.upper (.bind (namesR_comp (by simp) _ _ (by len)) (.want (.want
      (.bind (many_comp method_comp (by simp) h _ _ (by len) (by len) (by simp [Stop])) (.want .ret))))))
  | impl h1 h2 h3 =>
    norm
    exact .pop (.upper (.bind (heads_comp h1 _ (by len) (by len)) (.bind (atomT_comp (expr_comp n)
      (typ_comp n) h2 (by len) (by len) (by simp)) (.want (.want
        (.bind (many_comp methodI_comp (by decide) h3 _ _ (by len) (by len)
          (by simp [Stop, mulOps, addOps, cmpOps, andOps, orOps])) (.want .ret)))))))
  | measure h1 h2 h3 =>
    norm
    exact .pop (.name (.bind (params_comp (typ_comp n) h1 (by len) (by len)) (.want
      (.bind (typ_comp n _ _ _ h2 (by len) (by simp [Stop])) (.want
        (.bind (expr_comp n _ _ _ h3 (by len) he) .ret))))))

theorem declR_starts (h : DeclR u d) : Starts ("export" :: "module" :: declS) u := by
  cases h <;> simp [Starts, Stop, mulOps, addOps, cmpOps, andOps, orOps]

theorem exportR_starts (h : ExportR u d) : Starts ("module" :: declS) u := by
  cases h with
  | plain h => exact (declR_starts h).mono (by simp_all)
  | _ => simp [Starts, Stop, mulOps, addOps, cmpOps, andOps, orOps]

theorem decl_comp : Comp (decl n) ExportR (Stop declS) n := by
  intro u r a h hn hr
  cases h with
  | plain h => exact .tryNo (declR_starts h).stop (by simp) (body_comp _ _ _ h hn hr)
  | «export» h => exact .tryY (body_comp _ _ _ h (by len) hr)

theorem declsR_starts (h : DeclsR u ds) : Starts ("module" :: declS) u := by
  cases h with
  | nil => simp [Starts, Stop]
  | cons h => exact (exportR_starts h).append

theorem atEnd_yes : Eats atEnd [.eof] [.eof] true := by
  intro s hs
  refine ⟨s, ?_, hs⟩
  rcases s with _ | ⟨⟨t, l⟩, _ | _⟩ <;> simp_all [atEnd]

theorem atEnd_no (h : t ≠ [.eof]) : Eats atEnd t t false := by
  intro s hs
  refine ⟨s, ?_, hs⟩
  unfold atEnd
  split <;> simp_all

theorem decls_comp (h : DeclsR u ds) : ∀ m, u.length ≤ m → u.length ≤ n →
    Eats (decls n m) u [.eof] ds := by
  induction h with
  | nil =>
    intro m hm _
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by len⟩
    exact .bind atEnd_yes .ret
  | @cons u d v ds h hv ih =>
    intro m hm hn
    have h1 := (exportR_starts h).pos
    have h2 := (declsR_starts hv).pos
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by len⟩
    exact .bind (atEnd_no (by intro h; have := congrArg List.length h; len))
      (.bind (decl_comp _ _ _ h (by len) ((declsR_starts hv).2.mono (by simp_all)))
        (.bind (ih m (by len) (by len)) .ret))

theorem program_comp (h : Program t ds) (hn : t.length ≤ n) : Eats (program n) t [.eof] ds := by
  cases h with
  | plain h =>
    exact .bind (t' := t) (a := ()) (.tryNo (declsR_starts h).2 (by simp) .ret) (decls_comp h _ hn hn)
  | named h =>
    exact .bind (a := ()) (.tryY (.upper .ret)) (decls_comp h _ (by len) (by len))

/-- The reader gives `ds` for some tokens exactly when the grammar says that they write `ds`. -/
theorem program_iff : (∃ s, program ts.length ts = .ok (ds, s)) ↔ Program (toks ts) ds := by
  constructor
  · rintro ⟨s, h⟩
    exact program_sound ⟨ts, s, rfl, h, rfl⟩
  · intro h
    obtain ⟨s, h, -⟩ := program_comp h (n := ts.length) (by simp) ts rfl
    exact ⟨s, h⟩

/-- Tokens can only be read in one way. -/
theorem Program.unique (h : Program t ds) (h' : Program t ds') : ds = ds' := by
  obtain ⟨s, h1, -⟩ := program_comp h (Nat.le_refl _) (t.map (·, 0)) (by simp [toks, Function.comp_def])
  obtain ⟨s', h2, -⟩ := program_comp h' (Nat.le_refl _) (t.map (·, 0)) (by simp [toks, Function.comp_def])
  rw [h1] at h2; cases h2; rfl

/-! ## Tokens -/

theorem span_eq (p : α → Bool) (l : List α) : l.span p = (l.takeWhile p, l.dropWhile p) := by
  have key : ∀ l acc, List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p) := by
    intro l
    induction l with
    | nil => simp [List.span.loop]
    | cons x l ih => intro acc; cases h : p x <;> simp [List.span.loop, h, ih]
  simp [List.span, key]

theorem comment_sound (h : comment l d cs = .ok (l', cs')) : ∃ u, cs = u ++ cs' ∧ CommentR d u := by
  fun_induction comment l d cs with
  | case1 => cases h; exact ⟨[], rfl, .done⟩
  | case2 _ _ _ ih => obtain ⟨u, rfl, hu⟩ := ih h; exact ⟨_, rfl, .close hu⟩
  | case3 _ _ _ ih => obtain ⟨u, rfl, hu⟩ := ih h; exact ⟨_, rfl, .open hu⟩
  | case4 _ _ _ ih => obtain ⟨u, rfl, hu⟩ := ih h; exact ⟨_, rfl, .char (by simp) (by simp) hu⟩
  | case5 _ _ _ _ h1 h2 _ ih =>
    obtain ⟨u, rfl, hu⟩ := ih h
    refine ⟨_, rfl, .char ?_ ?_ hu⟩ <;> intro v hv <;> cases hv <;> simp_all
  | case6 => cases h

theorem string_sound (h : string l acc cs = .ok (s, l', cs')) :
    ∃ u w, cs = u ++ cs' ∧ StringR u w ∧ s = String.ofList (acc.reverse ++ w) := by
  fun_induction string l acc cs with
  | case1 => cases h; exact ⟨['"'], [], rfl, .done, by simp⟩
  | case2 _ _ c _ _ ih =>
    obtain ⟨u, w, rfl, hu, rfl⟩ := ih h
    exact ⟨_, _, rfl, .esc hu, by simp [escaped]; rfl⟩
  | case3 => cases h
  | case4 _ _ c cs h1 h2 ih =>
    have hc : c ≠ '\\' := by
      rintro rfl
      cases cs with
      | nil => simp [string] at h
      | cons c cs => exact h2 c cs rfl rfl
    obtain ⟨u, w, rfl, hu, rfl⟩ := ih h
    exact ⟨_, _, rfl, .char (fun h => h1 h) hc hu, by simp⟩

theorem longest_span (h : ∃ c cs', cs = c :: cs' ∧ p c) :
    Longest p (cs.takeWhile p) (cs.dropWhile p) := by
  obtain ⟨c, cs', rfl, hc⟩ := h
  refine ⟨by simp [hc], fun x hx => ?_, fun x hx => ?_⟩
  · exact List.all_eq_true.1 List.all_takeWhile x hx
  · have := List.head?_dropWhile_not p (c :: cs')
    rw [hx] at this; simpa using this

theorem digits_front (h : Longest digit d v) (w : List Char) (hw : w = d ++ v) :
    ∃ c cs, w = c :: cs ∧ digit c := by
  obtain ⟨h1, h2, -⟩ := h
  cases d with
  | nil => exact absurd rfl h1
  | cons c d => exact ⟨c, _, hw, h2 c (by simp)⟩

theorem expo_sound (h : expo cs = .ok (e, cs')) :
    (e = [] ∧ cs' = cs ∧ ∀ e w, ExpoR e w → cs ≠ e ++ w) ∨ (e ≠ [] ∧ cs = e ++ cs' ∧ ExpoR e cs') := by
  cases cs with
  | nil => cases h; exact .inl ⟨rfl, rfl, by rintro _ _ ⟨⟩; simp⟩
  | cons c cs =>
    simp only [expo, span_eq] at h
    split at h
    · next hc =>
      have hc : c = 'e' ∨ c = 'E' := by simpa using hc
      have key : ∀ s w, (s = [] ∨ s = ['+'] ∨ s = ['-']) → cs = s ++ w →
          (∀ s' d v, (s' = [] ∨ s' = ['+'] ∨ s' = ['-']) → Longest digit d v → cs = s' ++ d ++ v → s' = s) →
          (if (w.takeWhile digit).isEmpty = true then .ok ([], c :: cs)
            else .ok (c :: s ++ w.takeWhile digit, w.dropWhile digit) : Err _) = .ok (e, cs') →
          (e = [] ∧ cs' = c :: cs ∧ ∀ e w, ExpoR e w → c :: cs ≠ e ++ w) ∨
            (e ≠ [] ∧ c :: cs = e ++ cs' ∧ ExpoR e cs') := by
        intro s w hs hcs hu h
        split at h
        · next hd =>
          cases h
          refine .inl ⟨rfl, rfl, ?_⟩
          rintro _ v ⟨_, hs', hl⟩ heq
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain rfl := hu _ _ v hs' hl heq.2
          obtain ⟨x, xs, rfl, hx⟩ := digits_front hl w (by simpa [hcs] using heq.2)
          simp [hx] at hd
        · next hd =>
          cases h
          refine .inr ⟨by simp, by simp [hcs], .mk hc hs (longest_span ?_)⟩
          cases w with
          | nil => simp at hd
          | cons x xs => by_cases hx : digit x <;> simp_all
      have nd : ∀ x xs d v, Longest digit d v → x :: xs = d ++ v → digit x := by
        intro x xs d v h hx
        obtain ⟨c, cs, h1, h2⟩ := digits_front h _ hx
        cases h1; exact h2
      split at h <;> dsimp only at h
      · refine key ['+'] _ (by simp) rfl ?_ h
        rintro s' d v (rfl | rfl | rfl) hl heq
        · exact absurd (nd _ _ _ _ hl heq) (by decide)
        · rfl
        · simp at heq
      · refine key ['-'] _ (by simp) rfl ?_ h
        rintro s' d v (rfl | rfl | rfl) hl heq
        · exact absurd (nd _ _ _ _ hl heq) (by decide)
        · simp at heq
        · rfl
      · next h1 h2 =>
        refine key [] _ (by simp) rfl ?_ h
        rintro s' d v (rfl | rfl | rfl) hl heq
        · rfl
        · exact absurd heq (h1 _)
        · exact absurd heq (h2 _)
    · next hc =>
      cases h
      refine .inl ⟨rfl, rfl, ?_⟩
      rintro _ _ ⟨he, _, _⟩ heq
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      simp at hc; exact he.elim hc.1 hc.2

theorem upperC_keyword (h : upperC c) : String.ofList (c :: u) ∉ keywords := by
  intro hk
  have : ∀ k ∈ keywords, ∀ c, k.toList.head? = some c → upperC c = false := by decide
  have := this _ hk c (by simp)
  simp_all

theorem token_sound {thm : Bool} (h : token thm l cs = .ok (t, l', cs')) (ht : Text thm cs' ts) :
    Text thm cs (t.toList ++ ts) := by
  unfold token at h
  split at h
  · cases h; exact ht
  · cases h; exact .blank (by simp) ht
  · cases h; exact .blank (by simp) ht
  · cases h; exact .blank (by simp) ht
  · cases h; exact .blank (by simp) ht
  · split at h
    · next hb => cases h; exact .token (.thmsOpen hb) ht
    · next hb =>
      simp only [Bind.bind, Except.bind] at h
      split at h
      · cases h
      · next v hv =>
        cases h
        obtain ⟨u, hu, hc⟩ := comment_sound hv
        rw [hu]
        exact .comment (.char (by simp) (by simp) hc) ht fun h => absurd h hb
  · next hb =>
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · next v hv =>
      cases h
      obtain ⟨u, rfl, hc⟩ := comment_sound hv
      refine .comment hc ht fun _ hu => ?_
      cases u with
      | nil => cases hu
      | cons c u => cases hu; exact hb _ rfl
  · cases h; exact .token .unit ht
  · simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · next v hv =>
      cases h
      obtain ⟨u, w, rfl, hs, h⟩ := string_sound hv
      have := Text.token (thms := thm) (.str hs) ht
      simpa [h] using this
  · next c rest h1 h2 h3 h4 h5 h6 h7 h8 =>
    split at h
    · next hd =>
      rw [span_eq] at h
      have hl : Longest digit ((c :: rest).takeWhile digit) ((c :: rest).dropWhile digit) :=
        longest_span ⟨_, _, rfl, hd⟩
      have he : c :: rest = (c :: rest).takeWhile digit ++ (c :: rest).dropWhile digit :=
        List.takeWhile_append_dropWhile.symm
      generalize (c :: rest).takeWhile digit = n at h hl he
      generalize (c :: rest).dropWhile digit = v at h hl he
      rw [he]
      dsimp only at h
      split at h
      · next d cs =>
        split at h
        · next hd =>
          rw [span_eq] at h
          have hl2 : Longest digit ((d :: cs).takeWhile digit) ((d :: cs).dropWhile digit) :=
            longest_span ⟨_, _, rfl, hd⟩
          have he2 : d :: cs = (d :: cs).takeWhile digit ++ (d :: cs).dropWhile digit :=
            List.takeWhile_append_dropWhile.symm
          generalize (d :: cs).takeWhile digit = m at h hl2 he2
          generalize (d :: cs).dropWhile digit = w at h hl2 he2
          rw [he2] at hl ⊢
          simp only [Bind.bind, Except.bind] at h
          split at h
          · cases h
          · next v hv =>
            cases h
            have hl : Longest digit n ('.' :: m) := ⟨hl.1, hl.2.1, by simpa using hl.2.2⟩
            rcases expo_sound (e := v.1) (cs' := v.2) hv with ⟨h1, h2, h3⟩ | ⟨-, h1, h2⟩
            · have := Text.token (thms := thm) (.flt (.frac hl hl2 h3)) (h2 ▸ ht)
              simpa [h1] using this
            · have := Text.token (thms := thm) (.flt (.fracExpo hl (h1 ▸ hl2) h2)) ht
              simpa [h1] using this
        · cases h
          exact .token (.int hl (by rintro _ _ ⟨he, -, -⟩; simp; rintro rfl; simp at he)) ht
      · simp only [Bind.bind, Except.bind] at h
        split at h
        · cases h
        · next w hv =>
          rcases expo_sound (e := w.1) (cs' := w.2) hv with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2⟩
          · simp only [h1, List.isEmpty_nil, ite_true] at h
            cases h
            exact .token (.int hl h3) ht
          · have : w.1.isEmpty = false := by cases hw : w.1 <;> simp_all
            simp only [this] at h
            cases h
            have := Text.token (thms := thm) (.flt (.expo (h1 ▸ hl) h2)) ht
            simpa [h1] using this
    split at h
    · next hc =>
      have hw : wordC c := by simp only [wordC]; simp at hc ⊢; rcases hc with h | h <;> simp [h]
      have hl := longest_span (p := wordC) ⟨c, rest, rfl, hw⟩
      have he : c :: rest = (c :: rest).takeWhile wordC ++ (c :: rest).dropWhile wordC :=
        List.takeWhile_append_dropWhile.symm
      rw [span_eq] at h
      rw [List.takeWhile_cons_of_pos hw] at h hl he
      cases h
      rw [he]
      refine .token ?_ ht
      split
      · next hk =>
        have hk := List.contains_iff_mem.1 hk
        refine .keyword hl ?_ hk
        by_cases hlo : lower c
        · exact hlo
        · simp [hlo] at hc; exact absurd hk (upperC_keyword hc)
      · next hk =>
        have hk := fun h => hk (List.contains_iff_mem.2 h)
        split
        · next hlo => exact .name hl hlo hk
        · next hlo => simp [hlo] at hc; exact .upper hl hc
    split at h
    · next hc =>
      have hc : c = '_' := by simpa using hc
      split at h
      · cases h
      · next hw =>
        cases h; subst hc
        exact .token (.wild (by intro x hx; simp [hx] at hw; exact hw)) ht
    split at h
    · next hc =>
      cases h
      simp at hc
      obtain ⟨hb, rfl, hr⟩ := hc
      have : rest = '*' :: ')' :: rest.drop 2 := by
        rw [← List.take_append_drop 2 rest, hr]; simp
      rw [this]
      exact .token (.thmsClose hb) (by simpa using ht)
    next hth =>
    dsimp only at h
    split at h
    · next hk =>
      cases h
      have hk := List.contains_iff_mem.1 hk
      cases rest with
      | nil =>
        have : ∀ k ∈ two, k.toList.length = 2 := by decide
        have := this _ hk; simp at this
      | cons d rest => exact .token (.two (by simpa using hk)) ht
    next hk =>
    split at h
    · next ho =>
      cases h
      refine .token (.one ?_ ?_ ?_ ?_) ht
      · simpa using ho
      · intro d hd hm
        cases cs' with
        | nil => cases hd
        | cons x _ => cases hd; exact hk (by simpa using hm)
      · rintro rfl
        constructor <;> intro hd <;> cases cs' <;> simp_all
      · rintro hb rfl hr
        exact hth (by simp [hb, hr])
    · cases h

theorem lex_text {b : Bool} : ∀ n l cs acc, lex b n l cs acc = .ok ts →
    ∃ us, toks ts = acc.toList.map (·.1) ++ us ∧ Text b cs us := by
  intro n l cs acc h
  fun_induction lex b n l cs acc with
  | case1 => cases h; exact ⟨[.eof], by simp [toks], .eof⟩
  | case2 => cases h
  | case3 n l c cs acc ih =>
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · next v hv =>
      obtain ⟨t, l', cs'⟩ := v
      obtain ⟨us, h1, h2⟩ := ih _ _ _ h
      refine ⟨t.toList ++ us, ?_, token_sound hv h2⟩
      rw [h1]; cases t <;> simp

/-! ## The whole way, from the characters -/

/-- What the reader gives for a text is a program that the text is a way of writing. -/
theorem parse_sound (h : parse s = .ok ds) : ∃ ts, Text false s.toList ts ∧ Program ts ds := by
  simp only [parse, tokens, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · next ts ht =>
    split at h
    · cases h
    · next v hv =>
      cases h
      obtain ⟨us, h1, h2⟩ := lex_text _ _ _ _ ht
      refine ⟨toks ts, by simpa [h1] using h2, program_sound (n := ts.length) (r := toks v.2) ⟨ts, v.2, rfl, hv, rfl⟩⟩

/-- The same for a text with theorems. -/
theorem parseThms_sound (h : parseThms s = .ok p) :
    ∃ ts, Text true s.toList ts ∧ ProgramT ts p := by
  simp only [parseThms, tokens, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · next ts ht =>
    split at h
    · cases h
    · next v hv =>
      cases h
      obtain ⟨us, h1, h2⟩ := lex_text _ _ _ _ ht
      refine ⟨toks ts, by simpa [h1] using h2, programT_sound (n := ts.length) (r := toks v.2) ⟨ts, v.2, rfl, hv, rfl⟩⟩

/-- info: 'LarkCheck.Grammar.parse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_sound

/-- info: 'LarkCheck.Grammar.parseThms_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseThms_sound

/-- info: 'LarkCheck.Grammar.program_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_iff

/-- info: 'LarkCheck.Grammar.Program.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Program.unique

end LarkCheck.Grammar
