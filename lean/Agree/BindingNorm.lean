/-
Stage 97. The binding norm made explicit (94.F2).

Four things are kept apart:
  * possession of the power to bind oneself (`x ∈ E t`);
  * exercise of that power (an act `h t = .promise x y φ`);
  * the resulting obligation (a bond in the state);
  * the source of the power's legitimacy (law-level rule, conferral by another, convention).

§1–2: 92's law with the self-binding rule `E` as an explicit parameter.
§3:   T_S without a first moment (ℤ-time).
§4:   grounding the power: conferral, convention, circular convention.
§5:   which 92/Unify theorems depend on the rule.
-/
import Mathlib
import Agree.Powers
import Agree.Unify

namespace Agree.BindingNorm

open Set Classical Agree.Powers

variable {ι K : Type*}

/-! ## 1. The rule as a parameter of the law -/

/-- The law with an explicit self-binding rule. `E` is the set of agents who hold, at this time,
the power to bind themselves (promise, accept a procedure, accept a decision). Other acts are
governed by 92's `Can`. -/
def CanR (E : Set ι) (s : St ι K) : Act ι K → Prop
  | .promise x _ _ => x ∈ E
  | .accept x _ _ => x ∈ E
  | .acceptDec x _ _ => x ∈ E
  | a => Can s a

noncomputable def stepR (ac : Bool) (E : Set ι) (s : St ι K) (a : Act ι K) : St ι K :=
  if CanR E s a then eff ac s a else s

/-- Runs under a time-indexed rule `E : ℕ → Set ι`. -/
noncomputable def runR (ac : Bool) (E : ℕ → Set ι) (R0 : St ι K) (h : ℕ → Act ι K) :
    ℕ → St ι K
  | 0 => R0
  | t + 1 => stepR ac (E t) (runR ac E R0 h t) (h t)

/-- An attempted self-binding act by a non-holder is replaced by no act. -/
noncomputable def blk (E : Set ι) : Act ι K → Act ι K
  | .promise x y φ => if x ∈ E then .promise x y φ else .noop
  | .accept x p e => if x ∈ E then .accept x p e else .noop
  | .acceptDec x p φ => if x ∈ E then .acceptDec x p φ else .noop
  | a => a

theorem stepR_eq (ac : Bool) (E : Set ι) (s : St ι K) (a : Act ι K) :
    stepR ac E s a = step ac s (blk E a) := by
  cases a with
  | promise x y φ =>
    by_cases hx : x ∈ E <;> simp [stepR, step, blk, CanR, Can, hx, eff]
  | accept x p e =>
    by_cases hx : x ∈ E <;> simp [stepR, step, blk, CanR, Can, hx, eff]
  | acceptDec x p φ =>
    by_cases hx : x ∈ E <;> simp [stepR, step, blk, CanR, Can, hx, eff]
  | noop => simp only [stepR, step, blk]; exact if_congr Iff.rfl rfl rfl
  | decide => simp only [stepR, step, blk]; exact if_congr Iff.rfl rfl rfl
  | revoke => simp only [stepR, step, blk]; exact if_congr Iff.rfl rfl rfl
  | annul => simp only [stepR, step, blk]; exact if_congr Iff.rfl rfl rfl

/-- The rule-law is 92's law on the filtered history. [General, small.] -/
theorem runR_eq (ac : Bool) (E : ℕ → Set ι) (R0 : St ι K) (h : ℕ → Act ι K) :
    ∀ t, runR ac E R0 h t = run ac R0 (fun n => blk (E n) (h n)) t
  | 0 => rfl
  | t + 1 => by
    simp only [runR, run]
    rw [runR_eq ac E R0 h t, stepR_eq]

theorem blk_univ (a : Act ι K) : blk univ a = a := by
  cases a <;> simp [blk]

/-- BN.THM0 [by construction]. 92's law is the case "every agent holds the self-binding power at
every time": the rule is built into 92's `Can`, not absent from it. -/
theorem runR_univ (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) :
    runR ac (fun _ => univ) R0 h = run ac R0 h := by
  funext t
  rw [runR_eq]
  simp only [blk_univ]

theorem blk_promise {E : Set ι} {a : Act ι K} {x y : ι} {φ : K}
    (h : blk E a = .promise x y φ) : a = .promise x y φ ∧ x ∈ E := by
  cases a with
  | promise x' y' φ' =>
    simp only [blk] at h
    split_ifs at h with hx
    · cases h; exact ⟨rfl, hx⟩
  | accept x' p e => simp only [blk] at h; split_ifs at h
  | acceptDec x' p φ' => simp only [blk] at h; split_ifs at h
  | noop => cases h
  | decide => cases h
  | revoke => cases h
  | annul => cases h

theorem blk_accept {E : Set ι} {a : Act ι K} {x p : ι} {e : Bool}
    (h : blk E a = .accept x p e) : a = .accept x p e ∧ x ∈ E := by
  cases a with
  | accept x' p' e' =>
    simp only [blk] at h
    split_ifs at h with hx
    · cases h; exact ⟨rfl, hx⟩
  | promise => simp only [blk] at h; split_ifs at h
  | acceptDec => simp only [blk] at h; split_ifs at h
  | noop => cases h
  | decide => cases h
  | revoke => cases h
  | annul => cases h

theorem blk_acceptDec {E : Set ι} {a : Act ι K} {x p : ι} {φ : K}
    (h : blk E a = .acceptDec x p φ) : a = .acceptDec x p φ ∧ x ∈ E := by
  cases a with
  | acceptDec x' p' φ' =>
    simp only [blk] at h
    split_ifs at h with hx
    · cases h; exact ⟨rfl, hx⟩
  | promise => simp only [blk] at h; split_ifs at h
  | accept => simp only [blk] at h; split_ifs at h
  | noop => cases h
  | decide => cases h
  | revoke => cases h
  | annul => cases h

/-- Tracing along the filtered history is tracing along the attempted history. -/
theorem traced_blk {ac : Bool} {E : ℕ → Set ι} {h : ℕ → Act ι K} {t : ℕ} {b : Bond ι K}
    (hb : Traced ac (fun n => blk (E n) (h n)) t b) : Traced ac h t b := by
  rcases hb with ⟨h1, s, hs, h2 | ⟨hac, h2⟩⟩ | ⟨p, h1, s, hs, e, he⟩
  · exact Or.inl ⟨h1, s, hs, Or.inl (blk_promise h2).1⟩
  · exact Or.inl ⟨h1, s, hs, Or.inr ⟨hac, (blk_acceptDec h2).1⟩⟩
  · exact Or.inr ⟨p, h1, s, hs, e, (blk_accept he).1⟩

/-! ## 2. Possession, exercise, obligation: three distinct items; T_S does not see the rule -/

/-- A new self-sourced bond can only come from a promise with its fields (ac = false). -/
theorem step_new_self (s : St ι K) (a : Act ι K) (b : Bond ι K) (h1 : b ∉ s.duty)
    (h2 : b ∈ (step false s a).duty) (hs : b.src = .self) :
    a = .promise b.bearer b.owedTo b.content := by
  obtain ⟨bx, bo, bφ, bs⟩ := b
  simp only at hs
  subst hs
  unfold step at h2
  split_ifs at h2
  · cases a with
    | promise x y φ =>
      simp only [eff, mem_insert_iff] at h2
      rcases h2 with h2 | h2
      · simp only [Bond.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl, -⟩ := h2
        rfl
      · exact absurd h2 h1
    | decide p x y φ =>
      simp only [eff, mem_insert_iff] at h2
      rcases h2 with h2 | h2
      · simp at h2
      · exact absurd h2 h1
    | annul x p => simp only [eff, mem_ofPred_eq] at h2; exact absurd h2.1 h1
    | acceptDec x p φ => simp [eff] at h2; exact absurd h2 h1
    | noop => exact absurd h2 h1
    | accept => exact absurd h2 h1
    | revoke => exact absurd h2 h1
  · exact absurd h2 h1

/-- Under the rule-law: a new self bond needs an exercise (a promise) by a holder. -/
theorem stepR_new_self (E : Set ι) (s : St ι K) (a : Act ι K) (b : Bond ι K) (h1 : b ∉ s.duty)
    (h2 : b ∈ (stepR false E s a).duty) (hs : b.src = .self) :
    a = .promise b.bearer b.owedTo b.content ∧ b.bearer ∈ E := by
  rw [stepR_eq] at h2
  exact blk_promise (step_new_self s _ b h1 h2 hs)

/-- BN.THM1 (an obligation needs both possession and exercise) [general]. If R_0 has no duties,
a self-sourced duty at t needs an earlier promise with that content by an agent who held the
power at that time. (ac = false: accepting a decision is not committing.) -/
theorem self_duty_needs_both (E : ℕ → Set ι) (R0 : St ι K) (h : ℕ → Act ι K)
    (hd : R0.duty = ∅) (x y : ι) (φ : K) :
    ∀ t, (⟨x, y, φ, .self⟩ : Bond ι K) ∈ (runR false E R0 h t).duty →
      ∃ s < t, h s = .promise x y φ ∧ x ∈ E s
  | 0, hb => by simp [runR, hd] at hb
  | t + 1, hb => by
    by_cases hin : (⟨x, y, φ, .self⟩ : Bond ι K) ∈ (runR false E R0 h t).duty
    · obtain ⟨s, hs, h1⟩ := self_duty_needs_both E R0 h hd x y φ t hin
      exact ⟨s, by omega, h1⟩
    · exact ⟨t, by omega, stepR_new_self (E t) _ (h t) _ hin hb rfl⟩

/-- The rule "nobody, ever". -/
def bot : ℕ → Set ι := fun _ => ∅

theorem stepR_empty_inert (ac : Bool) (a : Act ι K) : stepR ac ∅ (empty : St ι K) a = empty := by
  unfold stepR
  split_ifs with hc
  · cases a <;> simp_all [CanR, Can, eff, empty]
  · rfl

/-- BN.THM2 (no rule, nothing) [general; generalises the challenge's `run'_inert`]. If at no
time does anyone hold the self-binding power, nothing is ever reachable from `empty`: no duty,
no power, no attitude. -/
theorem runR_inert (ac : Bool) (E : ℕ → Set ι) (hE : ∀ t, E t = ∅) (h : ℕ → Act ι K) :
    ∀ t, runR ac E empty h t = empty
  | 0 => rfl
  | t + 1 => by
    show stepR ac (E t) (runR ac E empty h t) (h t) = empty
    rw [runR_inert ac E hE h t, hE t, stepR_empty_inert]

/-- BN.THM3 (generativity of T_S needs the rule) [general]. From `empty`, some history yields a
duty iff at some time someone holds the self-binding power. -/
theorem generative_iff [Nonempty K] (ac : Bool) (E : ℕ → Set ι) :
    (∃ (h : ℕ → Act ι K) (t : ℕ), (runR ac E empty h t).duty.Nonempty) ↔
      ∃ t, (E t).Nonempty := by
  constructor
  · rintro ⟨h, t, hne⟩
    by_contra hc
    have hE : ∀ t, E t = ∅ := fun t => not_nonempty_iff_eq_empty.1 (fun hn => hc ⟨t, hn⟩)
    rw [runR_inert ac E hE h t] at hne
    simp [empty] at hne
  · rintro ⟨t, x, hx⟩
    let φ : K := Classical.arbitrary K
    refine ⟨fun _ => .promise x x φ, t + 1, ⟨⟨x, x, φ, .self⟩, ?_⟩⟩
    show (⟨x, x, φ, .self⟩ : Bond ι K) ∈
      (stepR ac (E t) (runR ac E empty (fun _ => .promise x x φ) t) (.promise x x φ)).duty
    simp [stepR, CanR, hx, eff]

/-- T_S (92/Unify's `TracedAt` along every time) for the rule-law. Tracing refers to the acts
actually attempted. -/
def TSR (ac : Bool) (E : ℕ → Set ι) (R0 : St ι K) (h : ℕ → Act ι K) : Prop :=
  ∀ t, Unify.TracedAt ac h t (runR ac E R0 h t)

/-- BN.THM4 (T_S is blind to the rule) [general; ⇐ is the substance, ⇒ reads t = 0]. For every
rule `E` (empty, universal, time-varying), T_S holds for every history iff R_0 has no duties and
no powers. The rule appears nowhere in the criterion. -/
theorem tsR_iff_clean (ac : Bool) (E : ℕ → Set ι) (R0 : St ι K) :
    (∀ h, TSR ac E R0 h) ↔ R0.duty = ∅ ∧ R0.pow = ∅ := by
  constructor
  · intro H
    obtain ⟨hp, hd⟩ := H (fun _ => .noop) 0
    refine ⟨eq_empty_iff_forall_notMem.2 fun b hb => ?_,
      eq_empty_iff_forall_notMem.2 fun q hq => ?_⟩
    · rcases hd b hb with ⟨-, s, hs, -⟩ | ⟨-, -, s, hs, -⟩ <;> omega
    · obtain ⟨s, hs, -⟩ := hp q hq; omega
  · rintro ⟨hd, hp⟩ h t
    have H := Unify.traced_of_clean ac R0 hd hp (fun n => blk (E n) (h n)) t
    rw [runR_eq]
    refine ⟨fun q hq => ?_, fun b hb => traced_blk (H.2 b hb)⟩
    obtain ⟨s, hs, e, he⟩ := H.1 q hq
    exact ⟨s, hs, e, (blk_accept he).1⟩

/-- BN.CEX1 (rule vs obligation) [model]. Under the same universal, unconferred rule, the run
from `empty` is T_S for every history, and the run from 92's `tnDuty` (one independent
obligation) is not. An independent enabling rule is not an independent obligation. -/
theorem rule_not_obligation (ac : Bool) :
    (∀ h, TSR ac (fun _ => univ) (empty : St Bool Bool) h) ∧
      ¬ ∀ h, TSR ac (fun _ => univ) tnDuty h := by
  refine ⟨(tsR_iff_clean ac _ _).2 ⟨rfl, rfl⟩, fun H => ?_⟩
  have := ((tsR_iff_clean ac _ _).1 H).1
  simp [tnDuty] at this

/-- BN.CEX2 (an other-directed unconferred power breaks T_S under every rule) [model]. 92.CEX2
holds whatever self-binding rule is in force: `decide` is not a self-binding act. -/
theorem natural_power_any_rule (ac : Bool) (E : ℕ → Set Bool) :
    (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈
        (runR ac E tnPower (fun _ => .decide true false true true) 1).duty ∧
      ¬ TSR ac E tnPower (fun _ => .decide true false true true) := by
  refine ⟨by simp [runR, stepR, CanR, Can, eff, tnPower], fun H => ?_⟩
  have hb : (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈
      (runR ac E tnPower (fun _ => .decide true false true true) 1).duty := by
    simp [runR, stepR, CanR, Can, eff, tnPower]
  exact (tn_natural_power ac).2.2 ((H 1).2 _ hb)

/-- Same history: `false` promises `true` at every time. -/
def hP : ℕ → Act Bool Bool := fun _ => .promise false true true

def bP : Bond Bool Bool := ⟨false, true, true, .self⟩

theorem runR_univ_hP (ac : Bool) : ∀ t,
    (runR ac (fun _ => univ) (empty : St Bool Bool) hP t).pow = ∅ ∧
      (runR ac (fun _ => univ) (empty : St Bool Bool) hP t).ent = ∅ ∧
      (runR ac (fun _ => univ) (empty : St Bool Bool) hP t).acc = ∅
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := runR_univ_hP ac t
    simp only [runR, stepR, CanR, hP, mem_univ, ↓reduceIte, eff]
    exact ⟨h1, h2, h3⟩

/-- BN.CEX3 (Padoa pair for the binding rule; exercise without obligation) [model]. Same R_0,
same acts at every time, same powers, entrenchments and attitudes at every time; with the rule
the promise binds at 1, without it no duty ever exists. So the rule is not definable from acts,
attitudes and R_0. [Close to by construction: the rule is a free parameter; the content is that
everything else coincides.] -/
theorem rule_padoa (ac : Bool) :
    (∀ t, (runR ac (fun _ => univ) empty hP t).pow = (runR ac bot empty hP t).pow ∧
        (runR ac (fun _ => univ) empty hP t).ent = (runR ac bot empty hP t).ent ∧
        (runR ac (fun _ => univ) empty hP t).acc = (runR ac bot empty hP t).acc) ∧
      bP ∈ (runR ac (fun _ => univ) empty hP 1).duty ∧
      ∀ t, bP ∉ (runR ac bot empty hP t).duty := by
  have hb : ∀ t, runR ac (bot : ℕ → Set Bool) empty hP t = empty :=
    runR_inert ac bot (fun _ => rfl) hP
  refine ⟨fun t => ?_, ?_, fun t => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := runR_univ_hP ac t
    rw [hb t, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩
  · simp [runR, stepR, CanR, hP, eff, bP]
  · rw [hb t]; simp [empty]

/-- BN.CEX4 (possession without exercise) [model; immediate]. The power held by all at all times
and no act: no duty ever. -/
theorem power_without_act (ac : Bool) : ∀ t,
    runR ac (fun _ => univ) (empty : St Bool Bool) (fun _ => .noop) t = empty
  | 0 => rfl
  | t + 1 => by
    show stepR ac univ (runR ac (fun _ => univ) empty (fun _ => .noop) t) .noop = empty
    rw [power_without_act ac t]
    simp [stepR, CanR, Can, eff]

/-! ## 3. T_S without a first moment (ℤ-time)

No initial state. A trajectory is any R : ℤ → St with R (t+1) = stepR (E t) (R t) (h t) for all t.
The rule E may hold at every time (a power that never begins). -/

def ZTraj (E : ℤ → Set ι) (R : ℤ → St ι K) (h : ℤ → Act ι K) : Prop :=
  ∀ t, R (t + 1) = stepR false (E t) (R t) (h t)

/-- Weak T_S: every duty at every time is self-sourced and traces to some earlier promise of its
bearer with its content. -/
def TSweak (h : ℤ → Act ι K) (R : ℤ → St ι K) : Prop :=
  ∀ t, ∀ b ∈ (R t).duty, b.src = .self ∧ ∃ s < t, h s = .promise b.bearer b.owedTo b.content

/-- s is an originating act of b's presence at t: b was absent at s, the act at s is b's
bearer's promise, and b is present throughout (s, t]. -/
def Originates (h : ℤ → Act ι K) (R : ℤ → St ι K) (t : ℤ) (b : Bond ι K) (s : ℤ) : Prop :=
  s < t ∧ b ∉ (R s).duty ∧ h s = .promise b.bearer b.owedTo b.content ∧
    ∀ u, s < u → u ≤ t → b ∈ (R u).duty

/-- Strong T_S: every duty at every time is self-sourced and has an originating act. -/
def TSorig (h : ℤ → Act ι K) (R : ℤ → St ι K) : Prop :=
  ∀ t, ∀ b ∈ (R t).duty, b.src = .self ∧ ∃ s, Originates h R t b s

/-- Per-obligation well-foundedness: each duty present at t was absent at some earlier time. -/
def ObWF (R : ℤ → St ι K) : Prop := ∀ t, ∀ b ∈ (R t).duty, ∃ s < t, b ∉ (R s).duty

theorem tsorig_weak {h : ℤ → Act ι K} {R : ℤ → St ι K} (H : TSorig h R) : TSweak h R := by
  intro t b hb
  obtain ⟨hs, s, h1, -, h3, -⟩ := H t b hb
  exact ⟨hs, s, h1, h3⟩

/-- BN.THM5 (per-obligation well-foundedness suffices) [general]. On a ℤ-trajectory, strong T_S
holds iff every duty is self-sourced and per-obligation well-founded. No initial state and no
beginning of the relationship is assumed; the originating act is found as the last absence. -/
theorem tsorig_iff (E : ℤ → Set ι) (R : ℤ → St ι K) (h : ℤ → Act ι K) (hR : ZTraj E R h) :
    TSorig h R ↔ ObWF R ∧ ∀ t, ∀ b ∈ (R t).duty, b.src = .self := by
  constructor
  · intro H
    refine ⟨fun t b hb => ?_, fun t b hb => (H t b hb).1⟩
    obtain ⟨-, s, h1, h2, -⟩ := H t b hb
    exact ⟨s, h1, h2⟩
  · rintro ⟨hwf, hself⟩ t b hb
    refine ⟨hself t b hb, ?_⟩
    obtain ⟨s, hst, hbs⟩ := hwf t b hb
    obtain ⟨r, ⟨hsr, hrt, hbr⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun u => s ≤ u ∧ u < t ∧ b ∉ (R u).duty)
      ⟨t, fun z hz => le_of_lt hz.2.1⟩ ⟨s, le_refl s, hst, hbs⟩
    have hafter : ∀ u, r < u → u ≤ t → b ∈ (R u).duty := by
      intro u hru hut
      rcases eq_or_lt_of_le hut with rfl | hlt
      · exact hb
      · by_contra hn
        have := hmax u ⟨by omega, hlt, hn⟩
        omega
    have hr1 : b ∈ (R (r + 1)).duty := hafter (r + 1) (by omega) (by omega)
    rw [hR r] at hr1
    exact ⟨r, hrt, hbr, (stepR_new_self (E r) _ (h r) b hbr hr1 (hself t b hb)).1, hafter⟩

/-- The originating act is an exercise by a holder of the power at that time. [General.] -/
theorem originates_holder (E : ℤ → Set ι) (R : ℤ → St ι K) (h : ℤ → Act ι K) (hR : ZTraj E R h)
    {t s : ℤ} {b : Bond ι K} (hs : b.src = .self) (ho : Originates h R t b s) : b.bearer ∈ E s := by
  obtain ⟨h1, h2, -, h4⟩ := ho
  have hb1 := h4 (s + 1) (by omega) (by omega)
  rw [hR s] at hb1
  exact (stepR_new_self (E s) _ (h s) b h2 hb1 hs).2

/-- BN.THM6 (a beginningless obligation is never T_S) [general; immediate]. -/
theorem beginningless_not_orig {h : ℤ → Act ι K} {R : ℤ → St ι K} {b : Bond ι K}
    (hb : ∀ t, b ∈ (R t).duty) : ¬ TSorig h R := by
  intro H
  obtain ⟨-, s, -, hn, -⟩ := H 0 b (hb 0)
  exact hn (hb s)

def univZ : ℤ → Set Bool := fun _ => univ

def bZ : Bond Bool Bool := ⟨false, true, true, .self⟩

def oneBond : St Bool Bool := ⟨{bZ}, ∅, ∅, ∅⟩

/-- A relationship whose power never begins; one obligation begun at 0. -/
noncomputable def RZ : ℤ → St Bool Bool := fun t => if t ≤ 0 then empty else oneBond

def hZ : ℤ → Act Bool Bool := fun t => if t = 0 then .promise false true true else .noop

theorem stepR_noop (E : Set ι) (s : St ι K) : stepR false E s .noop = s := by
  simp [stepR, CanR, Can, eff]

/-- BN.CEX5 (coherence: beginningless power, begun obligation) [model]. Under a power held at
every integer time, the trajectory with one promise at 0 is a ℤ-trajectory satisfying strong
T_S. -/
theorem z_coherent : ZTraj univZ RZ hZ ∧ TSorig hZ RZ ∧ (∀ t, false ∈ univZ t) ∧
    bZ ∈ (RZ 1).duty := by
  have htraj : ZTraj univZ RZ hZ := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 : t + 1 ≤ 0 := by omega
      have h2 : t ≤ 0 := by omega
      have h3 : t ≠ 0 := by omega
      simp only [RZ, hZ, h1, h2, h3, ↓reduceIte, stepR_noop]
    · simp [RZ, hZ, stepR, CanR, univZ, eff, empty, oneBond, bZ]
    · have h1 : ¬ t + 1 ≤ 0 := by omega
      have h2 : ¬ t ≤ 0 := by omega
      have h3 : t ≠ 0 := by omega
      simp only [RZ, hZ, h1, h2, h3, ↓reduceIte, stepR_noop]
  refine ⟨htraj, (tsorig_iff _ _ _ htraj).2 ⟨fun t b hb => ⟨0, ?_, ?_⟩, fun t b hb => ?_⟩,
    fun _ => trivial, by simp [RZ, oneBond]⟩
  · by_contra hc
    simp [RZ, show t ≤ 0 by omega, empty] at hb
  · simp [RZ, empty]
  · by_cases ht : t ≤ 0
    · simp [RZ, ht, empty] at hb
    · simp only [RZ, ht, ↓reduceIte, oneBond, mem_singleton_iff] at hb
      rw [hb]; rfl

/-- The regress: the bond is present at every time and re-promised at every time. -/
def RR : ℤ → St Bool Bool := fun _ => oneBond

def hR : ℤ → Act Bool Bool := fun _ => .promise false true true

/-- BN.CEX6 (the regress is idle) [model]. The constant trajectory is a ℤ-trajectory both for
"promise at every time" and for "no act ever". Weak T_S holds for the first and fails for the
second, on the same normative states; strong T_S fails for both. The backward chain of acts
explains nothing about the states. -/
theorem regress_idle :
    ZTraj univZ RR hR ∧ ZTraj univZ RR (fun _ => .noop) ∧ TSweak hR RR ∧
      ¬ TSweak (fun _ => .noop) RR ∧ ¬ TSorig hR RR ∧ ¬ ObWF RR := by
  have hin : ∀ t, bZ ∈ (RR t).duty := fun t => by simp [RR, oneBond]
  refine ⟨fun t => ?_, fun t => ?_, fun t b hb => ?_, fun H => ?_,
    beginningless_not_orig hin, fun H => ?_⟩
  · simp [RR, hR, stepR, CanR, univZ, eff, oneBond, bZ]
  · simp only [RR, stepR_noop]
  · simp only [RR, oneBond, mem_singleton_iff] at hb
    subst hb
    exact ⟨rfl, t - 1, by omega, rfl⟩
  · obtain ⟨-, s, -, hs⟩ := H 0 bZ (hin 0)
    cases hs
  · obtain ⟨s, -, hs⟩ := H 0 bZ (hin 0)
    exact hs (hin s)

/-- An endlessly old relationship: a promise of content t at every time t. -/
def RO : ℤ → St Bool ℤ := fun t =>
  ⟨{b | b.bearer = false ∧ b.owedTo = true ∧ b.src = .self ∧ b.content < t}, ∅, ∅, ∅⟩

def hO : ℤ → Act Bool ℤ := fun t => .promise false true t

/-- BN.CEX7 (per-obligation, not per-relationship, well-foundedness) [model]. At every time
there are obligations (no duty-free beginning), the power holds throughout, and every obligation
has an originating act. -/
theorem old_relationship :
    ZTraj univZ RO hO ∧ TSorig hO RO ∧ ∀ t, (RO t).duty.Nonempty := by
  have htraj : ZTraj univZ RO hO := by
    intro t
    simp only [RO, hO, stepR, CanR, univZ, mem_univ, ↓reduceIte, eff]
    congr 1
    ext ⟨x, y, c, sr⟩
    simp only [mem_ofPred_eq, mem_insert_iff, Bond.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl, hc⟩
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hc) with hc | rfl
      · exact Or.inr ⟨rfl, rfl, rfl, hc⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hc⟩)
      · exact ⟨rfl, rfl, rfl, by omega⟩
      · exact ⟨rfl, rfl, rfl, by omega⟩
  refine ⟨htraj, (tsorig_iff _ _ _ htraj).2 ⟨fun t b hb => ⟨b.content, hb.2.2.2, ?_⟩,
    fun t b hb => hb.2.2.1⟩, fun t => ⟨⟨false, true, t - 1, .self⟩, ?_⟩⟩
  · intro h; exact lt_irrefl _ h.2.2.2
  · show _ ∧ _ ∧ _ ∧ _
    exact ⟨rfl, rfl, rfl, by simp⟩

/-- BN.CEX8 (T_N on ℤ) [model; immediate]. An independent obligation present at every time,
no acts: a ℤ-trajectory under any rule that is not T_S (weak or strong). -/
theorem tn_on_Z (E : ℤ → Set Bool) :
    ZTraj E (fun _ => tnDuty) (fun _ => .noop) ∧ ¬ TSweak (fun _ => .noop) (fun _ => tnDuty) ∧
      ¬ TSorig (fun _ => .noop) (fun _ => tnDuty) := by
  have hb : (⟨false, true, true, .indep⟩ : Bond Bool Bool) ∈ tnDuty.duty := rfl
  refine ⟨fun t => (stepR_noop _ _).symm, fun H => ?_, fun H => ?_⟩
  · cases (H 0 _ hb).1
  · cases (H 0 _ hb).1

/-! ## 4. Grounding the power: conferral, convention, circular convention

A smaller state. `conf`: second-order power (may confer the self-binding power). `sp`: holders
of the self-binding power. `ad`: adoption attitudes toward a practice of promising (always
recorded; not normative). `duty`: (bearer, addressee).
Switches: `cv` (bridge rule: when everyone has adopted, all hold the power); `adN` (circular
reading: an adoption counts toward the bridge only if the adopter already holds the power,
i.e. accepting the practice is itself an exercise of the power it would ground). -/

structure GSt (ι : Type*) where
  conf : Set ι
  sp : Set ι
  ad : Set ι
  duty : Set (ι × ι)

inductive GAct (ι : Type*) where
  | noop
  | promise (x y : ι)
  | grant (r x : ι)
  | adopt (x : ι)

noncomputable def gstep (cv adN : Bool) (s : GSt ι) : GAct ι → GSt ι
  | .noop => s
  | .promise x y => if x ∈ s.sp then { s with duty := insert (x, y) s.duty } else s
  | .grant r x => if r ∈ s.conf then { s with sp := insert x s.sp } else s
  | .adopt x =>
      { s with ad := insert x s.ad,
               sp := if cv = true ∧ insert x s.ad = univ ∧ (adN = false ∨ x ∈ s.sp) then univ
                     else s.sp }

noncomputable def grun (cv adN : Bool) (R0 : GSt ι) (h : ℕ → GAct ι) : ℕ → GSt ι
  | 0 => R0
  | t + 1 => gstep cv adN (grun cv adN R0 h t) (h t)

/-- The second-order power never changes [general; by construction]: in this model it is
unconferred. -/
theorem g_conf_const (cv adN : Bool) (R0 : GSt ι) (h : ℕ → GAct ι) :
    ∀ t, (grun cv adN R0 h t).conf = R0.conf
  | 0 => rfl
  | t + 1 => by
    have ih := g_conf_const cv adN R0 h t
    simp only [grun]
    cases h t <;> simp only [gstep] <;> (try split_ifs) <;> exact ih

/-- Attitudes do not depend on either switch [general]. -/
theorem g_ad_indep (cv adN cv' adN' : Bool) (R0 : GSt ι) (h : ℕ → GAct ι) :
    ∀ t, (grun cv adN R0 h t).ad = (grun cv' adN' R0 h t).ad
  | 0 => rfl
  | t + 1 => by
    have ih := g_ad_indep cv adN cv' adN' R0 h t
    simp only [grun]
    cases h t <;> simp only [gstep] <;> (try split_ifs) <;> simp only [ih]

/-- BN.THM7 (no unconferred element, no binding) [general]. If R_0 holds no power of either order
and the bridge is absent or circular, then for every history no one ever holds the power and no
duty is ever added. -/
theorem g_inert (cv adN : Bool) (R0 : GSt ι) (hc : R0.conf = ∅) (hs : R0.sp = ∅)
    (hb : cv = false ∨ adN = true) (h : ℕ → GAct ι) :
    ∀ t, (grun cv adN R0 h t).sp = ∅ ∧ (grun cv adN R0 h t).duty = R0.duty
  | 0 => ⟨hs, rfl⟩
  | t + 1 => by
    obtain ⟨ihs, ihd⟩ := g_inert cv adN R0 hc hs hb h t
    have hcf := g_conf_const cv adN R0 h t
    simp only [grun]
    cases h t with
    | noop => exact ⟨ihs, ihd⟩
    | promise x y => simp [gstep, ihs, ihd]
    | grant r x => simp [gstep, hcf, hc, ihs, ihd]
    | adopt x =>
      refine ⟨?_, ihd⟩
      simp only [gstep]
      split_ifs with hcond
      · exfalso
        obtain ⟨hcv, -, hx⟩ := hcond
        rcases hb with hb | hb
        · rw [hb] at hcv; cases hcv
        · rcases hx with hx | hx
          · rw [hb] at hx; cases hx
          · rw [ihs] at hx; exact hx
      · exact ihs

def gEmpty : GSt Bool := ⟨∅, ∅, ∅, ∅⟩

def hB : ℕ → GAct Bool := fun n =>
  if n = 0 then .adopt false else if n = 1 then .adopt true else .promise false true

theorem insert_true_false : insert true ({false} : Set Bool) = univ := by
  ext b; cases b <;> simp

/-- BN.CEX9 (Padoa pair for the bridge rule; also for circularity) [model]. Same R_0, same acts,
same attitudes and second-order powers at every time. With the non-circular bridge, `false`'s
promise binds at 3; with no bridge, or with the circular bridge, no duty is ever added. So the
bridge from general acceptance to binding power is not definable from acts and attitudes, and the
circular reading cannot bootstrap. -/
theorem bridge_padoa :
    (∀ cv adN cv' adN' t, (grun cv adN gEmpty hB t).ad = (grun cv' adN' gEmpty hB t).ad ∧
        (grun cv adN gEmpty hB t).conf = (grun cv' adN' gEmpty hB t).conf) ∧
      (false, true) ∈ (grun true false gEmpty hB 3).duty ∧
      (∀ t, (grun false false gEmpty hB t).duty = ∅) ∧
      (∀ t, (grun true true gEmpty hB t).duty = ∅) := by
  refine ⟨fun cv adN cv' adN' t => ⟨g_ad_indep _ _ _ _ _ _ t, by
      rw [g_conf_const, g_conf_const]⟩, ?_,
    fun t => (g_inert false false gEmpty rfl rfl (Or.inl rfl) hB t).2,
    fun t => (g_inert true true gEmpty rfl rfl (Or.inr rfl) hB t).2⟩
  simp [grun, gstep, hB, gEmpty, insert_true_false]

def gConf : GSt Bool := ⟨{true}, ∅, ∅, ∅⟩

def hG : ℕ → GAct Bool := fun n => if n = 0 then .grant true false else .promise false true

/-- BN.CEX10 (power derived from a relationship) [model]. `true` holds the second-order power;
`false` holds no power at 0, holds it from 1 by `true`'s act, and is bound at 2 by its own act.
The power's source (`true`'s grant) and the obligation's source (`false`'s promise) are acts of
different agents. -/
theorem grant_derives :
    false ∉ (grun false false gConf hG 0).sp ∧ false ∈ (grun false false gConf hG 1).sp ∧
      (false, true) ∉ (grun false false gConf hG 1).duty ∧
      (false, true) ∈ (grun false false gConf hG 2).duty := by
  refine ⟨by simp [grun, gConf], ?_, ?_, ?_⟩ <;> simp [grun, gstep, hG, gConf]

/-- BN.THM8 (the obligation's source is the bearer's exercise, whatever the power's source)
[general]. With no duties in R_0, a duty (x, y) at t needs an earlier promise by x at a time
when x held the power. -/
theorem g_duty_source (cv adN : Bool) (R0 : GSt ι) (h : ℕ → GAct ι) (hd : R0.duty = ∅)
    (x y : ι) : ∀ t, (x, y) ∈ (grun cv adN R0 h t).duty →
      ∃ s < t, h s = .promise x y ∧ x ∈ (grun cv adN R0 h s).sp
  | 0, hb => by simp [grun, hd] at hb
  | t + 1, hb => by
    by_cases hin : (x, y) ∈ (grun cv adN R0 h t).duty
    · obtain ⟨s, hs, h1⟩ := g_duty_source cv adN R0 h hd x y t hin
      exact ⟨s, by omega, h1⟩
    · refine ⟨t, by omega, ?_⟩
      simp only [grun] at hb
      revert hb
      cases hh : h t with
      | noop => intro hb; exact absurd hb hin
      | promise x' y' =>
        simp only [gstep]
        split_ifs with hx
        · simp only [mem_insert_iff, Prod.mk.injEq]
          rintro (⟨rfl, rfl⟩ | hb)
          · exact ⟨rfl, hx⟩
          · exact absurd hb hin
        · intro hb; exact absurd hb hin
      | grant r x' =>
        simp only [gstep]; split_ifs <;> intro hb <;> exact absurd hb hin
      | adopt x' =>
        simp only [gstep]; intro hb; exact absurd hb hin

/-- BN.THM9 (the power's source) [general]. If x holds the power at t but not in R_0, then at
some earlier time either a holder of the second-order power granted it to x, or the bridge fired
on a general adoption. -/
theorem g_power_source (cv adN : Bool) (R0 : GSt ι) (h : ℕ → GAct ι) (x : ι)
    (h0 : x ∉ R0.sp) : ∀ t, x ∈ (grun cv adN R0 h t).sp →
      ∃ s < t, (∃ r ∈ R0.conf, h s = .grant r x) ∨
        (cv = true ∧ ∃ z, h s = .adopt z ∧ (grun cv adN R0 h (s + 1)).ad = univ)
  | 0, hx => absurd hx h0
  | t + 1, hx => by
    by_cases hin : x ∈ (grun cv adN R0 h t).sp
    · obtain ⟨s, hs, h1⟩ := g_power_source cv adN R0 h x h0 t hin
      exact ⟨s, by omega, h1⟩
    · refine ⟨t, by omega, ?_⟩
      have hcf := g_conf_const cv adN R0 h t
      have hx' := hx
      simp only [grun] at hx
      revert hx
      cases hh : h t with
      | noop => intro hx; exact absurd hx hin
      | promise x' y' =>
        simp only [gstep]; split_ifs <;> intro hx <;> exact absurd hx hin
      | grant r x' =>
        simp only [gstep]
        split_ifs with hr
        · simp only [mem_insert_iff]
          rintro (rfl | hx)
          · exact Or.inl ⟨r, hcf ▸ hr, rfl⟩
          · exact absurd hx hin
        · intro hx; exact absurd hx hin
      | adopt z =>
        simp only [gstep]
        split_ifs with hc
        · intro _
          refine Or.inr ⟨hc.1, z, rfl, ?_⟩
          simp only [grun, hh, gstep]
          exact hc.2.1
        · intro hx; exact absurd hx hin

/-! ## 5. Dependence of existing theorems on the rule -/

/-- Universal theorems transfer to every rule (instances). 92.THM1 (`ts_traced`) under any rule:
from `empty`, every power traces to the subject's acceptance and every duty to an act of its
bearer, read on the attempted history. -/
theorem ts_traced_anyRule (ac : Bool) (E : ℕ → Set ι) (h : ℕ → Act ι K) (t : ℕ) :
    Unify.TracedAt ac h t (runR ac E empty h t) :=
  ((tsR_iff_clean ac E empty).2 ⟨rfl, rfl⟩) h t

/-- 92.THM3 (`indep_persists`) under any rule. -/
theorem indep_persists_anyRule (ac : Bool) (E : ℕ → Set ι) (R0 : St ι K) (h : ℕ → Act ι K)
    (b : Bond ι K) (hb : b ∈ R0.duty) (hi : b.src = .indep) (t : ℕ) :
    b ∈ (runR ac E R0 h t).duty := by
  rw [runR_eq]; exact indep_persists ac R0 _ b hb hi t

/-- 92.THM4 (`immunity_preserved`) under any rule. -/
theorem immunity_anyRule (ac : Bool) (E : Set ι) (s : St ι K) (a : Act ι K) (x p : ι)
    (hout : (p, x) ∉ s.pow) (hno : ∀ e, a ≠ .accept x p e) : (p, x) ∉ (stepR ac E s a).pow := by
  rw [stepR_eq]
  exact immunity_preserved ac s _ x p hout fun e he => hno e (blk_accept he).1

/-- 92.THM6 (`run_local`) under any rule. -/
theorem run_local_anyRule (ac : Bool) (E : ℕ → Set ι) (R0 : St ι K) (h h' : ℕ → Act ι K) (s : ℕ)
    (hag : ∀ r < s, h r = h' r) : runR ac E R0 h s = runR ac E R0 h' s := by
  rw [runR_eq, runR_eq]
  exact run_local ac R0 _ _ s fun r hr => by rw [hag r hr]

/-- Existential witnesses from `empty` fail without the rule: 92.THM2 (⇐), U.CEX2
(`tnPower_reachable`), 92.CEX3/CEX4, U.B2/B3, U.C4 all exhibit a duty or a power reached from
`empty`; under `bot` nothing is reached. -/
theorem witnesses_need_rule (ac : Bool) (h : ℕ → Act ι K) (t : ℕ) :
    (runR ac bot empty h t).duty = ∅ ∧ (runR ac bot empty h t).pow = ∅ := by
  rw [runR_inert ac bot (fun _ => rfl) h t]; exact ⟨rfl, rfl⟩

theorem self_bond_unreachable_bot (ac : Bool) (b : Bond ι K) :
    ¬ ∃ (h : ℕ → Act ι K) (t : ℕ), b ∈ (runR ac bot empty h t).duty := by
  rintro ⟨h, t, hb⟩
  rw [(witnesses_need_rule ac h t).1] at hb
  exact hb

theorem tnPower_unreachable_bot (ac : Bool) :
    ¬ ∃ (h : ℕ → Act Bool Bool) (t : ℕ), runR ac bot empty h t = tnPower := by
  rintro ⟨h, t, he⟩
  have := (witnesses_need_rule ac h t).2
  rw [he] at this
  simp [tnPower] at this

/-- A schematic no-bootstrap lemma [general; immediate]: if every state change is an exercise of
some held power, a state with no held power is never left. -/
theorem no_bootstrap {S A P : Type*} (stp : S → A → S) (held : S → Set P)
    (hlaw : ∀ s a, stp s a ≠ s → (held s).Nonempty) (s0 : S) (h0 : held s0 = ∅)
    (h : ℕ → A) : ∀ t, (Nat.rec s0 (fun n s => stp s (h n)) t : S) = s0
  | 0 => rfl
  | t + 1 => by
    show stp (Nat.rec s0 (fun n s => stp s (h n)) t) (h t) = s0
    rw [no_bootstrap stp held hlaw s0 h0 h t]
    by_contra hc
    obtain ⟨q, hq⟩ := hlaw s0 (h t) hc
    rw [h0] at hq; exact hq

end Agree.BindingNorm

#print axioms Agree.BindingNorm.tsR_iff_clean
#print axioms Agree.BindingNorm.generative_iff
#print axioms Agree.BindingNorm.rule_padoa
#print axioms Agree.BindingNorm.tsorig_iff
#print axioms Agree.BindingNorm.old_relationship
#print axioms Agree.BindingNorm.regress_idle
#print axioms Agree.BindingNorm.bridge_padoa
#print axioms Agree.BindingNorm.g_power_source
#print axioms Agree.BindingNorm.g_duty_source
#print axioms Agree.BindingNorm.grant_derives
#print axioms Agree.BindingNorm.z_coherent
