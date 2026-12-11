/-
Stage 92. Powers as acts that change a time-indexed normative state R_t.
Promising, accepting a procedure, deciding, revoking (prospective), annulling (retro-referring),
accepting a decision. T_S as reachability from an empty R_0; T_N as a richer R_0.
Revision of an emergent joint will by a chooser (88.OPEN1).
-/
import Mathlib
import Agree.JointWill
import Agree.UnityLink

namespace Agree.Powers

open Set Classical

/-! ## 1. Normative state and acts -/

/-- Where a bond comes from: the bearer's own committing act, an exercise of a conferred
power by `p`, or an independent (T_N) source. -/
inductive Src (ι : Type*) where
  | self
  | proc (p : ι)
  | indep
  deriving DecidableEq

/-- 90.DEF2 bond, without the beneficiary field (not needed here). -/
structure Bond (ι K : Type*) where
  bearer : ι
  owedTo : ι
  content : K
  src : Src ι

/-- Normative state at a time. `pow` holds pairs (holder p, subject x): p may impose duties on x.
`ent`: entrenched (x lacks the power to withdraw). `acc`: acceptance attitudes, not normative. -/
structure St (ι K : Type*) where
  duty : Set (Bond ι K)
  pow : Set (ι × ι)
  ent : Set (ι × ι)
  acc : Set (ι × K)

inductive Act (ι K : Type*) where
  | noop
  | promise (x y : ι) (φ : K)
  | accept (x p : ι) (e : Bool)
  | decide (p x y : ι) (φ : K)
  | revoke (x p : ι)
  | annul (x p : ι)
  | acceptDec (x p : ι) (φ : K)

variable {ι K : Type*}

/-- The actor holds the power to perform the act in state s. Promising, accepting and
accepting a decision are powers over oneself, always held. -/
def Can (s : St ι K) : Act ι K → Prop
  | .decide p x _ _ => (p, x) ∈ s.pow
  | .revoke x p => (p, x) ∈ s.pow ∧ (p, x) ∉ s.ent
  | .annul x p => (p, x) ∈ s.pow ∧ (p, x) ∉ s.ent
  | _ => True

/-- Effect of an exercised power. `ac`: whether accepting a decision is a committing act. -/
def eff (ac : Bool) (s : St ι K) : Act ι K → St ι K
  | .noop => s
  | .promise x y φ => { s with duty := insert ⟨x, y, φ, .self⟩ s.duty }
  | .accept x p e =>
      { s with pow := insert (p, x) s.pow, ent := if e then insert (p, x) s.ent else s.ent }
  | .decide p x y φ => { s with duty := insert ⟨x, y, φ, .proc p⟩ s.duty }
  | .revoke x p => { s with pow := s.pow \ {(p, x)} }
  | .annul x p =>
      { s with pow := s.pow \ {(p, x)},
               duty := {b | b ∈ s.duty ∧ ¬ (b.bearer = x ∧ b.src = .proc p)} }
  | .acceptDec x p φ =>
      { s with acc := insert (x, φ) s.acc,
               duty := if ac then insert ⟨x, p, φ, .self⟩ s.duty else s.duty }

/-- An act without the power is a no-op (an attempted exercise that fails). -/
noncomputable def step (ac : Bool) (s : St ι K) (a : Act ι K) : St ι K :=
  if Can s a then eff ac s a else s

noncomputable def run (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) : ℕ → St ι K
  | 0 => R0
  | t + 1 => step ac (run ac R0 h t) (h t)

/-- The T_S initial state: no duties, no conferred powers. -/
def empty : St ι K := ⟨∅, ∅, ∅, ∅⟩

/-! ## 2. T_S as reachability from an empty R_0 -/

/-- b traces to an act of its bearer before t: a promise (or, if `ac`, an acceptance of a
decision) with b's content, or an acceptance of the procedure whose power produced b. -/
def Traced (ac : Bool) (h : ℕ → Act ι K) (t : ℕ) (b : Bond ι K) : Prop :=
  (b.src = .self ∧ ∃ s < t, h s = .promise b.bearer b.owedTo b.content ∨
      (ac = true ∧ h s = .acceptDec b.bearer b.owedTo b.content)) ∨
  (∃ p, b.src = .proc p ∧ ∃ s < t, ∃ e, h s = .accept b.bearer p e)

theorem traced_mono {ac : Bool} {h : ℕ → Act ι K} {t : ℕ} {b : Bond ι K}
    (hb : Traced ac h t b) : Traced ac h (t + 1) b := by
  rcases hb with ⟨h1, s, hs, h2⟩ | ⟨p, h1, s, hs, h2⟩
  · exact Or.inl ⟨h1, s, by omega, h2⟩
  · exact Or.inr ⟨p, h1, s, by omega, h2⟩

theorem traced_not_indep {ac : Bool} {h : ℕ → Act ι K} {t : ℕ} {b : Bond ι K}
    (hb : Traced ac h t b) : b.src ≠ .indep := by
  rcases hb with ⟨h1, _⟩ | ⟨p, h1, _⟩ <;> rw [h1] <;> simp

/-- 92.THM1 (T_S as reachability). From an empty R_0, under any history, every conferred power
traces to the subject's acceptance and every duty traces to an act of its bearer. -/
theorem ts_traced (ac : Bool) (h : ℕ → Act ι K) : ∀ t,
    (∀ q ∈ (run ac empty h t).pow, ∃ s < t, ∃ e, h s = .accept q.2 q.1 e) ∧
      (∀ b ∈ (run ac empty h t).duty, Traced ac h t b)
  | 0 => by simp [run, empty]
  | t + 1 => by
    obtain ⟨ihp, ihd⟩ := ts_traced ac h t
    have monop : ∀ q ∈ (run ac empty h t).pow, ∃ s < t + 1, ∃ e, h s = .accept q.2 q.1 e := by
      intro q hq; obtain ⟨s, hs, e, he⟩ := ihp q hq; exact ⟨s, by omega, e, he⟩
    have monod : ∀ b ∈ (run ac empty h t).duty, Traced ac h (t + 1) b :=
      fun b hb => traced_mono (ihd b hb)
    simp only [run, step]
    split_ifs with hc
    · cases ha : h t with
      | noop => rw [ha] at hc; exact ⟨monop, monod⟩
      | promise x y φ =>
        refine ⟨monop, fun b hb => ?_⟩
        simp only [eff, mem_insert_iff] at hb
        rcases hb with rfl | hb
        · exact Or.inl ⟨rfl, t, by omega, Or.inl ha⟩
        · exact monod b hb
      | accept x p e =>
        refine ⟨fun q hq => ?_, monod⟩
        simp only [eff, mem_insert_iff] at hq
        rcases hq with rfl | hq
        · exact ⟨t, by omega, e, ha⟩
        · exact monop q hq
      | decide p x y φ =>
        rw [ha] at hc
        refine ⟨monop, fun b hb => ?_⟩
        simp only [eff, mem_insert_iff] at hb
        rcases hb with rfl | hb
        · obtain ⟨s, hs, e, he⟩ := ihp (p, x) hc
          exact Or.inr ⟨p, rfl, s, by omega, e, he⟩
        · exact monod b hb
      | revoke x p =>
        exact ⟨fun q hq => monop q (by simp only [eff, mem_sdiff] at hq; exact hq.1), monod⟩
      | annul x p =>
        refine ⟨fun q hq => monop q (by simp only [eff, mem_sdiff] at hq; exact hq.1),
          fun b hb => monod b ?_⟩
        simp only [eff, mem_ofPred_eq] at hb; exact hb.1
      | acceptDec x p φ =>
        refine ⟨monop, fun b hb => ?_⟩
        simp only [eff] at hb
        split_ifs at hb with hac
        · rcases (mem_insert_iff.1 hb) with rfl | hb
          · exact Or.inl ⟨rfl, t, by omega, Or.inr ⟨hac, ha⟩⟩
          · exact monod b hb
        · exact monod b hb
    · exact ⟨monop, monod⟩

/-- 92.THM2 (characterisation). The bonds reachable from an empty R_0 are exactly the bonds
whose source is not independent. -/
theorem ts_reachable_iff (ac : Bool) (b : Bond ι K) :
    (∃ (h : ℕ → Act ι K) (t : ℕ), b ∈ (run ac empty h t).duty) ↔ b.src ≠ .indep := by
  constructor
  · rintro ⟨h, t, hb⟩
    exact traced_not_indep ((ts_traced ac h t).2 b hb)
  · obtain ⟨x, y, φ, src⟩ := b
    intro hs
    cases src with
    | self =>
      refine ⟨fun _ => .promise x y φ, 1, ?_⟩
      simp [run, step, Can, eff]
    | proc p =>
      refine ⟨fun n => if n = 0 then .accept x p false else .decide p x y φ, 2, ?_⟩
      simp [run, step, Can, eff, empty]
    | indep => exact absurd rfl hs

/-! ## 3. T_N: an R_0 that already has duties (or unconferred powers) -/

theorem step_keeps_nonproc (ac : Bool) (s : St ι K) (a : Act ι K) (b : Bond ι K)
    (hb : b ∈ s.duty) (hp : ∀ p, b.src ≠ .proc p) : b ∈ (step ac s a).duty := by
  unfold step
  split_ifs
  · cases a with
    | noop => exact hb
    | promise => exact mem_insert_of_mem _ hb
    | accept => exact hb
    | decide => exact mem_insert_of_mem _ hb
    | revoke => exact hb
    | annul x p => exact ⟨hb, fun h => hp p h.2⟩
    | acceptDec =>
      cases ac
      · exact hb
      · exact mem_insert_of_mem _ hb
  · exact hb

/-- 92.THM3 (T_N persistence) [by construction: no act touches independent bonds]. -/
theorem indep_persists (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) (b : Bond ι K)
    (hb : b ∈ R0.duty) (hi : b.src = .indep) : ∀ t, b ∈ (run ac R0 h t).duty
  | 0 => hb
  | t + 1 => step_keeps_nonproc ac _ _ b (indep_persists ac R0 h b hb hi t)
      (fun p h => by rw [hi] at h; cases h)

/-- A T_N initial state: one independent duty of `false` owed to `true`. -/
def tnDuty : St Bool Bool := ⟨{⟨false, true, true, .indep⟩}, ∅, ∅, ∅⟩

/-- A T_N initial state with no duties but an unconferred (natural) power of `true` over `false`. -/
def tnPower : St Bool Bool := ⟨∅, {(true, false)}, ∅, ∅⟩

/-- 92.CEX1 (T_S and T_N separately identifiable). Same history, same acts; R_0 differs; the
T_N bond is present at every time and is not reachable from empty. -/
theorem tn_padoa (ac : Bool) :
    (∀ t, (⟨false, true, true, .indep⟩ : Bond Bool Bool) ∈
        (run ac tnDuty (fun _ => .noop) t).duty) ∧
      ¬ ∃ (h : ℕ → Act Bool Bool) (t : ℕ),
        (⟨false, true, true, .indep⟩ : Bond Bool Bool) ∈ (run ac empty h t).duty :=
  ⟨indep_persists ac tnDuty _ _ rfl rfl, fun hx => (ts_reachable_iff ac _).1 hx rfl⟩

/-- 92.CEX2 ((f) for THM1: "no duties at R_0" is not enough). With a natural power in R_0 and
no duties, a decision yields a duty of `false` that traces to no act of `false`. -/
theorem tn_natural_power (ac : Bool) :
    let h : ℕ → Act Bool Bool := fun _ => .decide true false true true
    tnPower.duty = ∅ ∧
      (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈ (run ac tnPower h 1).duty ∧
      ¬ Traced ac h 1 ⟨false, true, true, .proc true⟩ := by
  intro h
  refine ⟨rfl, ?_, ?_⟩
  · simp [h, run, step, Can, eff, tnPower]
  · rintro (⟨h1, _⟩ | ⟨p, _, s, _, e, he⟩)
    · cases h1
    · simp [h] at he

/-! ## 4. Immunity: only x can subject x to p, and only x can withdraw it -/

/-- 92.THM4 (immunity preserved) [general]. If p has no power over x, no act other than x's
acceptance of p gives it one. In particular no exercise of anyone else's power removes x's
immunity. -/
theorem immunity_preserved (ac : Bool) (s : St ι K) (a : Act ι K) (x p : ι)
    (hout : (p, x) ∉ s.pow) (hno : ∀ e, a ≠ .accept x p e) : (p, x) ∉ (step ac s a).pow := by
  unfold step
  split_ifs
  · cases a with
    | accept x' p' e =>
      simp only [eff, mem_insert_iff, Prod.mk.injEq, not_or]
      refine ⟨?_, hout⟩
      rintro ⟨rfl, rfl⟩; exact hno e rfl
    | revoke => simp only [eff, mem_sdiff]; exact fun h => hout h.1
    | annul => simp only [eff, mem_sdiff]; exact fun h => hout h.1
    | noop => exact hout
    | promise => exact hout
    | decide => exact hout
    | acceptDec => exact hout
  · exact hout

/-- x's withdrawal cannot touch p's power over another z. -/
theorem revoke_only_own (ac : Bool) (s : St ι K) (x z p : ι) (hz : z ≠ x) :
    (step ac s (.revoke x p)).pow ∩ {(p, z)} = s.pow ∩ {(p, z)} := by
  unfold step
  split_ifs
  · ext q
    simp only [eff, mem_inter_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨⟨h1, fun h => hz (Prod.mk.inj h).2⟩, rfl⟩
  · rfl

/-- Entrenchment: x has a disability to withdraw (immunity of p's power against x). -/
theorem entrenched_no_exit (ac : Bool) (s : St ι K) (x p : ι) (he : (p, x) ∈ s.ent) :
    step ac s (.revoke x p) = s ∧ step ac s (.annul x p) = s := by
  constructor <;> (unfold step; rw [if_neg]; simp [Can, he])

/-! ## 5. Withdrawal: prospective vs retro-referring -/

/-- Prospective withdrawal never removes a duty. -/
theorem revoke_keeps_duties (ac : Bool) (s : St ι K) (x p : ι) :
    (step ac s (.revoke x p)).duty = s.duty := by
  unfold step; split_ifs <;> rfl

theorem revoke_removes (ac : Bool) (s : St ι K) (x p : ι) (hne : (p, x) ∉ s.ent) :
    (p, x) ∉ (step ac s (.revoke x p)).pow := by
  unfold step
  by_cases hp : (p, x) ∈ s.pow
  · rw [if_pos ⟨hp, hne⟩]; simp [eff]
  · split_ifs <;> simp_all [eff]

/-- One step after withdrawal: p's outputs on x are frozen (none added, none removed). -/
theorem step_frozen (ac : Bool) (s : St ι K) (a : Act ι K) (x p : ι)
    (hout : (p, x) ∉ s.pow) (hno : ∀ e, a ≠ .accept x p e) (y : ι) (φ : K) :
    ((⟨x, y, φ, .proc p⟩ : Bond ι K) ∈ (step ac s a).duty ↔ ⟨x, y, φ, .proc p⟩ ∈ s.duty) := by
  unfold step
  split_ifs with hc
  · cases a with
    | noop => rfl
    | promise => simp [eff]
    | accept => rfl
    | revoke => rfl
    | acceptDec =>
      cases ac <;> simp [eff]
    | decide p' x' y' φ' =>
      simp only [eff, mem_insert_iff, Bond.mk.injEq, Src.proc.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl, rfl⟩ | h)
        · exact absurd hc hout
        · exact h
      · exact Or.inr
    | annul x' p' =>
      simp only [eff, mem_ofPred_eq]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rintro ⟨rfl, hpp⟩
        simp only [Src.proc.injEq] at hpp
        subst hpp
        exact hout hc.1
  · rfl

/-- 92.THM5 (prospective exit). If x withdraws from p at t (not entrenched) and does not
re-accept p later, then from t+1 on the set of p's outputs binding x is exactly the set at t:
past outputs stay intact, later outputs never bind. -/
theorem prospective_exit (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) (x p : ι) (t : ℕ)
    (hr : h t = .revoke x p) (hne : (p, x) ∉ (run ac R0 h t).ent)
    (hno : ∀ n e, h (t + 1 + n) ≠ .accept x p e) :
    ∀ n, (p, x) ∉ (run ac R0 h (t + 1 + n)).pow ∧
      ∀ y φ, ((⟨x, y, φ, .proc p⟩ : Bond ι K) ∈ (run ac R0 h (t + 1 + n)).duty ↔
        ⟨x, y, φ, .proc p⟩ ∈ (run ac R0 h t).duty)
  | 0 => by
    refine ⟨?_, fun y φ => ?_⟩
    · show (p, x) ∉ (step ac (run ac R0 h t) (h t)).pow
      rw [hr]; exact revoke_removes ac _ x p hne
    · show _ ∈ (step ac (run ac R0 h t) (h t)).duty ↔ _
      rw [hr, revoke_keeps_duties]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := prospective_exit ac R0 h x p t hr hne hno n
    have e : t + 1 + (n + 1) = (t + 1 + n) + 1 := by omega
    rw [e]
    refine ⟨immunity_preserved ac _ _ x p ih1 (hno n), fun y φ => ?_⟩
    exact (step_frozen ac _ _ x p ih1 (hno n) y φ).trans (ih2 y φ)

/-- 92.THM6 (no rewriting of history) [general]. R_s depends only on the acts before s. So no
act at a time ≥ s, however its effect is defined, changes R_s. -/
theorem run_local (ac : Bool) (R0 : St ι K) (h h' : ℕ → Act ι K) :
    ∀ s, (∀ r < s, h r = h' r) → run ac R0 h s = run ac R0 h' s
  | 0, _ => rfl
  | s + 1, hag => by
    simp only [run]
    rw [run_local ac R0 h h' s fun r hr => hag r (by omega), hag s (by omega)]

/-- The Padoa pair for exit: accept at 0, decision at 1, then withdrawal at 2,
prospective (`revoke`) or retro-referring (`annul`). -/
def hExit (retro : Bool) : ℕ → Act Bool Bool := fun n =>
  if n = 0 then .accept false true false
  else if n = 1 then .decide true false true true
  else if retro then .annul false true else .revoke false true

/-- 92.CEX3. The two histories agree before 2, so R_2 agrees (the bond is present in both);
at 3 the prospective withdrawal keeps the past output and the annulment removes it. -/
theorem exit_padoa (ac : Bool) :
    run ac empty (hExit true) 2 = run ac empty (hExit false) 2 ∧
      (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈ (run ac empty (hExit true) 2).duty ∧
      (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈ (run ac empty (hExit false) 3).duty ∧
      (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∉ (run ac empty (hExit true) 3).duty := by
  refine ⟨run_local ac empty _ _ 2 fun r hr => ?_, ?_, ?_, ?_⟩
  · interval_cases r <;> rfl
  · simp [run, step, Can, eff, empty, hExit]
  · simp [run, step, Can, eff, empty, hExit]
  · simp [run, step, Can, eff, empty, hExit]

/-! ## 6. Is accepting a decision a committing act? (89.OPEN1) -/

/-- Everything but duties is independent of `ac`. -/
theorem ac_only_duty (R0 : St ι K) (h : ℕ → Act ι K) : ∀ t,
    (run true R0 h t).pow = (run false R0 h t).pow ∧ (run true R0 h t).ent = (run false R0 h t).ent ∧
      (run true R0 h t).acc = (run false R0 h t).acc
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hp, he, ha⟩ := ac_only_duty R0 h t
    simp only [run, step]
    have hc : Can (run true R0 h t) (h t) ↔ Can (run false R0 h t) (h t) := by
      cases h t <;> simp [Can, hp, he]
    by_cases c : Can (run true R0 h t) (h t)
    · rw [if_pos c, if_pos (hc.1 c)]
      cases h t <;> simp [eff, hp, he, ha]
    · rw [if_neg c, if_neg (fun c' => c (hc.2 c'))]
      exact ⟨hp, he, ha⟩

/-- Without `ac`, accepting a decision changes no duty (58: an attitude, not a commitment). -/
theorem accDec_idle (s : St ι K) (x p : ι) (φ : K) :
    (step false s (.acceptDec x p φ)).duty = s.duty := by
  unfold step; split_ifs <;> simp [eff]

/-- Accept the procedure, a decision, accept the decision, annul. -/
def hAcc : ℕ → Act Bool Bool := fun n =>
  if n = 0 then .accept false true false
  else if n = 1 then .decide true false true true
  else if n = 2 then .acceptDec false true true
  else .annul false true

/-- 92.CEX4 (Padoa pair for 89.OPEN1). Same R_0, same acts, same powers, entrenchments and
acceptance attitudes at every time; at 4 the committing model still binds `false` to the content
(by its own act) and the non-committing model does not. -/
theorem acceptance_padoa :
    (∀ t, (run true empty hAcc t).pow = (run false empty hAcc t).pow ∧
        (run true empty hAcc t).ent = (run false empty hAcc t).ent ∧
        (run true empty hAcc t).acc = (run false empty hAcc t).acc) ∧
      ((false, true) ∈ (run false empty hAcc 4).acc) ∧
      (⟨false, true, true, .self⟩ : Bond Bool Bool) ∈ (run true empty hAcc 4).duty ∧
      (⟨false, true, true, .self⟩ : Bond Bool Bool) ∉ (run false empty hAcc 4).duty ∧
      (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∉ (run true empty hAcc 4).duty := by
  refine ⟨ac_only_duty empty hAcc, ?_, ?_, ?_, ?_⟩ <;>
    simp [run, step, Can, eff, empty, hAcc]

/-! ## 7. Revision by a chooser (88.OPEN1) -/

variable {X : Type*}

/-- Copies of 88's `JointWill.ov` and `JointWill.Wof` (identical definitions; equal to the
originals by `ov_eq_jointWill` and `wof_eq_jointWill` below). -/
def ov (L : ι → ℕ → Set X) (t : ℕ) : Set X := ⋂ i, L i t

theorem ov_subset (L : ι → ℕ → Set X) (i : ι) (t : ℕ) : ov L t ⊆ L i t := iInter_subset _ i

def Wof (L : ι → ℕ → Set X) (c : ℕ → Bool) : ℕ → Set X
  | 0 => ov L 0
  | t + 1 => if c t then ov L (t + 1) else Wof L c t

/-- Emergent joint will revised by selection: at a revision, W becomes the overlap cut down by
a chooser's selection `ch t` (17 M2, inner selection). -/
def Wsel (L : ι → ℕ → Set X) (c : ℕ → Bool) (ch : ℕ → Set X) : ℕ → Set X
  | 0 => ov L 0
  | t + 1 => if c t then ov L (t + 1) ∩ ch t else Wsel L c ch t

/-- Selecting everything is 88's reset rule. -/
theorem wsel_univ (L : ι → ℕ → Set X) (c : ℕ → Bool) :
    ∀ t, Wsel L c (fun _ => univ) t = Wof L c t
  | 0 => rfl
  | t + 1 => by simp only [Wsel, Wof, inter_univ, wsel_univ L c t]

/-- 92.THM7 ((f) for irreducibility). A chooser who selects exactly their own current will adds
nothing: W is again 88's `Wof`, a function of the will history and the revision record. -/
theorem wsel_own_will (L : ι → ℕ → Set X) (c : ℕ → Bool) (p : ι) :
    ∀ t, Wsel L c (fun t => L p (t + 1)) t = Wof L c t
  | 0 => rfl
  | t + 1 => by
    simp only [Wsel, Wof, wsel_own_will L c p t]
    have : ov L (t + 1) ∩ L p (t + 1) = ov L (t + 1) :=
      inter_eq_left.2 (ov_subset L p (t + 1))
    rw [this]

/-- 92.THM8 (irreducibility under free choice). If the chooser (party 0) may select any subset of
their own will (a free act, P2), W at 1 is not a function of the will history and the revision
record. [Model; the residue is the chooser's act.] -/
theorem wsel_irreducible :
    ¬ ∃ F : (Fin 2 → ℕ → Set Bool) → (ℕ → Bool) → Set Bool,
      ∀ L c ch, (∀ t, ch t ⊆ L 0 (t + 1)) → Wsel L c ch 1 = F L c := by
  rintro ⟨F, hF⟩
  have h1 := hF (fun _ _ => univ) (fun _ => true) (fun _ => {true}) fun _ => subset_univ _
  have h2 := hF (fun _ _ => univ) (fun _ => true) (fun _ => {false}) fun _ => subset_univ _
  have := h1.trans h2.symm
  have hm : (true : Bool) ∈ Wsel (fun (_ : Fin 2) (_ : ℕ) => (univ : Set Bool)) (fun _ => true)
      (fun _ => {true}) 1 := by simp [Wsel, ov]
  rw [this] at hm
  simp [Wsel, ov] at hm

/-- W is still a function of the will history, the revision record and the choice record. -/
theorem wsel_local (L : ι → ℕ → Set X) (c : ℕ → Bool) (ch ch' : ℕ → Set X) :
    ∀ t, (∀ s < t, ch s = ch' s) → Wsel L c ch t = Wsel L c ch' t
  | 0, _ => rfl
  | t + 1, hag => by
    simp only [Wsel]
    rw [wsel_local L c ch ch' t fun s hs => hag s (by omega), hag t (by omega)]

/-! ## 8. A dynamic route to linking F-S (tenth audit, 91.REV1) -/

/-- Rectangle (same shape as `UnityLink.IsRect`, inlined). -/
def IsRect {α β : Type*} (W : Set (α × β)) : Prop :=
  ∀ a b a' b', (a, b) ∈ W → (a', b') ∈ W → (a, b') ∈ W

def diag2 : Set (Bool × Bool) := {x | x.1 = x.2}

theorem diag2_not_rect : ¬ IsRect diag2 := by
  intro h
  have := h true true false false rfl rfl
  simp [diag2] at this

theorem rect_inter {α β : Type*} {U V : Set (α × β)} (hU : IsRect U) (hV : IsRect V) :
    IsRect (U ∩ V) := fun a b a' b' h1 h2 => ⟨hU a b a' b' h1.1 h2.1, hV a b a' b' h1.2 h2.2⟩

theorem rect_iInter {ι' α β : Type*} {U : ι' → Set (α × β)} (hU : ∀ i, IsRect (U i)) :
    IsRect (⋂ i, U i) := by
  intro a b a' b' h1 h2
  simp only [mem_iInter] at *
  exact fun i => hU i a b a' b' (h1 i) (h2 i)

/-- 92.THM9 (rectangles in, rectangles out) [general]. If every individual will and every
selection is a rectangle, the selected joint will is a rectangle at every time: no linking. -/
theorem wsel_rect {ι' α β : Type*} (L : ι' → ℕ → Set (α × β)) (c : ℕ → Bool)
    (ch : ℕ → Set (α × β)) (hL : ∀ i t, IsRect (L i t)) (hch : ∀ t, IsRect (ch t)) :
    ∀ t, IsRect (Wsel L c ch t)
  | 0 => rect_iInter fun i => hL i 0
  | t + 1 => by
    simp only [Wsel]
    split_ifs
    · exact rect_inter (rect_iInter fun i => hL i (t + 1)) (hch t)
    · exact wsel_rect L c ch hL hch t

/-- Role-restricted wills: A wills only about its own act (any), B likewise. Both are the full
rectangle, so the overlap is univ. -/
def roleL : Fin 2 → ℕ → Set (Bool × Bool) := fun _ _ => univ

/-- 92.CEX5 (dynamic linking F-S). From role-restricted (rectangular) individual wills, a
revision whose selection is the chooser's free act `diag2` (within the chooser's will) gives a
linking joint will at time 1; selecting univ instead gives 88's `Wof`, a rectangle. -/
theorem wsel_linking :
    (∀ i t, IsRect (roleL i t)) ∧ (∀ t, diag2 ⊆ roleL 0 (t + 1)) ∧
      Wsel roleL (fun _ => true) (fun _ => diag2) 1 = diag2 ∧
      ¬ IsRect (Wsel roleL (fun _ => true) (fun _ => diag2) 1) ∧
      IsRect (Wof roleL (fun _ => true) 1) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => mem_univ _, fun _ => subset_univ _, ?_, ?_, ?_⟩
  · ext x; simp [Wsel, ov, roleL]
  · have : Wsel roleL (fun _ => true) (fun _ => diag2) 1 = diag2 := by
      ext x; simp [Wsel, ov, roleL]
    rw [this]; exact diag2_not_rect
  · intro _ _ _ _ _ _; simp [Wof, ov, roleL]

/-! ## 9. Bridges to 88 and 86 -/

theorem ov_eq_jointWill (L : ι → ℕ → Set X) (t : ℕ) : ov L t = JointWill.ov L t := rfl

theorem wof_eq_jointWill (L : ι → ℕ → Set X) (c : ℕ → Bool) :
    ∀ t, Wof L c t = JointWill.Wof L c t
  | 0 => rfl
  | t + 1 => by
    simp only [Wof, JointWill.Wof, wof_eq_jointWill L c t]
    rfl

theorem isRect_iff_unityLink {α β : Type*} (W : Set (α × β)) :
    IsRect W ↔ UnityLink.IsRect W := Iff.rfl

end Agree.Powers
