/-
Stage 101. Attitude and bond: commitment-as-attitude and commitment-as-bond as coexisting, independently
variable properties.

One combined, time-indexed model:
  * attitudes of each agent: first-order will `L`, second-order will `K` (95's `Will2`),
    third-order will `M` (a will about one's own second-order will);
  * the act record `h` (promise, release by the promisee, revocation by the promiser);
  * the validity record `vd` of the act at each time (capacity, uncoerced, understood, genuine);
  * the outcome record `out`;
  * normative parameters: the self-binding rule `E` (97), a starting bond `pre` (T_N if true),
    and whether revocation is permitted `rv`;
  * a mode: `ext` (bond depends on the valid act only), `sinc` (bond also needs the inner
    intention at the time of the act), `cont` (bond also lapses when the intention lapses).
-/
import Mathlib
import Agree.WillOrders
import Agree.BindingNorm
import Agree.Hohfeld
import Agree.Abide

namespace Agree.AttitudeBond

open Set Classical Agree.WillOrders Agree.Abide

/-! ## 0. The combined model -/

inductive PAct (ι X : Type*) where
  | noop
  | promise (x y : ι) (φ : Set X)
  | release (y x : ι) (φ : Set X)
  | revoke (x y : ι) (φ : Set X)

/-- Validity conditions of the act performed at a time: facts about the act, not attitudes about
its content. -/
structure Validity where
  cap : Bool
  free : Bool
  und : Bool
  gen : Bool

def Validity.ok (v : Validity) : Prop :=
  v.cap = true ∧ v.free = true ∧ v.und = true ∧ v.gen = true

def okV : Validity := ⟨true, true, true, true⟩

theorem okV_ok : okV.ok := ⟨rfl, rfl, rfl, rfl⟩

structure World (ι X : Type*) where
  L : ι → ℕ → Set X
  K : ι → ℕ → Will2 X
  M : ι → ℕ → Set (Will2 X)
  h : ℕ → PAct ι X
  vd : ℕ → Validity
  out : ℕ → Option X

structure Norm (ι : Type*) where
  E : ℕ → Set ι
  pre : Prop
  rv : Prop

inductive Mode | ext | sinc | cont
  deriving DecidableEq

variable {ι X : Type*}

/-- (i) willing the outcome: the first-order will accepts only φ-outcomes. -/
def WillsOut (w : World ι X) (x : ι) (φ : Set X) (t : ℕ) : Prop := w.L x t ⊆ φ

/-- (ii) intending to fulfil (commitment as attitude): the second-order will allows only
first-order wills within φ. -/
def Intends (w : World ι X) (x : ι) (φ : Set X) (t : ℕ) : Prop := w.K x t ⊆ within φ

/-- (iii) willing to maintain that intention: the third-order will allows only intending
second-order wills. -/
def Maintains (w : World ι X) (x : ι) (φ : Set X) (t : ℕ) : Prop :=
  w.M x t ⊆ {K' | K' ⊆ within φ}

/-- (iv) undertaking a valid promise. -/
def Undertakes (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  w.h t = .promise x y φ ∧ (w.vd t).ok

/-- The outcome record shows a φ-outcome at t. -/
def OutIn (w : World ι X) (φ : Set X) (t : ℕ) : Prop := ∃ o, w.out t = some o ∧ o ∈ φ

/-- Creation of the bond by the act at t, under a mode. -/
def Creates (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  Undertakes w x y φ t ∧ x ∈ N.E t ∧ (m ≠ .ext → Intends w x φ t)

/-- Legitimate termination at t: release by the promisee, permitted revocation by the promiser,
or fulfilment (a φ-outcome). -/
def Ext (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  (w.h t = .release y x φ ∧ (w.vd t).ok) ∨ (N.rv ∧ w.h t = .revoke x y φ ∧ (w.vd t).ok) ∨
    OutIn w φ t

/-- Lapse of the bond with the intention (mode `cont` only). -/
def Lapse (m : Mode) (w : World ι X) (x : ι) (φ : Set X) (t : ℕ) : Prop :=
  m = .cont ∧ ¬ Intends w x φ t

/-- (v) the bond: x is bound to y to see to φ at t. -/
def Bound (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) : ℕ → Prop
  | 0 => N.pre
  | t + 1 => Creates m N w x y φ t ∨
      (Bound m N w x y φ t ∧ ¬ Ext N w x y φ t ∧ ¬ Lapse m w x φ t)

/-- (v') acquiring the obligation at t (an event). -/
def Acquires (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  ¬ Bound m N w x y φ t ∧ Bound m N w x y φ (t + 1)

/-- (vi) fulfilling the obligation. -/
def Fulfils (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  Bound m N w x y φ t ∧ OutIn w φ t

/-- The composite "sincerely bound". -/
def SinBound (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  Bound m N w x y φ t ∧ Intends w x φ t

/-- The promisee's claim, as a Hohfeld frame at t (correlative by construction, 90). -/
def frameAt (m : Mode) (N : Norm ι) (w : World ι X) (t : ℕ) : Hohfeld.Frame ι (Set X) :=
  ⟨fun a b ψ k => k = .duty ∧ Bound m N w a b ψ t⟩

/-! ## 1. Derivability and the genuine dependencies -/

/-- AB.THM1a [immediate]. Commitment as attitude is membership of the second-order will in
95's `within`-family: every allowed first-order will lies within φ. -/
theorem intends_iff (w : World ι X) (x : ι) (φ : Set X) (t : ℕ) :
    Intends w x φ t ↔ ∀ L' ∈ w.K x t, L' ∈ within φ := Iff.rfl

/-- AB.THM1b [general, small]. Intention plus faithfulness to it (no level conflict, 95) gives
willing the outcome. Neither alone does (see `six_realise`). -/
theorem intends_faithful_wills (w : World ι X) (x : ι) (φ : Set X) (t : ℕ)
    (hi : Intends w x φ t) (hf : w.L x t ∈ w.K x t) : WillsOut w x φ t :=
  hi hf

theorem not_levelConflict_iff (w : World ι X) (x : ι) (t : ℕ) :
    ¬ LevelConflict (w.L x) (w.K x) t ↔ w.L x t ∈ w.K x t := not_not

/-- AB.THM2 [immediate]. The claim is correlative to the bond (Hohfeld). -/
theorem claim_iff_bound (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) :
    Hohfeld.Claim (frameAt m N w t) y x φ ↔ Bound m N w x y φ t := by
  simp [Hohfeld.Claim, frameAt]

/-- AB.THM3 [general]. Acquisition is an act: becoming bound at t needs, at t, a valid
undertaking by a holder of the self-binding power (and, if the mode is not `ext`, the
intention). All modes, any start. -/
theorem acquires_needs (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (ha : Acquires m N w x y φ t) :
    Undertakes w x y φ t ∧ x ∈ N.E t ∧ (m ≠ .ext → Intends w x φ t) := by
  obtain ⟨h0, h1⟩ := ha
  rcases h1 with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 h0

/-- AB.THM4 [general]. Clean start (T_S): every bond at t was created at an earlier time. -/
theorem bound_traces (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X)
    (hpre : ¬ N.pre) : ∀ t, Bound m N w x y φ t → ∃ s < t, Creates m N w x y φ s
  | 0, hb => absurd hb hpre
  | t + 1, hb => by
    rcases hb with hb | ⟨hb, -⟩
    · exact ⟨t, by omega, hb⟩
    · obtain ⟨s, hs, hc⟩ := bound_traces m N w x y φ hpre t hb
      exact ⟨s, by omega, hc⟩

/-- AB.THM5 [immediate]. Undertaking by a holder binds, in `ext` alone; in the other modes
together with the intention. -/
theorem undertakes_binds (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (hu : Undertakes w x y φ t) (hE : x ∈ N.E t) (hi : m ≠ .ext → Intends w x φ t) :
    Bound m N w x y φ (t + 1) := Or.inl ⟨hu, hE, hi⟩

/-- AB.THM6 [immediate]. Fulfilling the obligation presupposes the bond. -/
theorem fulfils_bound (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (hf : Fulfils m N w x y φ t) : Bound m N w x y φ t := hf.1

/-- AB.THM7 [immediate]. Any validity defect blocks creation in every mode. -/
theorem defect_blocks (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (hd : (w.vd t).cap = false ∨ (w.vd t).free = false ∨ (w.vd t).und = false ∨
      (w.vd t).gen = false) : ¬ Creates m N w x y φ t := by
  rintro ⟨⟨-, h1, h2, h3, h4⟩, -⟩
  rcases hd with h | h | h | h <;> simp_all

/-- AB.THM8 [general]. Termination: an extinguishing event at t, with no new creation at t,
ends the bond at t + 1 (every mode). -/
theorem ext_terminates (m : Mode) (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (he : Ext N w x y φ t) (hc : ¬ Creates m N w x y φ t) : ¬ Bound m N w x y φ (t + 1) := by
  rintro (h | ⟨-, h, -⟩)
  · exact hc h
  · exact h he

/-! ## 2. Persistence, locality, attitude-invariance -/

/-- AB.THM9 [general]. Outside `cont`, a bond persists through any attitudes until an
extinguishing event. -/
theorem bound_persist (m : Mode) (hm : m ≠ .cont) (N : Norm ι) (w : World ι X) (x y : ι)
    (φ : Set X) (t : ℕ) (hb : Bound m N w x y φ t) :
    ∀ k, (∀ u, t ≤ u → u < t + k → ¬ Ext N w x y φ u) → Bound m N w x y φ (t + k)
  | 0, _ => hb
  | k + 1, hn => by
    have ih := bound_persist m hm N w x y φ t hb k
      (fun u h1 h2 => hn u h1 (by omega))
    exact Or.inr ⟨ih, hn (t + k) (by omega) (by omega), fun h => hm h.1⟩

/-- AB.THM10 [general]. Locality: the bond at t depends on the act, validity and outcome
records and on the promiser's second-order will at times before t, and on nothing else (no
first- or third-order will, no other agent's attitudes, no later attitude). -/
theorem bound_congr (m : Mode) (N : Norm ι) (w w' : World ι X) (x y : ι) (φ : Set X)
    (hh : w.h = w'.h) (hv : w.vd = w'.vd) (ho : w.out = w'.out) :
    ∀ t, (∀ u < t, w.K x u = w'.K x u) → (Bound m N w x y φ t ↔ Bound m N w' x y φ t)
  | 0, _ => Iff.rfl
  | t + 1, hK => by
    have ih := bound_congr m N w w' x y φ hh hv ho t (fun u hu => hK u (by omega))
    have hi : Intends w x φ t ↔ Intends w' x φ t := by
      simp only [Intends, hK t (by omega)]
    simp only [Bound, Creates, Undertakes, Ext, OutIn, Lapse, hh, hv, ho, hi, ih]

/-- AB.THM11 [general]. Under `ext` the bond is invariant under every change of every agent's
attitudes, at every time. -/
theorem ext_attitude_invariant (N : Norm ι) (w w' : World ι X) (x y : ι) (φ : Set X)
    (hh : w.h = w'.h) (hv : w.vd = w'.vd) (ho : w.out = w'.out) :
    ∀ t, Bound .ext N w x y φ t ↔ Bound .ext N w' x y φ t
  | 0 => Iff.rfl
  | t + 1 => by
    have ih := ext_attitude_invariant N w w' x y φ hh hv ho t
    simp only [Bound, Creates, Undertakes, Ext, OutIn, Lapse, hh, hv, ho, ih, ne_eq,
      not_true_eq_false, false_imp_iff, reduceCtorEq, false_and, not_false_eq_true, and_true]

/-- AB.THM12 [general]. Under `ext` the promisee's claim is a function of the act record
(acts, validity, outcomes). -/
theorem ext_claim_of_record (N : Norm ι) (x y : ι) (φ : Set X) (t : ℕ) :
    ∃ F : (ℕ → PAct ι X) × (ℕ → Validity) × (ℕ → Option X) → Prop,
      ∀ w : World ι X, Hohfeld.Claim (frameAt .ext N w t) y x φ ↔ F (w.h, w.vd, w.out) := by
  refine ⟨fun r => Bound .ext N ⟨fun _ _ => ∅, fun _ _ => ∅, fun _ _ => ∅, r.1, r.2.1, r.2.2⟩
    x y φ t, fun w => ?_⟩
  rw [claim_iff_bound]
  exact ext_attitude_invariant N w ⟨fun _ _ => ∅, fun _ _ => ∅, fun _ _ => ∅, w.h, w.vd, w.out⟩
    x y φ rfl rfl rfl t

/-- AB.THM13 [general]. No extinction by disposition outside `cont`: once bound at t, a change
of the promiser's attitudes at t or later (acts unchanged) cannot end the bond before an
extinguishing event. -/
theorem no_private_extinction (m : Mode) (hm : m ≠ .cont) (N : Norm ι) (w w' : World ι X)
    (x y : ι) (φ : Set X) (t k : ℕ) (hh : w.h = w'.h) (hv : w.vd = w'.vd) (ho : w.out = w'.out)
    (hK : ∀ u < t, w.K x u = w'.K x u) (hb : Bound m N w x y φ t)
    (hn : ∀ u, t ≤ u → u < t + k → ¬ Ext N w x y φ u) : Bound m N w' x y φ (t + k) := by
  have hb' := (bound_congr m N w w' x y φ hh hv ho t hK).1 hb
  refine bound_persist m hm N w' x y φ t hb' k (fun u h1 h2 => ?_)
  have := hn u h1 h2
  simpa only [Ext, OutIn, hh, hv, ho] using this

/-- AB.THM14 [general]. Without a permission to revoke, the promiser cannot end the bond by
any act or attitude of its own: only the promisee's release or fulfilment ends it. -/
theorem promiser_cannot_exit (m : Mode) (hm : m ≠ .cont) (N : Norm ι) (hrv : ¬ N.rv)
    (w : World ι X) (x y : ι) (φ : Set X) (t k : ℕ) (hb : Bound m N w x y φ t)
    (hn : ∀ u, t ≤ u → u < t + k → w.h u ≠ .release y x φ ∧ ¬ OutIn w φ u) :
    Bound m N w x y φ (t + k) := by
  refine bound_persist m hm N w x y φ t hb k (fun u h1 h2 => ?_)
  obtain ⟨hr, ho⟩ := hn u h1 h2
  rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
  · exact hr h
  · exact hrv h
  · exact ho h

/-- AB.THM15 [general]. Under `cont` the bond needs the intention one step earlier. -/
theorem cont_needs_intent (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (hb : Bound .cont N w x y φ (t + 1)) : Intends w x φ t := by
  rcases hb with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact h (by decide)
  · by_contra hi; exact h ⟨rfl, hi⟩

/-- AB.THM16 [general]. Under `sinc` a bond's onset needs the intention at the onset. -/
theorem sinc_onset_intent (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (h0 : ¬ Bound .sinc N w x y φ t) (h1 : Bound .sinc N w x y φ (t + 1)) : Intends w x φ t :=
  (acquires_needs .sinc N w x y φ t ⟨h0, h1⟩).2.2 (by decide)

/-- AB.THM17 [general]. Under `sinc` from a clean start, every bond had a sincere onset
(though the composite "sincerely bound" need not hold now). -/
theorem sinc_sincere_origin (N : Norm ι) (hpre : ¬ N.pre) (w : World ι X) (x y : ι)
    (φ : Set X) (t : ℕ) (hb : Bound .sinc N w x y φ t) :
    ∃ s < t, Undertakes w x y φ s ∧ Intends w x φ s := by
  obtain ⟨s, hs, hu, -, hi⟩ := bound_traces .sinc N w x y φ hpre t hb
  exact ⟨s, hs, hu, hi (by decide)⟩


/-! ## 3. Sincerity as a folded validity condition; the bridge to 97's `runR` -/

/-- The act at n is sincere: if it is a promise, its maker intends its content. -/
def sincereAt (w : World ι X) (n : ℕ) : Prop :=
  match w.h n with
  | .promise a _ ψ => Intends w a ψ n
  | _ => True

/-- Fold sincerity into the `gen` field of the validity record. -/
noncomputable def fold (w : World ι X) : World ι X :=
  { w with vd := fun n => { w.vd n with gen := (w.vd n).gen && decide (sincereAt w n) } }

theorem ext_fold (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) :
    Ext N (fold w) x y φ t ↔ Ext N w x y φ t := by
  cases hh : w.h t <;> simp [Ext, OutIn, fold, sincereAt, hh, Validity.ok]

/-- AB.THM18 [general]. `sinc` is `ext` with sincerity folded into the validity record: the bond
algebra cannot tell an attitude condition from an act condition. -/
theorem sinc_eq_ext_fold (N : Norm ι) (w : World ι X) (x y : ι) (φ : Set X) :
    ∀ t, Bound .sinc N w x y φ t ↔ Bound .ext N (fold w) x y φ t
  | 0 => Iff.rfl
  | t + 1 => by
    have ih := sinc_eq_ext_fold N w x y φ t
    have he := ext_fold N w x y φ t
    have hc : Creates .sinc N w x y φ t ↔ Creates .ext N (fold w) x y φ t := by
      simp only [Creates, Undertakes]
      constructor
      · rintro ⟨⟨hh, hv⟩, hE, hi⟩
        have hi' := hi (by decide)
        refine ⟨⟨hh, ?_⟩, hE, fun h => absurd rfl h⟩
        obtain ⟨h1, h2, h3, h4⟩ := hv
        simp [fold, sincereAt, hh, Validity.ok, h1, h2, h3, h4, hi']
      · rintro ⟨⟨hh, hv⟩, hE, -⟩
        have hh' : w.h t = .promise x y φ := hh
        simp [fold, sincereAt, hh', Validity.ok] at hv
        exact ⟨⟨hh', hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩, hE, fun _ => hv.2.2.2.2⟩
    simp only [Bound, hc, he, ih, Lapse, reduceCtorEq, false_and, not_false_eq_true, and_true]

/-- Projection of the act record to 92's acts: valid promises pass, all else is no act. -/
noncomputable def proj (w : World ι X) (n : ℕ) : Powers.Act ι (Set X) :=
  match w.h n with
  | .promise a b ψ => if (w.vd n).ok then .promise a b ψ else .noop
  | _ => .noop

theorem mem_stepR_promise {K : Type*} (E : Set ι) (s : Powers.St ι K) (a c : ι) (ψ : K)
    (bd : Powers.Bond ι K) :
    bd ∈ (BindingNorm.stepR false E s (.promise a c ψ)).duty ↔
      (a ∈ E ∧ bd = ⟨a, c, ψ, .self⟩) ∨ bd ∈ s.duty := by
  by_cases ha : a ∈ E <;> simp [BindingNorm.stepR, BindingNorm.CanR, Powers.eff, ha]

/-- AB.THM19 [general]. Bridge: on histories without extinguishing events, the `ext` bond from a
clean start is exactly 97's `runR` duty on the validity-filtered act record. -/
theorem bridge_ext (N : Norm ι) (hpre : ¬ N.pre) (w : World ι X) (x y : ι) (φ : Set X)
    (hn : ∀ u, ¬ Ext N w x y φ u) : ∀ t, Bound .ext N w x y φ t ↔
      (⟨x, y, φ, .self⟩ : Powers.Bond ι (Set X)) ∈
        (BindingNorm.runR false N.E Powers.empty (proj w) t).duty
  | 0 => by simp [Bound, BindingNorm.runR, Powers.empty, hpre]
  | t + 1 => by
    have ih := bridge_ext N hpre w x y φ hn t
    simp only [Bound, BindingNorm.runR, hn t, not_false_eq_true, Lapse,
      reduceCtorEq, false_and, and_true]
    rw [ih]
    cases hh : w.h t with
    | promise a c ψ =>
      by_cases hv : (w.vd t).ok
      · have hp : proj w t = .promise a c ψ := by simp [proj, hh, hv]
        rw [hp, mem_stepR_promise]
        simp only [Creates, Undertakes, hh, hv, PAct.promise.injEq, Powers.Bond.mk.injEq,
          and_true, ne_eq, not_true_eq_false, false_imp_iff]
        constructor
        · rintro (⟨⟨rfl, rfl, rfl⟩, hE⟩ | h)
          · exact Or.inl ⟨hE, rfl, rfl, rfl⟩
          · exact Or.inr h
        · rintro (⟨hE, rfl, rfl, rfl⟩ | h)
          · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, hE⟩
          · exact Or.inr h
      · have hp : proj w t = .noop := by simp [proj, hh, hv]
        rw [hp, BindingNorm.stepR_noop]
        simp [Creates, Undertakes, hv]
    | noop =>
      have hp : proj w t = .noop := by simp [proj, hh]
      rw [hp, BindingNorm.stepR_noop]; simp [Creates, Undertakes, hh]
    | release a c ψ =>
      have hp : proj w t = .noop := by simp [proj, hh]
      rw [hp, BindingNorm.stepR_noop]; simp [Creates, Undertakes, hh]
    | revoke a c ψ =>
      have hp : proj w t = .noop := by simp [proj, hh]
      rw [hp, BindingNorm.stepR_noop]; simp [Creates, Undertakes, hh]

/-- AB.THM19' [general]. The same for `sinc`, on the record filtered by validity and sincerity:
the sincerity law acts as a filter on which acts count as exercises of the power (97's `blk`,
with an attitude-dependent filter). -/
theorem bridge_sinc (N : Norm ι) (hpre : ¬ N.pre) (w : World ι X) (x y : ι) (φ : Set X)
    (hn : ∀ u, ¬ Ext N w x y φ u) (t : ℕ) : Bound .sinc N w x y φ t ↔
      (⟨x, y, φ, .self⟩ : Powers.Bond ι (Set X)) ∈
        (BindingNorm.runR false N.E Powers.empty (proj (fold w)) t).duty := by
  rw [sinc_eq_ext_fold]
  exact bridge_ext N hpre (fold w) x y φ (fun u => by rw [ext_fold]; exact hn u) t

/-! ## 4. Models -/

def phi : Set Bool := {true}

def Kc (b : Bool) : Will2 Bool := if b then within phi else univ
def Lc (b : Bool) : Set Bool := if b then phi else univ
def Mc (b : Bool) : Set (Will2 Bool) := if b then {within phi} else univ

theorem univ_not_within : ¬ (univ : Set Bool) ⊆ phi := by
  intro h; have := h (mem_univ false); simp [phi] at this

theorem Kc_iff (b : Bool) : Kc b ⊆ within phi ↔ b = true := by
  cases b
  · simp only [Kc, Bool.false_eq_true, ↓reduceIte, univ_subset_iff, iff_false]
    intro h
    have : (univ : Set Bool) ∈ within phi := h ▸ mem_univ _
    exact univ_not_within this
  · simp [Kc]

theorem Lc_iff (b : Bool) : Lc b ⊆ phi ↔ b = true := by
  cases b
  · simpa [Lc] using univ_not_within
  · simp [Lc]

theorem Mc_iff (b : Bool) : Mc b ⊆ {K' | K' ⊆ within phi} ↔ b = true := by
  cases b
  · simp only [Mc, Bool.false_eq_true, ↓reduceIte, univ_subset_iff, iff_false]
    intro h
    have : (univ : Will2 Bool) ∈ {K' : Will2 Bool | K' ⊆ within phi} := h ▸ mem_univ _
    exact Bool.false_ne_true ((Kc_iff false).1 this)
  · simp [Mc]

/-! ### 4a. The six notions at one time -/

/-- The witness world for a pattern `b1 … b6` (properties read at t = 1, bond and fulfilment at
t + 1 = 2). The promiser is `false`, the promisee `true`. -/
def w6 (b1 b2 b3 b4 b5 b6 : Bool) : World Bool Bool where
  L := fun _ n => if n = 1 then Lc b1 else univ
  K := fun _ n => if n = 1 then Kc b2 else within phi
  M := fun _ n => if n = 1 then Mc b3 else univ
  h := fun n => if n = 0 then (if b5 then .promise false true phi else .noop)
    else if n = 1 then (if b4 then .promise false true phi else .noop) else .noop
  vd := fun _ => okV
  out := fun n => if n = 2 ∧ b6 = true then some true else none

def N6 (E1 : Set Bool) : Norm Bool := ⟨fun n => if n = 0 then univ else E1, False, False⟩

theorem w6_bound2 (m : Mode) (hm : m ≠ .cont) (E1 : Set Bool) (b1 b2 b3 b4 b5 b6 : Bool) :
    Bound m (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 2 ↔
      (b5 = true ∨ (b4 = true ∧ false ∈ E1 ∧ (m ≠ .ext → b2 = true))) := by
  have hl : ¬ Lapse m (w6 b1 b2 b3 b4 b5 b6) false phi 1 := fun h => hm h.1
  have hext : ¬ Ext (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 1 := by
    simp [Ext, OutIn, w6, N6]; split_ifs <;> simp
  have hc0 : Creates m (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 0 ↔ b5 = true := by
    cases b5 <;> simp [Creates, Undertakes, Intends, w6, N6, okV_ok]
  have hc1 : Creates m (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 1 ↔
      (b4 = true ∧ false ∈ E1 ∧ (m ≠ .ext → b2 = true)) := by
    cases b4 <;> simp [Creates, Undertakes, Intends, w6, N6, okV_ok, Kc_iff]
  show Creates _ _ _ _ _ _ 1 ∨ ((Creates _ _ _ _ _ _ 0 ∨ (False ∧ _)) ∧ _ ∧ _) ↔ _
  rw [hc1, hc0]
  simp only [hext, hl, not_false_eq_true, and_true, false_and, or_false]
  tauto

/-- AB.THM20 (six-way realisation) [model, general over patterns]. For `ext` and `sinc` and any
rule at time 1, every pattern of the six notions occurs that respects (vi) → (v) and
"valid undertaking by a holder (with the intention, outside `ext`) binds". With `E1 = ∅`
the second constraint is vacuous: only (vi) → (v) remains. -/
theorem six_realise (m : Mode) (hm : m ≠ .cont) (E1 : Set Bool) (b1 b2 b3 b4 b5 b6 : Bool)
    (h65 : b6 = true → b5 = true)
    (h45 : b4 = true → false ∈ E1 → (m ≠ .ext → b2 = true) → b5 = true) :
    (WillsOut (w6 b1 b2 b3 b4 b5 b6) false phi 1 ↔ b1 = true) ∧
    (Intends (w6 b1 b2 b3 b4 b5 b6) false phi 1 ↔ b2 = true) ∧
    (Maintains (w6 b1 b2 b3 b4 b5 b6) false phi 1 ↔ b3 = true) ∧
    (Undertakes (w6 b1 b2 b3 b4 b5 b6) false true phi 1 ↔ b4 = true) ∧
    (Bound m (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 2 ↔ b5 = true) ∧
    (Fulfils m (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 2 ↔ b6 = true) := by
  have hB : Bound m (N6 E1) (w6 b1 b2 b3 b4 b5 b6) false true phi 2 ↔ b5 = true := by
    rw [w6_bound2 m hm]
    constructor
    · rintro (h | ⟨h4, hE, hi⟩)
      · exact h
      · exact h45 h4 hE hi
    · exact Or.inl
  refine ⟨by simp [WillsOut, w6, Lc_iff], by simp [Intends, w6, Kc_iff],
    by simp [Maintains, w6, Mc_iff], ?_, hB, ?_⟩
  · cases b4 <;> simp [Undertakes, w6, okV_ok]
  · rw [Fulfils, hB]
    cases b6 <;> cases b5 <;> simp_all [OutIn, w6, phi]

/-- AB.THM20a [model]. With the rule absent at time 1 the only constraint is (vi) → (v). -/
theorem six_free (m : Mode) (hm : m ≠ .cont) (b1 b2 b3 b4 b5 b6 : Bool)
    (h65 : b6 = true → b5 = true) :
    (WillsOut (w6 b1 b2 b3 b4 b5 b6) false phi 1 ↔ b1 = true) ∧
    (Intends (w6 b1 b2 b3 b4 b5 b6) false phi 1 ↔ b2 = true) ∧
    (Maintains (w6 b1 b2 b3 b4 b5 b6) false phi 1 ↔ b3 = true) ∧
    (Undertakes (w6 b1 b2 b3 b4 b5 b6) false true phi 1 ↔ b4 = true) ∧
    (Bound m (N6 ∅) (w6 b1 b2 b3 b4 b5 b6) false true phi 2 ↔ b5 = true) ∧
    (Fulfils m (N6 ∅) (w6 b1 b2 b3 b4 b5 b6) false true phi 2 ↔ b6 = true) :=
  six_realise m hm ∅ b1 b2 b3 b4 b5 b6 h65 (fun _ h => absurd h (Set.notMem_empty _))

/-- AB.CEX1 [model]. The outcome without the obligation, and T_N: a bond with no undertaking. -/
def wNone (o : Option Bool) : World Bool Bool :=
  ⟨fun _ _ => univ, fun _ _ => univ, fun _ _ => univ, fun _ => .noop, fun _ => okV, fun _ => o⟩

theorem outcome_without_obligation (m : Mode) :
    OutIn (wNone (some true)) phi 0 ∧ ¬ Fulfils m (N6 univ) (wNone (some true)) false true phi 0 ∧
    ∀ t, ¬ Bound m (N6 univ) (wNone (some true)) false true phi t := by
  refine ⟨⟨true, rfl, rfl⟩, fun h => h.1, fun t hb => ?_⟩
  obtain ⟨s, -, ⟨hu, -⟩, -⟩ := bound_traces m (N6 univ) _ false true phi (fun h => h) t hb
  simp [wNone] at hu

theorem tn_bound_without_undertaking :
    ∀ t, Bound .ext ⟨fun _ => univ, True, False⟩ (wNone none) false true phi t ∧
      ¬ Undertakes (wNone none) false true phi t
  | 0 => ⟨trivial, by simp [Undertakes, wNone]⟩
  | t + 1 => ⟨Or.inr ⟨(tn_bound_without_undertaking t).1, by simp [Ext, OutIn, wNone],
      by simp [Lapse]⟩, by simp [Undertakes, wNone]⟩


/-! ### 4b. Binding without sincerity: the information structure -/

/-- One promise at time 0, valid, no other act, no outcome. The promiser's second-order will at
time 0 is intending iff `k0`; every other attitude is the same in both worlds. -/
def wP (k0 : Bool) : World Bool Bool where
  L := fun _ _ => univ
  K := fun i n => if i = false ∧ n = 0 then Kc k0 else univ
  M := fun _ _ => univ
  h := fun n => if n = 0 then .promise false true phi else .noop
  vd := fun _ => okV
  out := fun _ => none

def NP : Norm Bool := ⟨fun _ => univ, False, False⟩

theorem wP_noExt (k0 : Bool) (N : Norm Bool) (u : ℕ) : ¬ Ext N (wP k0) false true phi u := by
  simp only [Ext, OutIn, wP]; split_ifs <;> simp

theorem wP_bound (m : Mode) (hm : m ≠ .cont) (k0 : Bool) (hk : m ≠ .ext → k0 = true) (t : ℕ)
    (ht : 1 ≤ t) : Bound m NP (wP k0) false true phi t := by
  have h1 : Bound m NP (wP k0) false true phi 1 := by
    refine Or.inl ⟨⟨by simp [wP], okV_ok⟩, trivial, fun h => ?_⟩
    simpa [Intends, wP, Kc_iff] using hk h
  obtain ⟨k, rfl⟩ : ∃ k, t = 1 + k := ⟨t - 1, by omega⟩
  exact bound_persist m hm NP _ false true phi 1 h1 k (fun u _ _ => wP_noExt k0 NP u)

theorem wP_insincere_unbound (m : Mode) (hm : m ≠ .ext) :
    ∀ t, ¬ Bound m NP (wP false) false true phi t := by
  intro t hb
  obtain ⟨s, -, ⟨hu, -⟩, -, hi⟩ := bound_traces m NP (wP false) false true phi id t hb
  have hs : s = 0 := by
    by_contra hs; simp [wP, hs] at hu
  subst hs
  have := hi hm
  simp [Intends, wP, Kc_iff] at this

/-- AB.CEX2 (Padoa pair for privacy) [model]. Same acts, validity, outcomes, first- and
third-order wills, promisee's attitudes, and promiser's second-order will at every time but the
act time. Under `sinc` the promisee has a claim at every t ≥ 1 in one world and never in the
other; under `ext` the claims agree. The promiser prevents the entitlement by a private
disposition alone, with no act. -/
theorem sinc_private_padoa :
    (wP true).h = (wP false).h ∧ (wP true).vd = (wP false).vd ∧ (wP true).out = (wP false).out ∧
    (wP true).L = (wP false).L ∧ (wP true).M = (wP false).M ∧
    (wP true).K true = (wP false).K true ∧ (∀ n, n ≠ 0 → (wP true).K false n = (wP false).K false n) ∧
    (∀ t, 1 ≤ t → Hohfeld.Claim (frameAt .sinc NP (wP true) t) true false phi) ∧
    (∀ t, ¬ Hohfeld.Claim (frameAt .sinc NP (wP false) t) true false phi) ∧
    (∀ t, (Hohfeld.Claim (frameAt .ext NP (wP true) t) true false phi ↔
      Hohfeld.Claim (frameAt .ext NP (wP false) t) true false phi)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun n hn => by simp [wP, hn], fun t ht => ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [claim_iff_bound]; exact wP_bound .sinc (by decide) true (fun _ => rfl) t ht
  · rw [claim_iff_bound]; exact wP_insincere_unbound .sinc (by decide) t
  · rw [claim_iff_bound, claim_iff_bound]
    exact ext_attitude_invariant NP (wP true) (wP false) false true phi rfl rfl rfl t

/-- AB.THM21 [general over observation maps]. Under `sinc`, no observation that is blind to the
promiser's second-order will (it may see everything else: acts, validity, outcomes, all first-
and third-order wills) determines the promisee's claim. -/
theorem sinc_claim_not_blind {O : Type*} (obs : World Bool Bool → O)
    (hb : ∀ w K', obs { w with K := K' } = obs w) :
    ¬ ∃ F : O → Prop, ∀ w, Hohfeld.Claim (frameAt .sinc NP w 1) true false phi ↔ F (obs w) := by
  rintro ⟨F, hF⟩
  have e : wP false = { wP true with K := (wP false).K } := rfl
  have h1 := (hF (wP true)).1 (sinc_private_padoa.2.2.2.2.2.2.2.1 1 le_rfl)
  have h2 : F (obs (wP false)) := by rw [e, hb]; exact h1
  exact sinc_private_padoa.2.2.2.2.2.2.2.2.1 1 ((hF _).2 h2)

/-- A coerced but sincere promise (the `free` field fails at the act time). -/
def wCo : World Bool Bool := { wP true with vd := fun n => if n = 0 then ⟨true, false, true, true⟩ else okV }

/-- AB.CEX3 [model]. Insincerity is not a validity defect. The insincere world shares the act
and validity record with the sincere one and differs in attitude; the coerced world shares the
attitudes and differs in the validity record. `ext` separates them; `sinc` blocks both. -/
theorem defect_vs_insincerity :
    (wP false).h = (wP true).h ∧ (wP false).vd = (wP true).vd ∧
    wCo.K = (wP true).K ∧ wCo.h = (wP true).h ∧ wCo.vd ≠ (wP true).vd ∧
    Bound .ext NP (wP false) false true phi 1 ∧ ¬ Bound .ext NP wCo false true phi 1 ∧
    ¬ Bound .sinc NP (wP false) false true phi 1 ∧ ¬ Bound .sinc NP wCo false true phi 1 := by
  have hco : ∀ m, ¬ Bound m NP wCo false true phi 1 := by
    intro m h
    rcases h with h | ⟨h, -⟩
    · exact defect_blocks m NP wCo false true phi 0 (by simp [wCo]) h
    · exact h
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_, wP_bound .ext (by decide) false (fun h => absurd rfl h) 1 le_rfl,
    hco .ext, wP_insincere_unbound .sinc (by decide) 1, hco .sinc⟩
  have := congrFun h 0
  simp [wCo, wP, okV] at this

/-- Under `cont`: sincere promise at 0; the intention at time 1 is `k1`, later absent. -/
def wC (k1 : Bool) : World Bool Bool :=
  { wP true with K := fun i n => if i = false then (if n = 0 then within phi else if n = 1 then Kc k1 else univ) else univ }

/-- AB.CEX4 [model]. Under `cont` a private change of disposition (at time 1, no act) extinguishes
the promisee's claim; under `sinc` it does not. -/
theorem cont_private_extinction :
    (wC true).h = (wC false).h ∧ (wC true).vd = (wC false).vd ∧ (wC true).out = (wC false).out ∧
    (∀ n, n ≠ 1 → (wC true).K false n = (wC false).K false n) ∧
    Bound .cont NP (wC true) false true phi 1 ∧ Bound .cont NP (wC false) false true phi 1 ∧
    Bound .cont NP (wC true) false true phi 2 ∧ ¬ Bound .cont NP (wC false) false true phi 2 ∧
    Bound .sinc NP (wC false) false true phi 2 := by
  have c0 : ∀ k m, Creates m NP (wC k) false true phi 0 := fun k m =>
    ⟨⟨by simp [wC, wP], okV_ok⟩, trivial, fun _ => by simp [Intends, wC]⟩
  have nc1 : ∀ k m, ¬ Creates m NP (wC k) false true phi 1 := fun k m h => by
    simp [Creates, Undertakes, wC, wP] at h
  have ne1 : ∀ k, ¬ Ext NP (wC k) false true phi 1 := fun k => by simp [Ext, OutIn, wC, wP]
  refine ⟨rfl, rfl, rfl, fun n hn => by simp [wC, hn], Or.inl (c0 _ _), Or.inl (c0 _ _),
    Or.inr ⟨Or.inl (c0 _ _), ne1 _, ?_⟩, ?_, Or.inr ⟨Or.inl (c0 _ _), ne1 _, fun h => by cases h.1⟩⟩
  · rintro ⟨-, h⟩; exact h (by simp [Intends, wC, Kc_iff])
  · rintro (h | ⟨-, -, h⟩)
    · exact nc1 _ _ h
    · exact h ⟨rfl, by simp [Intends, wC, Kc_iff]⟩

/-! ### 4c. Attitude and bond over time: exact characterisation of joint trajectories -/

/-- The constraint each mode places on (attitude, bond) trajectories from a clean start. -/
def Cm : Mode → (ℕ → Bool) → (ℕ → Bool) → Prop
  | .ext, _, _ => True
  | .sinc, a, b => ∀ t, b t = false → b (t + 1) = true → a t = true
  | .cont, a, b => ∀ t, b (t + 1) = true → a t = true

/-- Witness: the intention follows `a`; promise at each onset of `b`, release by the promisee
at each end of `b`. -/
def wT (a b : ℕ → Bool) : World Bool Bool where
  L := fun _ _ => univ
  K := fun _ n => Kc (a n)
  M := fun _ _ => univ
  h := fun n => if b n = false ∧ b (n + 1) = true then .promise false true phi
    else if b n = true ∧ b (n + 1) = false then .release true false phi else .noop
  vd := fun _ => okV
  out := fun _ => none

theorem wT_bound (m : Mode) (a b : ℕ → Bool) (h0 : b 0 = false) (hc : Cm m a b) :
    ∀ t, Bound m NP (wT a b) false true phi t ↔ b t = true
  | 0 => by simp [Bound, NP, h0]
  | t + 1 => by
    have ih := wT_bound m a b h0 hc t
    simp only [Bound, ih]
    cases m <;> cases hb : b t <;> cases hb' : b (t + 1) <;> cases ha : a t <;>
      simp [Creates, Undertakes, Ext, OutIn, Lapse, Intends, wT, hb, hb', ha, okV_ok, NP,
        Kc_iff] <;> simp only [Cm] at hc
    · have := hc t hb hb'; simp_all
    · have := hc t hb'; simp_all
    · have := hc t hb'; simp_all

/-- Realisability of an (attitude, bond) pair of trajectories from a clean start. -/
def Realisable (m : Mode) (a b : ℕ → Bool) : Prop :=
  ∃ (w : World Bool Bool) (N : Norm Bool), ¬ N.pre ∧
    ∀ t, (Intends w false phi t ↔ a t = true) ∧ (Bound m N w false true phi t ↔ b t = true)

/-- AB.THM22 (trajectory theorem) [general over trajectories]. From a clean start, a pair of
trajectories (intention, bond) is realisable iff the bond starts absent and the mode's
constraint holds: `ext` none; `sinc` intention at each onset; `cont` intention one step before
every bound time. -/
theorem traj_iff (m : Mode) (a b : ℕ → Bool) : Realisable m a b ↔ b 0 = false ∧ Cm m a b := by
  constructor
  · rintro ⟨w, N, hpre, hw⟩
    refine ⟨?_, ?_⟩
    · cases h : b 0
      · rfl
      · exact absurd ((hw 0).2.2 h) hpre
    · cases m
      · trivial
      · intro t h1 h2
        refine (hw t).1.1 (sinc_onset_intent N w false true phi t ?_ ((hw (t + 1)).2.2 h2))
        rw [(hw t).2, h1]; simp
      · intro t h2
        exact (hw t).1.1 (cont_needs_intent N w false true phi t ((hw (t + 1)).2.2 h2))
  · rintro ⟨h0, hc⟩
    exact ⟨wT a b, NP, id, fun t => ⟨by simp [Intends, wT, Kc_iff], wT_bound m a b h0 hc t⟩⟩

/-- AB.THM23 (scenarios) [model, via THM22].
(a) intention before the promise: all modes;
(b) a bond with no intention ever: `ext` only;
(c) intention lost while the bond persists: `ext` and `sinc`, not `cont`;
(d) intention arising after the bond: `ext` only;
(e) bond released by the promisee while the intention remains: all modes. -/
theorem scenarios :
    (∀ m, Realisable m (fun _ => true) (fun t => decide (2 ≤ t))) ∧
    (Realisable .ext (fun _ => false) (fun t => decide (1 ≤ t)) ∧
      ¬ Realisable .sinc (fun _ => false) (fun t => decide (1 ≤ t)) ∧
      ¬ Realisable .cont (fun _ => false) (fun t => decide (1 ≤ t))) ∧
    (Realisable .ext (fun t => decide (t = 0)) (fun t => decide (1 ≤ t)) ∧
      Realisable .sinc (fun t => decide (t = 0)) (fun t => decide (1 ≤ t)) ∧
      ¬ Realisable .cont (fun t => decide (t = 0)) (fun t => decide (1 ≤ t))) ∧
    (Realisable .ext (fun t => decide (2 ≤ t)) (fun t => decide (1 ≤ t)) ∧
      ¬ Realisable .sinc (fun t => decide (2 ≤ t)) (fun t => decide (1 ≤ t))) ∧
    (∀ m, Realisable m (fun _ => true) (fun t => decide (t = 1))) := by
  simp only [traj_iff]
  refine ⟨fun m => ⟨by simp, ?_⟩, ⟨⟨by simp, trivial⟩, ?_, ?_⟩, ⟨⟨by simp, trivial⟩, ⟨by simp, ?_⟩, ?_⟩,
    ⟨⟨by simp, trivial⟩, ?_⟩, fun m => ⟨by simp, ?_⟩⟩
  · cases m <;> simp [Cm]
  · simp only [Cm, not_and]; intro _ h; simpa using h 0
  · simp only [Cm, not_and]; intro _ h; simpa using h 0
  · simp only [Cm]; intro t h1 h2; simp at h1 h2 ⊢; omega
  · simp only [Cm, not_and]; intro _ h; simpa using h 1
  · simp only [Cm, not_and]; intro _ h; simpa using h 0
  · cases m <;> simp [Cm]

/-- Termination by fulfilment or by permitted revocation, intention constant throughout. -/
def wTerm (rev : Bool) : World Bool Bool where
  L := fun _ _ => univ
  K := fun _ _ => within phi
  M := fun _ _ => univ
  h := fun n => if n = 0 then .promise false true phi
    else if n = 1 ∧ rev = true then .revoke false true phi else .noop
  vd := fun _ => okV
  out := fun n => if n = 1 ∧ rev = false then some true else none

/-- AB.CEX5 [model]. (e') The bond ends by fulfilment, or by revocation where permitted, while the
intention remains; where revocation is not permitted the same act leaves the bond. All modes. -/
theorem terminate_with_intent (m : Mode) :
    (∀ t, Intends (wTerm false) false phi t ∧ Intends (wTerm true) false phi t) ∧
    Fulfils m NP (wTerm false) false true phi 1 ∧ ¬ Bound m NP (wTerm false) false true phi 2 ∧
    Bound m ⟨fun _ => univ, False, True⟩ (wTerm true) false true phi 1 ∧
    ¬ Bound m ⟨fun _ => univ, False, True⟩ (wTerm true) false true phi 2 ∧
    Bound m NP (wTerm true) false true phi 2 := by
  have hi : ∀ r t, Intends (wTerm r) false phi t := fun r t => by simp [Intends, wTerm]
  have c0 : ∀ N : Norm Bool, (∀ t, N.E t = univ) → ∀ r,
      Bound m N (wTerm r) false true phi 1 :=
    fun N hN r => Or.inl ⟨⟨by simp [wTerm], okV_ok⟩, by simp [hN], fun _ => hi r 0⟩
  have nc1 : ∀ N r, ¬ Creates m N (wTerm r) false true phi 1 := fun N r h => by
    cases r <;> simp [Creates, Undertakes, wTerm] at h
  refine ⟨fun t => ⟨hi _ t, hi _ t⟩, ⟨c0 NP (fun _ => rfl) false, ⟨true, by simp [wTerm], rfl⟩⟩,
    ext_terminates m NP _ false true phi 1 (Or.inr (Or.inr ⟨true, by simp [wTerm], rfl⟩))
      (nc1 _ _), c0 _ (fun _ => rfl) true,
    ext_terminates m _ _ false true phi 1 (Or.inr (Or.inl ⟨trivial, by simp [wTerm], okV_ok⟩))
      (nc1 _ _), Or.inr ⟨c0 NP (fun _ => rfl) true, ?_, fun h => h.2 (hi _ 1)⟩⟩
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨o, h, -⟩)
  · simp [wTerm] at h
  · exact h
  · simp [wTerm] at h

/-! ### 4d. The composite "sincerely bound" -/

/-- AB.CEX6 [model, via THM22's witness]. Under `sinc`, "sincerely bound" holds at 1 and fails
at 2 while the bond persists: the composite does not abide, though every bond began sincere
(THM17). Under `ext` a bond can hold with the composite never holding. -/
theorem sinBound_not_abides :
    SinBound .sinc NP (wT (fun t => decide (t ≤ 1)) (fun t => decide (1 ≤ t))) false true phi 1 ∧
    ¬ Abides (SinBound .sinc NP (wT (fun t => decide (t ≤ 1)) (fun t => decide (1 ≤ t)))
      false true phi) 1 ∧
    Abides (Bound .sinc NP (wT (fun t => decide (t ≤ 1)) (fun t => decide (1 ≤ t)))
      false true phi) 1 ∧
    (∀ t, ¬ SinBound .ext NP (wT (fun _ => false) (fun t => decide (1 ≤ t))) false true phi t) ∧
    Abides (Bound .ext NP (wT (fun _ => false) (fun t => decide (1 ≤ t))) false true phi) 1 := by
  have hc : Cm .sinc (fun t => decide (t ≤ 1)) (fun t => decide (1 ≤ t)) := by
    intro t h1 h2; simp at h1 h2 ⊢; omega
  have hB := wT_bound .sinc _ _ (by simp) hc
  have hB' := wT_bound .ext (fun _ => false) (fun t => decide (1 ≤ t)) (by simp) trivial
  refine ⟨⟨(hB 1).2 (by simp), by simp [Intends, wT, Kc_iff]⟩, fun h => ?_,
    fun t ht => (hB t).2 (by simpa using ht), fun t h => ?_, fun t ht => (hB' t).2 (by simpa using ht)⟩
  · have := (h 2 (by omega)).2; simp [Intends, wT, Kc_iff] at this
  · have := h.2; simp [Intends, wT, Kc_iff] at this

end Agree.AttitudeBond
