/-
Stage 106. Validity, sincerity and the preferred model of promising.

Built on 101's combined model (`AttitudeBond`). Five questions:
  1. the preferred model (`ext`) is a normative choice: every mode is a consistent model of the
     shared core laws, and the core selects none of them;
  2. understanding, genuineness and sincerity are three independent conditions;
  3. the actual satisfaction of the validity conditions is distinct from any party's knowledge or
     assessment of it; the bond follows the fact, warranted reliance follows knowledge;
  4. in sincerity-requiring variants, sincerity of present intention (second-order will `K`) and of
     the resolve to keep it (third-order will `M`) are independent requirements, with independent
     lapse conditions;
  5. derivation of the four validity fields from existing structure: capacity (power or ability),
     freedom from coercion (34's freedoms, plus an intervention baseline), understanding (27's
     partitions), genuineness (no derivation found).
-/
import Mathlib
import Agree.AttitudeBond
import Agree.Knowledge
import Agree.Freedoms

namespace Agree.ValidityConditions

open Set Classical Agree.WillOrders Agree.AttitudeBond

variable {ι X : Type*}

/-! ## 1. The preferred model is not selected by the core -/

/-- The laws of the shared core, stated for one mode: correlativity of claim and bond;
acquisition needs a valid undertaking by a holder; a validity defect blocks creation; an
extinguishing event without new creation ends the bond; from a clean start every bond traces to
an earlier valid undertaking by a holder. -/
def CoreLaws (ι X : Type*) (m : Mode) : Prop :=
  ∀ (N : AttitudeBond.Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ),
    (Hohfeld.Claim (frameAt m N w t) y x φ ↔ Bound m N w x y φ t) ∧
    (Acquires m N w x y φ t → Undertakes w x y φ t ∧ x ∈ N.E t) ∧
    (¬ (w.vd t).ok → ¬ Creates m N w x y φ t) ∧
    (AttitudeBond.Ext N w x y φ t → ¬ Creates m N w x y φ t → ¬ Bound m N w x y φ (t + 1)) ∧
    (¬ N.pre → Bound m N w x y φ t → ∃ s < t, Undertakes w x y φ s ∧ x ∈ N.E s)

/-- VC.THM1a [general; a repackaging of 101's mode-general results]. The core laws hold in every
mode. -/
theorem coreLaws_hold (m : Mode) : CoreLaws ι X m := by
  unfold CoreLaws
  intro N w x y φ t
  refine ⟨claim_iff_bound m N w x y φ t, fun h => ?_, fun hv hc => hv hc.1.2,
    ext_terminates m N w x y φ t, fun hp hb => ?_⟩
  · obtain ⟨hu, hE, -⟩ := acquires_needs m N w x y φ t h
    exact ⟨hu, hE⟩
  · obtain ⟨s, hs, hu, hE, -⟩ := bound_traces m N w x y φ hp t hb
    exact ⟨s, hs, hu, hE⟩

/-- VC.THM1b [immediate from THM1a]. Whatever follows from the core laws holds of every mode: the
core does not select `ext` (or any mode). -/
theorem core_selects_no_mode (Q : Mode → Prop) (hQ : ∀ m, CoreLaws ι X m → Q m) : ∀ m, Q m :=
  fun m => hQ m (coreLaws_hold m)

/-- Bound at 1 under `NP` is creation at 0 (`NP` has no initial bond). -/
theorem bound_one (m : Mode) (w : World Bool Bool) (ψ : Set Bool) :
    Bound m NP w false true ψ 1 ↔ Creates m NP w false true ψ 0 := by
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact (show False from h).elim
  · exact Or.inl

/-- VC.THM1c [model]. Each mode is a consistent, non-degenerate model: in each, a valid sincere
promise binds, and a history with no act binds no one. -/
theorem modes_realisable (m : Mode) :
    Bound m NP (wP true) false true phi 1 ∧ ∀ t, ¬ Bound m NP (wNone none) false true phi t := by
  refine ⟨Or.inl ⟨⟨by simp [wP], okV_ok⟩, trivial, fun _ => by simp [Intends, wP, Kc_iff]⟩,
    fun t hb => ?_⟩
  obtain ⟨s, -, ⟨hu, -⟩, -⟩ := bound_traces m NP _ false true phi id t hb
  simp [wNone] at hu

/-- VC.THM1d [model, from 101's witnesses]. The three modes are pairwise distinct models: an
insincere valid promise separates `ext` from `sinc` and `cont`; a private lapse of intention
separates `sinc` from `cont`. -/
theorem modes_differ :
    (Bound .ext NP (wP false) false true phi 1 ∧ ¬ Bound .sinc NP (wP false) false true phi 1 ∧
      ¬ Bound .cont NP (wP false) false true phi 1) ∧
    (Bound .sinc NP (wC false) false true phi 2 ∧ ¬ Bound .cont NP (wC false) false true phi 2) := by
  obtain ⟨-, -, -, -, -, -, -, hc, hs⟩ := cont_private_extinction
  exact ⟨⟨wP_bound .ext (by decide) false (fun h => absurd rfl h) 1 le_rfl,
    wP_insincere_unbound .sinc (by decide) 1, wP_insincere_unbound .cont (by decide) 1⟩, hs, hc⟩

/-! ## 2. Understanding, genuineness and sincerity -/

/-- One valid-or-not promise of `phi` at time 0; the validity record at 0 is `v`, the promiser's
second-order will at 0 is intending iff `k0`. Everything else is as in 101's `wP`. -/
def wV (v : Validity) (k0 : Bool) : World Bool Bool :=
  { wP k0 with vd := fun n => if n = 0 then v else okV }

theorem wV_bound (m : Mode) (v : Validity) (k0 : Bool) :
    Bound m NP (wV v k0) false true phi 1 ↔ v.ok ∧ (m ≠ .ext → k0 = true) := by
  rw [bound_one]
  simp [Creates, Undertakes, Intends, wV, wP, NP, Kc_iff]

/-- Capacity and freedom hold; understanding `u`, genuineness `g`. -/
def vUG (u g : Bool) : Validity := ⟨true, true, u, g⟩

/-- VC.THM2a [model; independence by construction, the fields are free data]. All eight
combinations of understanding, genuineness and sincerity occur, with capacity, freedom, the act,
every first- and third-order will and the outcome record fixed. The bond follows `u ∧ g` under
`ext` and `u ∧ g ∧ s` under `sinc` and `cont`. -/
theorem ugs_realise (u g s : Bool) :
    ((wV (vUG u g) s).vd 0).und = u ∧ ((wV (vUG u g) s).vd 0).gen = g ∧
    (Intends (wV (vUG u g) s) false phi 0 ↔ s = true) ∧
    (Bound .ext NP (wV (vUG u g) s) false true phi 1 ↔ u = true ∧ g = true) ∧
    (∀ m, m ≠ .ext →
      (Bound m NP (wV (vUG u g) s) false true phi 1 ↔ u = true ∧ g = true ∧ s = true)) := by
  refine ⟨by simp [wV, vUG], by simp [wV, vUG], by simp [Intends, wV, wP, Kc_iff], ?_,
    fun m hm => ?_⟩
  · rw [wV_bound]; simp [Validity.ok, vUG]
  · rw [wV_bound]; simp [Validity.ok, vUG, hm, and_assoc]

theorem ugs_rest_fixed (u g s u2 g2 s2 : Bool) :
    (wV (vUG u g) s).h = (wV (vUG u2 g2) s2).h ∧ (wV (vUG u g) s).L = (wV (vUG u2 g2) s2).L ∧
    (wV (vUG u g) s).M = (wV (vUG u2 g2) s2).M ∧ (wV (vUG u g) s).out = (wV (vUG u2 g2) s2).out ∧
    ((wV (vUG u g) s).vd 0).cap = ((wV (vUG u2 g2) s2).vd 0).cap ∧
    ((wV (vUG u g) s).vd 0).free = ((wV (vUG u2 g2) s2).vd 0).free := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> simp [wV, vUG]

/-- VC.CEX1 (the lying borrower) [model]. A party genuinely undertakes, understands, and has no
intention of fulfilling. Under `ext` this binds; under `sinc` and `cont` it does not. -/
theorem genuine_understood_insincere :
    ((wV (vUG true true) false).vd 0).und = true ∧ ((wV (vUG true true) false).vd 0).gen = true ∧
    ¬ Intends (wV (vUG true true) false) false phi 0 ∧
    Bound .ext NP (wV (vUG true true) false) false true phi 1 ∧
    ¬ Bound .sinc NP (wV (vUG true true) false) false true phi 1 ∧
    ¬ Bound .cont NP (wV (vUG true true) false) false true phi 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ugs_realise true true false
  exact ⟨h1, h2, fun h => by simpa using h3.1 h, h4.2 ⟨rfl, rfl⟩,
    fun h => by simpa using ((h5 .sinc (by decide)).1 h).2.2,
    fun h => by simpa using ((h5 .cont (by decide)).1 h).2.2⟩

/-! ## 3. Actual validity versus knowledge and assessment of it -/

variable {Ω C : Type*}

/-- The states at which the act at t is actually valid. -/
def ValidSet (W : Ω → World ι X) (t : ℕ) : Set Ω := {ω | ((W ω).vd t).ok}

/-- The states at which x is bound to y to see to φ at t. -/
def BoundSet (m : Mode) (N : AttitudeBond.Norm ι) (W : Ω → World ι X) (x y : ι) (φ : Set X) (t : ℕ) :
    Set Ω := {ω | Bound m N (W ω) x y φ t}

/-- Warranted reliance: the party with information `π` knows (27.DEF1) that the bond holds. -/
def Warranted (π : Ω → C) (m : Mode) (N : AttitudeBond.Norm ι) (W : Ω → World ι X) (x y : ι) (φ : Set X)
    (t : ℕ) (ω : Ω) : Prop :=
  Knows π (BoundSet m N W x y φ t) ω

/-- VC.THM3a [immediate; factivity]. Warranted reliance implies the bond. -/
theorem warranted_bound (π : Ω → C) (m : Mode) (N : AttitudeBond.Norm ι) (W : Ω → World ι X) (x y : ι)
    (φ : Set X) (t : ℕ) (ω : Ω) (h : Warranted π m N W x y φ t ω) : Bound m N (W ω) x y φ t :=
  knows_true h

/-- VC.THM3b [general, small]. An assessment is any verdict that depends only on the assessor's
information. If the assessor cannot tell apart a state in S from one outside S, every assessment
of S is wrong at one of them. -/
theorem assessment_errs (π : Ω → C) (S : Set Ω) (a : C → Prop) {ω₁ ω₂ : Ω}
    (hπ : π ω₁ = π ω₂) (h1 : ω₁ ∈ S) (h2 : ω₂ ∉ S) :
    ¬ ((a (π ω₁) ↔ ω₁ ∈ S) ∧ (a (π ω₂) ↔ ω₂ ∈ S)) := by
  rintro ⟨e1, e2⟩
  rw [hπ] at e1
  exact h2 (e2.1 (e1.2 h1))

/-- Two states of the same act: valid (`true`) or carrying the defect `v0` (`false`). -/
def Wv (v0 : Validity) (ω : Bool) : World Bool Bool := wV (if ω then okV else v0) true

theorem Wv_valid (v0 : Validity) (h0 : ¬ v0.ok) (ω : Bool) :
    ω ∈ ValidSet (Wv v0) 0 ↔ ω = true := by
  cases ω <;> simp [ValidSet, Wv, wV, h0, okV_ok]

theorem Wv_bound (m : Mode) (v0 : Validity) (h0 : ¬ v0.ok) (ω : Bool) :
    Bound m NP (Wv v0 ω) false true phi 1 ↔ ω = true := by
  rw [Wv, wV_bound]
  cases ω <;> simp [h0, okV_ok]

/-- A coerced act (freedom fails). -/
def vCo : Validity := ⟨true, false, true, true⟩

/-- An act by a party without capacity. -/
def vInc : Validity := ⟨false, true, true, true⟩

theorem vCo_not_ok : ¬ vCo.ok := by simp [Validity.ok, vCo]
theorem vInc_not_ok : ¬ vInc.ok := by simp [Validity.ok, vInc]

/-- VC.THM3c (fact versus knowledge and assessment) [model]. Coercion by a third party out of
the promisee's sight. The promise is actually valid at `true` and the promiser is bound; yet
the promisee (no information) neither knows the act valid nor has warranted reliance, and every
assessment it can make is wrong somewhere: the credulous one at `false` (assessed valid, not
valid, no bond), the sceptical one at `true`. The promiser (full information) knows. -/
theorem fact_vs_knowledge (m : Mode) :
    true ∈ ValidSet (Wv vCo) 0 ∧ Bound m NP (Wv vCo true) false true phi 1 ∧
    ¬ Knows (fun _ : Bool => ()) (ValidSet (Wv vCo) 0) true ∧
    ¬ Warranted (fun _ : Bool => ()) m NP (Wv vCo) false true phi 1 true ∧
    Knows (id : Bool → Bool) (ValidSet (Wv vCo) 0) true ∧
    Warranted (id : Bool → Bool) m NP (Wv vCo) false true phi 1 true ∧
    (∀ a : Unit → Prop, ¬ ((a () ↔ true ∈ ValidSet (Wv vCo) 0) ∧
      (a () ↔ false ∈ ValidSet (Wv vCo) 0))) ∧
    (false ∉ ValidSet (Wv vCo) 0 ∧ ¬ Bound m NP (Wv vCo false) false true phi 1) := by
  have hv := Wv_valid vCo vCo_not_ok
  have hb := Wv_bound m vCo vCo_not_ok
  refine ⟨(hv true).2 rfl, (hb true).2 rfl, fun hk => ?_, fun hk => ?_, fun ω h => ?_,
    fun ω h => ?_, fun a => assessment_errs (fun _ : Bool => ()) _ a rfl ((hv true).2 rfl)
      (fun h => by simpa using (hv false).1 h), fun h => by simpa using (hv false).1 h,
      fun h => by simpa using (hb false).1 h⟩
  · simpa using (hv false).1 (hk false rfl)
  · simpa using (hb false).1 (hk false rfl)
  · simp only [id] at h; subst h; exact (hv true).2 rfl
  · simp only [id] at h; subst h; exact (hb true).2 rfl

/-- VC.THM3d (validity need not be observable by anyone) [general over partitions]. A capacity
defect that no party can observe (say, a director's authority withdrawn at a meeting none of
them knows of): for any family of partitions that does not separate the two states, the validity
predicate is measurable for no party, no party knows it or its negation, and the bond is still
fixed state by state. -/
theorem validity_unobservable {ι' : Type*} (m : Mode) (π : ι' → Bool → C)
    (hπ : ∀ i, π i true = π i false) :
    (∀ i, ¬ ∃ f : C → Prop, ∀ ω, (ω ∈ ValidSet (Wv vInc) 0 ↔ f (π i ω))) ∧
    (∀ i ω, ¬ Knows (π i) (ValidSet (Wv vInc) 0) ω ∧ ¬ Knows (π i) (ValidSet (Wv vInc) 0)ᶜ ω) ∧
    (∀ ω, Bound m NP (Wv vInc ω) false true phi 1 ↔ ω ∈ ValidSet (Wv vInc) 0) := by
  have hv := Wv_valid vInc vInc_not_ok
  have hc : ∀ i ω ω', π i ω' = π i ω := by
    intro i ω ω'; cases ω <;> cases ω' <;> simp [hπ i]
  refine ⟨fun i ⟨f, hf⟩ => ?_, fun i ω => ⟨fun hk => ?_, fun hk => ?_⟩, fun ω => ?_⟩
  · have h1 := (hf true).1 ((hv true).2 rfl)
    rw [hπ i] at h1
    simpa using (hv false).1 ((hf false).2 h1)
  · simpa using (hv false).1 (hk false (hc i ω false))
  · exact hk true (hc i ω true) ((hv true).2 rfl)
  · rw [Wv_bound m vInc vInc_not_ok, hv]

/-- Replace the validity record. -/
def withVd (w : World ι X) (v : ℕ → Validity) : World ι X := { w with vd := v }

/-- Named variant, not adopted: the bond computed from the promisee's assessment `A` of the
validity record (a function of the promisee's information) instead of the actual record. -/
def BoundAssess (m : Mode) (N : AttitudeBond.Norm ι) (W : Ω → World ι X) (π : Ω → C) (A : C → ℕ → Validity)
    (x y : ι) (φ : Set X) (t : ℕ) (ω : Ω) : Prop :=
  Bound m N (withVd (W ω) (A (π ω))) x y φ t

/-- VC.THM3e [general]. Under the assessment variant (with `ext`), the bond is constant on each
cell of the promisee's information wherever the act and outcome records are: the variant makes
the bond depend on the promisee's view, not on the fact. -/
theorem assess_variant_cellwise (N : AttitudeBond.Norm ι) (W : Ω → World ι X) (π : Ω → C)
    (A : C → ℕ → Validity) (x y : ι) (φ : Set X) (t : ℕ) {ω ω' : Ω} (hπ : π ω = π ω')
    (hh : (W ω).h = (W ω').h) (ho : (W ω).out = (W ω').out) :
    BoundAssess .ext N W π A x y φ t ω ↔ BoundAssess .ext N W π A x y φ t ω' :=
  ext_attitude_invariant N (withVd (W ω) (A (π ω))) (withVd (W ω') (A (π ω'))) x y φ hh
    (show A (π ω) = A (π ω') by rw [hπ]) ho t

/-- VC.CEX2 [model]. The assessment variant and the actual-validity bond come apart: with a
credulous assessment, the coerced act binds under the variant and not in fact. -/
theorem assess_variant_diverges :
    BoundAssess .ext NP (Wv vCo) (fun _ : Bool => ()) (fun _ _ => okV) false true phi 1 false ∧
    ¬ Bound .ext NP (Wv vCo false) false true phi 1 := by
  refine ⟨?_, fun h => by simpa using (Wv_bound .ext vCo vCo_not_ok false).1 h⟩
  rw [BoundAssess, bound_one]
  exact ⟨⟨by simp [withVd, Wv, wV, wP], okV_ok⟩, trivial, fun h => absurd rfl h⟩

/-! ## 4. Sincerity of intention versus sincerity of resolve -/

/-- A sincerity variant: which attitudes the act must carry (`reqI`: the present intention,
second-order; `reqM`: the resolve to keep it, third-order), and on the lapse of which the bond
lapses. -/
structure SVar where
  reqI : Bool
  reqM : Bool
  lapI : Bool
  lapM : Bool

def CreatesV (v : SVar) (N : AttitudeBond.Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  Undertakes w x y φ t ∧ x ∈ N.E t ∧ (v.reqI = true → Intends w x φ t) ∧
    (v.reqM = true → Maintains w x φ t)

def LapseV (v : SVar) (w : World ι X) (x : ι) (φ : Set X) (t : ℕ) : Prop :=
  (v.lapI = true ∧ ¬ Intends w x φ t) ∨ (v.lapM = true ∧ ¬ Maintains w x φ t)

def BoundV (v : SVar) (N : AttitudeBond.Norm ι) (w : World ι X) (x y : ι) (φ : Set X) : ℕ → Prop
  | 0 => N.pre
  | t + 1 => CreatesV v N w x y φ t ∨
      (BoundV v N w x y φ t ∧ ¬ AttitudeBond.Ext N w x y φ t ∧ ¬ LapseV v w x φ t)

/-- 101's modes as variants. -/
def ofMode : Mode → SVar
  | .ext => ⟨false, false, false, false⟩
  | .sinc => ⟨true, false, false, false⟩
  | .cont => ⟨true, false, true, false⟩

/-- Present-intention sincerity (= `sinc`) and resolve sincerity, with their lapse forms. -/
def vIntent : SVar := ofMode .sinc
def vResolve : SVar := ⟨false, true, false, false⟩
def vIntentCont : SVar := ofMode .cont
def vResolveCont : SVar := ⟨false, true, false, true⟩

/-- VC.THM4a [general]. The variants extend 101's modes conservatively. -/
theorem boundV_ofMode (m : Mode) (N : AttitudeBond.Norm ι) (w : World ι X) (x y : ι) (φ : Set X) :
    ∀ t, BoundV (ofMode m) N w x y φ t ↔ Bound m N w x y φ t
  | 0 => Iff.rfl
  | t + 1 => by
    have ih := boundV_ofMode m N w x y φ t
    cases m <;> simp only [ofMode] at ih ⊢ <;>
      simp [BoundV, Bound, CreatesV, Creates, LapseV, Lapse, ih]

/-- VC.THM4b [immediate]. A resolve one is faithful to (the actual second-order will lies in the
third-order will) yields the present intention. So resolve without intention needs a conflict
between the second and third levels. -/
theorem maintains_faithful_intends (w : World ι X) (x : ι) (φ : Set X) (t : ℕ)
    (hm : Maintains w x φ t) (hf : w.K x t ∈ w.M x t) : Intends w x φ t :=
  hm hf

/-- Promise of `phi` at 0; the promiser's intention at 0 and 1 is `i0`, `i1`, its resolve `r0`,
`r1`; later both absent. -/
def wIM (i0 r0 i1 r1 : Bool) : World Bool Bool where
  L := fun _ _ => univ
  K := fun i n => if i = false then (if n = 0 then Kc i0 else if n = 1 then Kc i1 else univ)
    else univ
  M := fun i n => if i = false then (if n = 0 then Mc r0 else if n = 1 then Mc r1 else univ)
    else univ
  h := fun n => if n = 0 then .promise false true phi else .noop
  vd := fun _ => okV
  out := fun _ => none

/-- VC.THM4c [model, general over variants]. On this family the bond at 1 and 2 is exactly: each
required attitude present at the act, and each lapse-relevant attitude present at time 1. -/
theorem wIM_boundV (v : SVar) (i0 r0 i1 r1 : Bool) :
    (BoundV v NP (wIM i0 r0 i1 r1) false true phi 1 ↔
      (v.reqI = true → i0 = true) ∧ (v.reqM = true → r0 = true)) ∧
    (BoundV v NP (wIM i0 r0 i1 r1) false true phi 2 ↔
      (v.reqI = true → i0 = true) ∧ (v.reqM = true → r0 = true) ∧
      (v.lapI = true → i1 = true) ∧ (v.lapM = true → r1 = true)) := by
  have hI0 : Intends (wIM i0 r0 i1 r1) false phi 0 ↔ i0 = true := by simp [Intends, wIM, Kc_iff]
  have hM0 : Maintains (wIM i0 r0 i1 r1) false phi 0 ↔ r0 = true := by
    simp [Maintains, wIM, Mc_iff]
  have hI1 : Intends (wIM i0 r0 i1 r1) false phi 1 ↔ i1 = true := by simp [Intends, wIM, Kc_iff]
  have hM1 : Maintains (wIM i0 r0 i1 r1) false phi 1 ↔ r1 = true := by
    simp [Maintains, wIM, Mc_iff]
  have c0 : CreatesV v NP (wIM i0 r0 i1 r1) false true phi 0 ↔
      (v.reqI = true → i0 = true) ∧ (v.reqM = true → r0 = true) := by
    unfold CreatesV; rw [hI0, hM0]; simp [Undertakes, wIM, okV_ok, NP]
  have hb1 : BoundV v NP (wIM i0 r0 i1 r1) false true phi 1 ↔
      CreatesV v NP (wIM i0 r0 i1 r1) false true phi 0 := by
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact (show False from h).elim
    · exact Or.inl
  have c1 : ¬ CreatesV v NP (wIM i0 r0 i1 r1) false true phi 1 := by
    rintro ⟨⟨h, -⟩, -⟩; simp [wIM] at h
  have e1 : ¬ AttitudeBond.Ext NP (wIM i0 r0 i1 r1) false true phi 1 := by
    simp [AttitudeBond.Ext, OutIn, wIM]
  have l1 : LapseV v (wIM i0 r0 i1 r1) false phi 1 ↔
      (v.lapI = true ∧ ¬ i1 = true) ∨ (v.lapM = true ∧ ¬ r1 = true) := by
    unfold LapseV; rw [hI1, hM1]
  have h2 : BoundV v NP (wIM i0 r0 i1 r1) false true phi 2 ↔
      CreatesV v NP (wIM i0 r0 i1 r1) false true phi 1 ∨
        (BoundV v NP (wIM i0 r0 i1 r1) false true phi 1 ∧
          ¬ AttitudeBond.Ext NP (wIM i0 r0 i1 r1) false true phi 1 ∧
          ¬ LapseV v (wIM i0 r0 i1 r1) false phi 1) := Iff.rfl
  refine ⟨hb1.trans c0, ?_⟩
  rw [h2, hb1, c0, l1]
  constructor
  · rintro (h | ⟨⟨ha, hb⟩, -, hl⟩)
    · exact absurd h c1
    · refine ⟨ha, hb, fun hc => ?_, fun hd => ?_⟩
      · by_contra hn; exact hl (Or.inl ⟨hc, hn⟩)
      · by_contra hn; exact hl (Or.inr ⟨hd, hn⟩)
  · rintro ⟨ha, hb, hc, hd⟩
    refine Or.inr ⟨⟨ha, hb⟩, e1, ?_⟩
    rintro (⟨h, hn⟩ | ⟨h, hn⟩)
    · exact hn (hc h)
    · exact hn (hd h)

/-- VC.CEX3 (intention without resolve) [model]. -/
theorem intent_without_resolve :
    Intends (wIM true false true true) false phi 0 ∧
    ¬ Maintains (wIM true false true true) false phi 0 ∧
    BoundV vIntent NP (wIM true false true true) false true phi 1 ∧
    ¬ BoundV vResolve NP (wIM true false true true) false true phi 1 := by
  refine ⟨by simp [Intends, wIM, Kc_iff], by simp [Maintains, wIM, Mc_iff],
    (wIM_boundV _ _ _ _ _).1.2 ?_, fun h => ?_⟩
  · simp [vIntent, ofMode]
  · have := ((wIM_boundV vResolve _ _ _ _).1.1 h).2; simp [vResolve] at this

/-- VC.CEX4 (resolve without intention) [model]. Coherent, but only with a conflict between the
second- and third-order wills (THM4b): the actual second-order will is not one the resolve
allows. Under the present-intention variant no bond; under the resolve variant a bond. The two
worlds `wIM true true` and `wIM true false` share every second-order will and differ in bond under
the resolve variant: resolve sincerity is a further private fact. -/
theorem resolve_without_intent :
    ¬ Intends (wIM false true true true) false phi 0 ∧
    Maintains (wIM false true true true) false phi 0 ∧
    (wIM false true true true).K false 0 ∉ (wIM false true true true).M false 0 ∧
    ¬ BoundV vIntent NP (wIM false true true true) false true phi 1 ∧
    BoundV vResolve NP (wIM false true true true) false true phi 1 ∧
    (wIM true true true true).K = (wIM true false true true).K ∧
    BoundV vResolve NP (wIM true true true true) false true phi 1 ∧
    ¬ BoundV vResolve NP (wIM true false true true) false true phi 1 := by
  refine ⟨by simp [Intends, wIM, Kc_iff], by simp [Maintains, wIM, Mc_iff], ?_, fun h => ?_,
    (wIM_boundV _ _ _ _ _).1.2 (by simp [vResolve]), rfl,
    (wIM_boundV _ _ _ _ _).1.2 (by simp [vResolve]), intent_without_resolve.2.2.2⟩
  · intro h
    have := maintains_faithful_intends _ false phi 0 (by simp [Maintains, wIM, Mc_iff]) h
    simp [Intends, wIM, Kc_iff] at this
  · have := ((wIM_boundV vIntent _ _ _ _).1.1 h).1; simp [vIntent, ofMode] at this

/-- VC.CEX5 (lapse) [model]. With intention and resolve both present at the act: if the
intention lapses while the resolve stays (with level conflict), the bond lapses under the
intention-lapse variant (`cont`) and persists under the resolve-lapse variant; if the resolve
lapses while the intention stays, the reverse. -/
theorem lapse_intent_vs_resolve :
    ¬ BoundV vIntentCont NP (wIM true true false true) false true phi 2 ∧
    BoundV vResolveCont NP (wIM true true false true) false true phi 2 ∧
    BoundV vIntentCont NP (wIM true true true false) false true phi 2 ∧
    ¬ BoundV vResolveCont NP (wIM true true true false) false true phi 2 := by
  refine ⟨fun h => ?_, (wIM_boundV _ _ _ _ _).2.2 (by simp [vResolveCont]),
    (wIM_boundV _ _ _ _ _).2.2 (by simp [vIntentCont, ofMode]), fun h => ?_⟩
  · have := ((wIM_boundV vIntentCont _ _ _ _).2.1 h).2.2.1; simp [vIntentCont, ofMode] at this
  · have := ((wIM_boundV vResolveCont _ _ _ _).2.1 h).2.2.2; simp [vResolveCont] at this

/-! ## 5. Deriving the validity conditions -/

/-- Overwrite the validity record at t. -/
def setVd (w : World ι X) (t : ℕ) (f : Validity → Validity) : World ι X :=
  { w with vd := fun n => if n = t then f (w.vd n) else w.vd n }

/-! ### 5a. Capacity -/

/-- VC.THM5a (capacity as power is idle) [general; immediate]. Reading capacity at a promise as
the promiser's holding of the self-binding power (`x ∈ E t`) changes no creation: the same acts
create bonds as with capacity set to true. Capacity so read duplicates E exactly. Immediate:
`Creates` already requires `x ∈ N.E t`, so the proof is case analysis and `simp`. -/
theorem cap_power_idle (m : Mode) (N : AttitudeBond.Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) :
    Creates m N (setVd w t fun v => { v with cap := decide (x ∈ N.E t) }) x y φ t ↔
      Creates m N (setVd w t fun v => { v with cap := true }) x y φ t := by
  by_cases hx : x ∈ N.E t <;> simp [Creates, Undertakes, setVd, Validity.ok, Intends, hx]

/-- What the promiser can bring about at the time of the act: available options, each with the
outcomes it leaves open. Stage 109 (`Agree.ValidityAgency`) shows this is B's choice structure
in another form: `canSee_abilityOf` builds it from a choice partition, and
`ability_representable_iff` represents every `Ability` whose options all have some result. -/
structure Ability (A X : Type*) where
  opts : Set A
  res : A → Set X

/-- The promiser can see to φ: some available option guarantees φ. -/
def CanSee {A : Type*} (ab : Ability A X) (φ : Set X) : Prop := ∃ a ∈ ab.opts, ab.res a ⊆ φ

/-- Able to settle the outcome either way. -/
def abYes : Ability Bool Bool := ⟨univ, fun b => {b}⟩
/-- Unable to settle the outcome. -/
def abNo : Ability Bool Bool := ⟨univ, fun _ => univ⟩

theorem canSee_yes : CanSee abYes phi := ⟨true, trivial, by simp [abYes, phi]⟩
theorem canSee_no : ¬ CanSee abNo phi := by
  rintro ⟨a, -, h⟩; exact univ_not_within h

/-- Capacity read as ability. -/
noncomputable def vAb {A : Type*} (ab : Ability A Bool) : Validity := ⟨decide (CanSee ab phi), true, true, true⟩

/-- VC.THM5b (capacity as ability) [model; matching by construction]. With capacity read as
ability, the bond follows ability exactly (so "bound implies able at the act"). The
non-triviality of the reading and its difference from the power reading are in
`cap_ability_reading` and `cap_power_vs_ability`. -/
theorem cap_ability_bound {A : Type*} (m : Mode) (ab : Ability A Bool) :
    Bound m NP (wV (vAb ab) true) false true phi 1 ↔ CanSee ab phi := by
  rw [wV_bound]; simp [Validity.ok, vAb]

/-- VC.THM5b, second part [model]. The ability reading is non-trivial (an able promiser is
bound, an unable one is not), and a promiser holding the power is bound on the power reading.
The third conjunct mentions no `Ability`: it shows only the power reading's verdict. The claimed
difference between the two readings (one unable holder, bound on one reading and not on the
other) is stated in full in `cap_power_vs_ability`. -/
theorem cap_ability_reading (m : Mode) :
    Bound m NP (wV (vAb abYes) true) false true phi 1 ∧
    ¬ Bound m NP (wV (vAb abNo) true) false true phi 1 ∧
    Bound m NP (wV ⟨decide (false ∈ NP.E 0), true, true, true⟩ true) false true phi 1 := by
  refine ⟨(cap_ability_bound m abYes).2 canSee_yes,
    fun h => canSee_no ((cap_ability_bound m abNo).1 h), ?_⟩
  rw [wV_bound]; simp [Validity.ok, NP]

/-- VC.THM5b, the distinction [model]. One promiser, a holder of the self-binding power and
unable to see to the content (`abNo`): bound when capacity is read as power, not bound when
capacity is read as ability. -/
theorem cap_power_vs_ability (m : Mode) :
    false ∈ NP.E 0 ∧ ¬ CanSee abNo phi ∧
    Bound m NP (wV ⟨decide (false ∈ NP.E 0), true, true, true⟩ true) false true phi 1 ∧
    ¬ Bound m NP (wV (vAb abNo) true) false true phi 1 :=
  ⟨by simp [NP], canSee_no, (cap_ability_reading m).2.2, (cap_ability_reading m).2.1⟩

/-! ### 5b. Freedom from coercion -/

/-- Grounds for a coercion verdict: 34's five-freedom data at the act, and an intervention datum:
whether refusing was acceptable without another's intervention (`refuseOk0`), whether it is
acceptable as things are (`refuseOk1`), and whether the change is due to another (`byOther`). -/
structure CoGround where
  M : Freedoms.OneStep
  refuseOk0 : Bool
  refuseOk1 : Bool
  byOther : Bool

/-- Coerced: another made refusing unacceptable when it would otherwise have been acceptable. -/
def Coerced (g : CoGround) : Prop :=
  g.byOther = true ∧ g.refuseOk0 = true ∧ g.refuseOk1 = false

noncomputable def vFree (g : CoGround) : Validity := ⟨true, !decide (Coerced g), true, true⟩

/-- The gunman, the needy borrower, a flood, an idle threat. -/
def gunman (M : Freedoms.OneStep) : CoGround := ⟨M, true, false, true⟩
def needLoan (M : Freedoms.OneStep) : CoGround := ⟨M, false, false, false⟩
def hardship (M : Freedoms.OneStep) : CoGround := ⟨M, true, false, false⟩
def idleThreat (M : Freedoms.OneStep) : CoGround := ⟨M, true, true, true⟩

theorem free_reading (m : Mode) (g : CoGround) :
    Bound m NP (wV (vFree g) true) false true phi 1 ↔ ¬ Coerced g := by
  rw [wV_bound]; simp [Validity.ok, vFree]

/-- VC.THM5c (coercion is not fixed by the freedoms) [model, for every one-step freedom model; by
construction]. With 34's freedom data fixed, coercion varies, and so does the bond. This holds
because `Coerced` never reads the freedom field `M`: relative to 34's data, coercion is a free
field, so the non-derivability is definitional, not a separation result; that the gunman's
victim really has every freedom is argued, not proved. `CoGround` adds three data (`refuseOk0`,
`refuseOk1`, `byOther`). No single one of them fixes coercion (trivial for a conjunction of three
Booleans): refusing being unacceptable (borrower, flood), another's intervention (idle threat),
or the baseline (flood) alone do not decide. The needy borrower fails two conjuncts (`byOther`
and `refuseOk0`). Stage 109 (`Agree.ValidityAgency`) derives `refuseOk1`, `refuseOk0` and
`byOther` from B's choice partitions, an outcome map and the promiser's acceptable outcomes,
given a designated baseline cell of the other agent. -/
theorem coercion_not_from_freedoms (m : Mode) (M : Freedoms.OneStep) :
    Coerced (gunman M) ∧ ¬ Coerced (needLoan M) ∧ ¬ Coerced (hardship M) ∧
    ¬ Coerced (idleThreat M) ∧
    (gunman M).M = (needLoan M).M ∧
    (gunman M).refuseOk1 = (needLoan M).refuseOk1 ∧
    (gunman M).refuseOk1 = (hardship M).refuseOk1 ∧
    (gunman M).refuseOk0 = (hardship M).refuseOk0 ∧
    (gunman M).byOther = (idleThreat M).byOther ∧
    ¬ Bound m NP (wV (vFree (gunman M)) true) false true phi 1 ∧
    Bound m NP (wV (vFree (needLoan M)) true) false true phi 1 := by
  have hg : Coerced (gunman M) := ⟨rfl, rfl, rfl⟩
  have hn : ¬ Coerced (needLoan M) := by simp [Coerced, needLoan]
  refine ⟨hg, hn, by simp [Coerced, hardship], by simp [Coerced, idleThreat], rfl, rfl, rfl,
    rfl, rfl, fun h => (free_reading m _).1 h hg, (free_reading m _).2 hn⟩

/-- VC.CEX6 [model; by construction]. A coerced promise with all five freedoms of 34 present (the
gunman's victim could refuse). By construction: `Coerced` does not read the freedom data, and
`Freedoms.model true true true true true` is an arbitrary all-true model, not a model of the
gunman case; the claim that the victim has every freedom is argued. -/
theorem coerced_with_all_freedoms :
    Freedoms.FAct (Freedoms.model true true true true true) ∧
    Freedoms.FPref (Freedoms.model true true true true true) ∧
    Freedoms.FWillAlone (Freedoms.model true true true true true) ∧
    Freedoms.FWillJoint (Freedoms.model true true true true true) ∧
    Freedoms.FOpen (Freedoms.model true true true true true) ∧
    Coerced (gunman (Freedoms.model true true true true true)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Freedoms.all_combinations true true true true true (fun _ => rfl)
  exact ⟨h1.2 rfl, h2.2 rfl, h3.2 rfl, h4.2 rfl, h5.2 rfl, rfl, rfl, rfl⟩

/-! ### 5c. Understanding from knowledge -/

/-- Understanding as knowledge of content: the promiser, with information `π`, knows which
content the act commits it to (27.DEF1). -/
def UndK (π : Ω → C) (c : Ω → Set X) (ω : Ω) : Prop := Knows π {ω' | c ω' = c ω} ω

theorem undK_cell_imp (π : Ω → C) (c : Ω → Set X) {ω ω' : Ω} (h : π ω = π ω')
    (hk : UndK π c ω) : UndK π c ω' := by
  intro ω'' h''
  have e1 : c ω' = c ω := hk ω' h.symm
  have e2 : c ω'' = c ω := hk ω'' (h''.trans h.symm)
  show c ω'' = c ω'
  rw [e1, e2]

/-- VC.THM5d (self-transparency) [general]. Understanding so derived is constant on the
promiser's cells: the promiser always knows whether it understands. An artefact of the
partition (S5) model. -/
theorem undK_cell (π : Ω → C) (c : Ω → Set X) {ω ω' : Ω} (h : π ω = π ω') :
    UndK π c ω ↔ UndK π c ω' :=
  ⟨undK_cell_imp π c h, undK_cell_imp π c h.symm⟩

theorem undK_introspect (π : Ω → C) (c : Ω → Set X) (ω : Ω) :
    (UndK π c ω → Knows π {ω' | UndK π c ω'} ω) ∧
    (¬ UndK π c ω → Knows π {ω' | ¬ UndK π c ω'} ω) :=
  ⟨fun h _ h' => (undK_cell π c h').2 h, fun h _ h' hk => h ((undK_cell π c h').1 hk)⟩

/-- A sincere promise of content ψ at 0 with validity record v. -/
def wG (v : Validity) (ψ : Set Bool) : World Bool Bool where
  L := fun _ _ => univ
  K := fun _ _ => within ψ
  M := fun _ _ => univ
  h := fun n => if n = 0 then .promise false true ψ else .noop
  vd := fun n => if n = 0 then v else okV
  out := fun _ => none

theorem wG_bound (m : Mode) (v : Validity) (ψ : Set Bool) :
    Bound m NP (wG v ψ) false true ψ 1 ↔ v.ok := by
  rw [bound_one]; simp [Creates, Undertakes, Intends, wG, NP]

/-- The loan's currency is `ω.1`; the promiser read the document iff `ω.2`; the promisee (who
drafted it) sees the currency only. -/
def cur (ω : Bool × Bool) : Set Bool := {ω.1}
def readX (ω : Bool × Bool) : Option Bool := if ω.2 then some ω.1 else none
def seeY (ω : Bool × Bool) : Bool := ω.1

/-- The embedding: the `und` field is the derived understanding. -/
noncomputable def Wund (ω : Bool × Bool) : World Bool Bool :=
  wG ⟨true, true, decide (UndK readX cur ω), true⟩ (cur ω)

theorem undK_read (b r : Bool) : UndK readX cur (b, r) ↔ r = true := by
  cases r
  · simp only [Bool.false_eq_true, iff_false]
    intro hk
    have := hk (!b, false) (by simp [readX])
    cases b <;> simp [cur] at this
  · simp only [iff_true]
    rintro ⟨b', r'⟩ h
    cases r' <;> simp [readX] at h
    subst h; rfl

/-- VC.THM5e (understanding read as knowledge) [model; by construction]. `Wund` sets the `und`
field to `decide (UndK readX cur ω)`, and this theorem reads it back: the reading is definable,
non-trivial, and the bond follows it in every mode. It does not show that understanding must be
knowledge of content; adopting this (subjective) reading is an unresolved choice (106.OPEN1). -/
theorem und_derived (m : Mode) (b r : Bool) :
    (((Wund (b, r)).vd 0).und = true ↔ r = true) ∧
    (Bound m NP (Wund (b, r)) false true (cur (b, r)) 1 ↔ r = true) := by
  have hb : Bound m NP (Wund (b, r)) false true (cur (b, r)) 1 ↔ r = true := by
    rw [Wund, wG_bound]; simp [Validity.ok, undK_read]
  exact ⟨by simp [Wund, wG, undK_read], hb⟩

/-- VC.THM5f (understanding read as knowledge is private to the promiser) [model]. Two states the promisee
cannot tell apart, with the same act, the same intention (indeed every attitude) and the same
outcomes, differ in bond under `ext`: the promisee has no warranted reliance even when bound,
while the promiser knows whether it understood. If understanding is read as knowledge, `ext`
inherits a privacy like `sinc`'s, about the promiser's information instead of its intention. -/
theorem und_private (m : Mode) (b : Bool) :
    seeY (b, true) = seeY (b, false) ∧
    (Wund (b, true)).h = (Wund (b, false)).h ∧ (Wund (b, true)).K = (Wund (b, false)).K ∧
    (Wund (b, true)).L = (Wund (b, false)).L ∧ (Wund (b, true)).M = (Wund (b, false)).M ∧
    (Wund (b, true)).out = (Wund (b, false)).out ∧
    Bound m NP (Wund (b, true)) false true {b} 1 ∧ ¬ Bound m NP (Wund (b, false)) false true {b} 1 ∧
    ¬ Warranted seeY m NP Wund false true {b} 1 (b, true) ∧
    Knows readX {ω | UndK readX cur ω} (b, true) ∧ Knows readX {ω | ¬ UndK readX cur ω} (b, false) := by
  have hb : ∀ r, Bound m NP (Wund (b, r)) false true {b} 1 ↔ r = true := fun r => by
    rw [show ({b} : Set Bool) = cur (b, r) from rfl, Wund, wG_bound]
    simp [Validity.ok, undK_read]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, (hb true).2 rfl, fun h => by simpa using (hb false).1 h,
    fun hk => by simpa using (hb false).1 (hk (b, false) rfl),
    (undK_introspect readX cur _).1 ((undK_read b true).2 rfl),
    (undK_introspect readX cur _).2 (fun h => by simpa using (undK_read b false).1 h)⟩

/-! ### 5d. Genuineness -/

/-- Mark the act at t as not genuine. -/
def ungen (w : World ι X) (t : ℕ) : World ι X := setVd w t fun v => { v with gen := false }

/-- VC.THM5g (genuineness is free of every attitude in the model) [general; by construction].
Flipping `gen` at t leaves every first-, second- and third-order will of every agent at every
time, the act, the outcomes and the other three validity fields unchanged, and blocks creation in
every mode. So wherever a valid undertaking by a holder creates a bond, a Padoa pair separates
genuineness from all the model's attitudes. -/
theorem gen_free (m : Mode) (N : AttitudeBond.Norm ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) :
    (ungen w t).L = w.L ∧ (ungen w t).K = w.K ∧ (ungen w t).M = w.M ∧ (ungen w t).h = w.h ∧
    (ungen w t).out = w.out ∧ ((ungen w t).vd t).cap = (w.vd t).cap ∧
    ((ungen w t).vd t).free = (w.vd t).free ∧ ((ungen w t).vd t).und = (w.vd t).und ∧
    ¬ Creates m N (ungen w t) x y φ t := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [ungen, setVd], by simp [ungen, setVd],
    by simp [ungen, setVd], ?_⟩
  rintro ⟨⟨-, -, -, -, h⟩, -⟩
  simp [ungen, setVd] at h

/-- Candidate ground for genuineness: the promiser's will about its own act at t allows only the
act actually performed (intent to undertake: a will about the act, not the outcome). -/
def WillsAct (aw : Set (PAct ι X)) (w : World ι X) (t : ℕ) : Prop := aw ⊆ {w.h t}

/-- VC.THM5h [model; independence by construction]. Even if genuineness were intent to
undertake, it would be independent of sincerity: all four combinations of act-will and
intention occur at one act. -/
theorem actWill_vs_sincerity (a s : Bool) :
    (WillsAct (if a then {PAct.promise false true phi} else univ) (wV okV s) 0 ↔ a = true) ∧
    (Intends (wV okV s) false phi 0 ↔ s = true) := by
  refine ⟨?_, by simp [Intends, wV, wP, Kc_iff]⟩
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, WillsAct]
    intro h
    have := h (mem_univ PAct.noop)
    simp [wV, wP] at this
  · simp [WillsAct, wV, wP]

end Agree.ValidityConditions
