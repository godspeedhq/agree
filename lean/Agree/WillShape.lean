/-
Stage 82: 20.OPEN1 (is a will a set?) and 25.OPEN2 (direction of fit by update laws).
-/
import Agree.Profiles
import Agree.Normative

namespace Agree.WillShape

open Agree Agree.Normative

/-! ## 1. Conditional wills: graph vs plan reductions -/

section Conditional

variable {ι C X : Type*}

/-- A conditional will: for each condition, a set of acceptable outcomes. -/
abbrev CondWill (C X : Type*) := C → Set X

/-- Graph reduction: a conditional will as a set over the enriched space `C × X`. -/
def graphOf (w : CondWill C X) : Set (C × X) := {p | p.2 ∈ w p.1}

/-- Inverse of the graph reduction. -/
def ungraph (G : Set (C × X)) : CondWill C X := fun c => {x | (c, x) ∈ G}

/-- The graph reduction is a bijection (currying). -/
def graphEquiv : CondWill C X ≃ Set (C × X) where
  toFun := graphOf
  invFun := ungraph
  left_inv _ := rfl
  right_inv _ := rfl

theorem graphOf_injective : Function.Injective (graphOf (C := C) (X := X)) :=
  graphEquiv.injective

/-- The graph reduction preserves and reflects inclusion. -/
theorem graphOf_subset_iff (w v : CondWill C X) : graphOf w ⊆ graphOf v ↔ ∀ c, w c ⊆ v c := by
  constructor
  · intro h c x hx
    exact h (show (c, x) ∈ graphOf w from hx)
  · rintro h ⟨c, x⟩ hx
    exact h c hx

/-- The graph reduction carries condition-wise intersection to intersection. -/
theorem graphOf_iInter (P : ι → CondWill C X) :
    graphOf (fun c => ⋂ i, P i c) = agreementSet (fun i => graphOf (P i)) := by
  ext ⟨c, x⟩
  simp [graphOf, agreementSet]

/-- Agreement at condition `c`. -/
def AgreeAt (c : C) (P : ι → CondWill C X) : Prop := (⋂ i, P i c).Nonempty

/-- Agreement at `c` is overlap of the graph-wills inside the fibre over `c`. -/
theorem agreeAt_iff_graph (c : C) (P : ι → CondWill C X) :
    AgreeAt c P ↔ ∃ x, (c, x) ∈ agreementSet (fun i => graphOf (P i)) := by
  simp [AgreeAt, agreementSet, graphOf, Set.Nonempty]

/-- Plain overlap of graph-wills = agreement at some condition. -/
theorem graph_overlap_iff (P : ι → CondWill C X) :
    (agreementSet (fun i => graphOf (P i))).Nonempty ↔ ∃ c, AgreeAt c P := by
  constructor
  · rintro ⟨⟨c, x⟩, h⟩
    exact ⟨c, (agreeAt_iff_graph c P).2 ⟨x, h⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := (agreeAt_iff_graph c P).1 hc
    exact ⟨_, hx⟩

/-- Plan reduction: the set of contingency plans that fit the will at every condition. -/
def planWill (w : CondWill C X) : Set (C → X) := {p | ∀ c, p c ∈ w c}

/-- Overlap over plans = agreement at every condition (uses choice). -/
theorem plan_overlap_iff (P : ι → CondWill C X) :
    (agreementSet (fun i => planWill (P i))).Nonempty ↔ ∀ c, AgreeAt c P := by
  classical
  constructor
  · rintro ⟨p, hp⟩ c
    refine ⟨p c, ?_⟩
    simp only [agreementSet, Set.mem_iInter, planWill, Set.mem_ofPred_eq] at hp
    exact Set.mem_iInter.2 fun i => hp i c
  · intro h
    refine ⟨fun c => (h c).some, ?_⟩
    simp only [agreementSet, Set.mem_iInter, planWill, Set.mem_ofPred_eq]
    intro i c
    exact Set.mem_iInter.1 (h c).some_mem i

/-- CEX: the plan reduction is lossy. Two conditional wills with the same plan-set (empty), which
differ on agreement at a condition with a common partner. -/
theorem plan_reduction_lossy :
    let w1 : CondWill Bool Bool := fun c => if c then {true} else ∅
    let w2 : CondWill Bool Bool := fun c => if c then {false} else ∅
    let w0 : CondWill Bool Bool := fun c => if c then {true} else Set.univ
    planWill w1 = planWill w2 ∧ w1 ≠ w2 ∧
      AgreeAt true (fun b : Bool => if b then w0 else w1) ∧
      ¬ AgreeAt true (fun b : Bool => if b then w0 else w2) := by
  intro w1 w2 w0
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    simp only [planWill, Set.mem_ofPred_eq]
    constructor <;> intro h <;> exact absurd (h false) (by simp [w1, w2])
  · intro h
    have := congrFun h true
    simp only [w1, w2, ite_true] at this
    exact absurd (this ▸ Set.mem_singleton true) (by simp)
  · refine ⟨true, Set.mem_iInter.2 fun b => ?_⟩
    cases b <;> simp [w0, w1]
  · rintro ⟨x, hx⟩
    have h1 := Set.mem_iInter.1 hx true
    have h2 := Set.mem_iInter.1 hx false
    simp [w0, w2] at h1 h2
    exact absurd (h1.symm.trans h2) (by simp)

/-- The Padoa test passes for the graph reduction (immediate from bijectivity): every notion on
conditional profiles factors through the profile of graph-wills. -/
theorem factors_through_graph {α : Type*} (N : (ι → CondWill C X) → α) :
    ∃ N' : (ι → Set (C × X)) → α, ∀ P, N P = N' (fun i => graphOf (P i)) :=
  ⟨fun Q => N (fun i => ungraph (Q i)), fun _ => rfl⟩

end Conditional

/-! ## 2. Covenant networks (65–66): the fixed-point reduction is the graph reduction -/

section Network

variable {V : Type*} (pred : V → Set V) (uncond : V → Prop)

/-- The set-will of `v` over the outcome space of performance states: "I perform iff I am bound". -/
def netWill (v : V) : Set (Set V) := {X | v ∈ X ↔ (uncond v ∨ pred v ⊆ X)}

/-- Consistent states are exactly the overlap of the induced set-wills. -/
theorem consistent_iff_mem_agreementSet (X : Set V) :
    X ∈ agreementSet (netWill pred uncond) ↔ NetConsistent pred uncond X := by
  simp only [agreementSet, Set.mem_iInter, netWill, Set.mem_ofPred_eq, NetConsistent]
  constructor
  · intro h; ext v; exact (h v).symm
  · intro h v; exact (Set.ext_iff.1 h v).symm

/-- 66's forced performers = the least element of the agreement set of the induced set-wills. -/
theorem lfp_least_of_agreementSet :
    OrderHom.lfp (bindStep pred uncond) ∈ agreementSet (netWill pred uncond) ∧
      ∀ X ∈ agreementSet (netWill pred uncond), OrderHom.lfp (bindStep pred uncond) ⊆ X := by
  refine ⟨(consistent_iff_mem_agreementSet _ _ _).2 (forced_performers pred uncond).1,
    fun X hX => (forced_performers pred uncond).2 X ((consistent_iff_mem_agreementSet _ _ _).1 hX)⟩

/-- General conditional commitment: `b v X` = "v is bound when the performers are `X`". -/
def boundWill (b : V → Set V → Prop) (v : V) : Set (Set V) := {X | v ∈ X ↔ b v X}

/-- The bound function is recoverable from the set-will (no information is lost). -/
theorem bound_recoverable (b : V → Set V → Prop) (v : V) (X : Set V) :
    b v X ↔ (v ∈ X ↔ X ∈ boundWill b v) := by
  simp only [boundWill, Set.mem_ofPred_eq]
  tauto

theorem boundWill_injective : Function.Injective (boundWill (V := V)) := by
  intro b b' h
  funext v X
  apply propext
  rw [bound_recoverable b v X, bound_recoverable b' v X, h]

/-- What the set reduction forgets: an unconditional member and a member with vacuous conditions
induce the same set-will (cf. 74.REV11). This difference is agreement-irrelevant: the one-step
operators coincide. -/
theorem vacuous_eq_unconditional (w : V) :
    let p1 : V → Set V := fun _ => {w}
    let p0 : V → Set V := fun _ => ∅
    netWill p1 (fun _ => True) = netWill p0 (fun _ => False) ∧
      bindStep p1 (fun _ => True) = bindStep p0 (fun _ => False) := by
  intro p1 p0
  refine ⟨?_, ?_⟩
  · funext v; ext X; simp [netWill, p1, p0]
  · ext X v; simp [p1, p0]

end Network

/-! ## 3. Prioritised wills: the top set alone is lossy; levels are conditions -/

section Priority

/-- Two-level prioritised wills over `Fin 3`: same tops, different fallbacks. Restricting to the
feasible set `{1, 2}` separates them. -/
theorem priority_padoa :
    let top : Set (Fin 3) := {0}
    let fbP : Bool → Set (Fin 3) := fun _ => {0, 1}
    let fbQ : Bool → Set (Fin 3) := fun b => if b then {0, 1} else {0, 2}
    let F : Set (Fin 3) := {1, 2}
    (∀ b : Bool, top ⊆ fbP b ∧ top ⊆ fbQ b) ∧
      (agreementSet (fun b => fbP b ∩ F)).Nonempty ∧
      ¬ (agreementSet (fun b => fbQ b ∩ F)).Nonempty := by
  intro top fbP fbQ F
  refine ⟨fun b => ⟨?_, ?_⟩, ⟨1, Set.mem_iInter.2 fun b => by simp [fbP, F]⟩, ?_⟩
  · intro x hx; simp_all [top, fbP]
  · intro x hx; cases b <;> simp_all [top, fbQ]
  · rintro ⟨x, hx⟩
    have h1 := Set.mem_iInter.1 hx true
    have h2 := Set.mem_iInter.1 hx false
    simp [fbQ, F] at h1 h2
    fin_cases x <;> simp_all

end Priority

/-! ## 4. Reasons: a set together with a reason -/

section Reasons

variable {R X : Type*}

/-- A will with a reason, as a set over `R × X`. -/
def reasonWill (r : R) (L : Set X) : Set (R × X) := {r} ×ˢ L

/-- Overlap of reason-wills = same reason and overlapping outcome sets ("agreement for the same
reason"); overlap of outcomes alone is the coarser "agreement whatever the reason". -/
theorem reason_overlap_iff (r₁ r₂ : R) (L₁ L₂ : Set X) :
    (reasonWill r₁ L₁ ∩ reasonWill r₂ L₂).Nonempty ↔ r₁ = r₂ ∧ (L₁ ∩ L₂).Nonempty := by
  constructor
  · rintro ⟨⟨r, x⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    exact ⟨h1.symm.trans h2, x, h1', h2'⟩
  · rintro ⟨rfl, x, h1, h2⟩
    exact ⟨(r₁, x), ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩

end Reasons

/-! ## 5. When is an agreement notion an overlap of sets? -/

section Characterisation

universe u v w

/-- Agreement represented as overlap under a uniform (party-independent) encoding. -/
def OverlapAgr {S : Type u} {Y : Type v} (e : S → Set Y) {ι : Sort w} (P : ι → S) : Prop :=
  (⋂ i, e (P i)).Nonempty

/-- Necessary condition: overlap is hereditary (dropping or duplicating parties preserves it), so it
depends only on which wills occur. -/
theorem overlap_hereditary {S : Type u} {Y : Type v} (e : S → Set Y) {ι κ : Sort w}
    (P : ι → S) (Q : κ → S) (hQP : Set.range Q ⊆ Set.range P) (h : OverlapAgr e P) :
    OverlapAgr e Q := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, Set.mem_iInter.2 fun k => ?_⟩
  obtain ⟨i, hi⟩ := hQP ⟨k, rfl⟩
  rw [← hi]
  exact Set.mem_iInter.1 hy i

/-- Sufficient condition: every down-closed family of "agreeable sets of wills" is overlap over a
suitable space (the space of agreeable sets itself). -/
theorem overlap_of_downClosed {S : Type u} (𝒜 : Set (Set S))
    (hdown : ∀ A ∈ 𝒜, ∀ B ⊆ A, B ∈ 𝒜) :
    ∃ (Y : Type u) (e : S → Set Y), ∀ (ι : Type w) (P : ι → S),
      OverlapAgr e P ↔ Set.range P ∈ 𝒜 := by
  refine ⟨𝒜, fun s => {A | s ∈ A.1}, fun ι P => ?_⟩
  constructor
  · rintro ⟨A, hA⟩
    apply hdown A.1 A.2
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iInter.1 hA i
  · intro h
    exact ⟨⟨_, h⟩, Set.mem_iInter.2 fun i => ⟨i, rfl⟩⟩

/-- Hence a non-hereditary agreement notion is not overlap under any uniform encoding. -/
theorem not_overlap_of_not_hereditary {S : Type u} (Agr : ∀ {ι : Type}, (ι → S) → Prop)
    {ι κ : Type} (P : ι → S) (Q : κ → S) (hQP : Set.range Q ⊆ Set.range P)
    (hP : Agr P) (hQ : ¬ Agr Q) :
    ¬ ∃ (Y : Type v) (e : S → Set Y), (OverlapAgr e P ↔ Agr P) ∧ (OverlapAgr e Q ↔ Agr Q) := by
  rintro ⟨Y, e, h1, h2⟩
  exact hQ (h2.1 (overlap_hereditary e P Q hQP (h1.2 hP)))

/-- Settledness (a unique agreed outcome, the form of 66.THM1's determinacy) is not hereditary. -/
theorem settled_not_hereditary :
    let P : Bool → Set Bool := fun b => if b then {true} else Set.univ
    let Q : Unit → Set Bool := fun _ => Set.univ
    Set.range Q ⊆ Set.range P ∧ (∃! x, x ∈ agreementSet P) ∧ ¬ ∃! x, x ∈ agreementSet Q := by
  intro P Q
  refine ⟨?_, ⟨true, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨_, rfl⟩; exact ⟨false, by simp [P, Q]⟩
  · exact Set.mem_iInter.2 fun b => by cases b <;> simp [P]
  · intro y hy
    simpa [P] using Set.mem_iInter.1 hy true
  · rintro ⟨x, -, hx⟩
    have h1 := hx true (by simp [agreementSet, Q])
    have h2 := hx false (by simp [agreementSet, Q])
    exact absurd (h1.trans h2.symm) (by simp)

/-- Trivialisation: with party-indexed encodings and an outcome space built from attitudes, every
agreement notion whatsoever is overlap. So "a will is a set" is cheap unless the outcome space is
fixed independently of the attitudes and the encoding is uniform. -/
theorem overlap_trivial {ι S : Type} (Agr : (ι → S) → Prop) :
    ∃ (Y : Type) (e : ι → S → Set Y), ∀ P, Agr P ↔ (⋂ i, e i (P i)).Nonempty := by
  refine ⟨{P // Agr P}, fun i s => {Q | Q.1 i = s}, fun P => ⟨fun h => ⟨⟨P, h⟩, ?_⟩, ?_⟩⟩
  · exact Set.mem_iInter.2 fun i => rfl
  · rintro ⟨Q, hQ⟩
    have : Q.1 = P := funext fun i => Set.mem_iInter.1 hQ i
    exact this ▸ Q.2

/-- Wills about wills: no outcome space records, at its points, every possible will over itself
(Cantor). So conditioning on arbitrary wills needs a hierarchy of spaces. Immediate. -/
theorem no_space_records_all_wills {Y : Type u} (rec : Y → Set Y) : ¬ Function.Surjective rec :=
  Function.cantor_surjective rec

end Characterisation

/-! ## 6. 25.OPEN2: direction of fit as update law -/

section Update

variable {ι Ω : Type*}

/-- Information law of a mind-to-world attitude: conditioning. -/
def condUpd (E A : Set Ω) : Set Ω := A ∩ E

/-- Information law of a world-to-mind attitude: invariance. -/
def keepUpd (_E A : Set Ω) : Set Ω := A

/-- Under invariance, agreement is untouched by any information. -/
theorem keep_agreement_stable (E : Set Ω) (P : ι → Set Ω) :
    agreementSet (fun i => keepUpd E (P i)) = agreementSet P := rfl

/-- Under conditioning, agreement shrinks to its part inside the evidence. -/
theorem cond_agreement (E : Set Ω) (P : ι → Set Ω) [Nonempty ι] :
    agreementSet (fun i => condUpd E (P i)) = agreementSet P ∩ E := by
  ext x
  simp only [agreementSet, condUpd, Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun i => (h i).1, (h (Classical.arbitrary ι)).2⟩,
    fun h i => ⟨h.1 i, h.2⟩⟩

/-- Any evidence-respecting, non-expanding law loses agreement when the evidence excludes it. -/
theorem evidential_loses (U : Set Ω → Set Ω → Set Ω) (hU : ∀ E A, U E A ⊆ A ∩ E)
    [Nonempty ι] (E : Set Ω) (P : ι → Set Ω) (h : agreementSet P ∩ E = ∅) :
    agreementSet (fun i => U E (P i)) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have hx' : ∀ i, x ∈ P i ∩ E := fun i => hU E _ (Set.mem_iInter.1 hx i)
  have : x ∈ agreementSet P ∩ E :=
    ⟨Set.mem_iInter.2 fun i => (hx' i).1, (hx' (Classical.arbitrary ι)).2⟩
  rw [h] at this
  exact this

/-- Padoa pair for laws: identical static profile, identical evidence; agreement survives under the
will-law and is lost under the evidence-law. -/
theorem law_padoa :
    let P : Bool → Set Bool := fun b => if b then {true} else Set.univ
    let E : Set Bool := {false}
    (agreementSet P).Nonempty ∧
      (agreementSet (fun i => keepUpd E (P i))).Nonempty ∧
      agreementSet (fun i => condUpd E (P i)) = ∅ := by
  intro P E
  have h0 : (agreementSet P).Nonempty :=
    ⟨true, Set.mem_iInter.2 fun b => by cases b <;> simp [P]⟩
  refine ⟨h0, h0, ?_⟩
  rw [cond_agreement]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hxE
  have := Set.mem_iInter.1 hx true
  simp [P] at this
  simp [E, this] at hxE

/-- A law cannot be both invariant and evidence-respecting at an attitude that the evidence does
not already contain. Immediate. -/
theorem roles_exclusive (U : Set Ω → Set Ω → Set Ω) (E A : Set Ω)
    (hinv : U E A = A) (hev : U E A ⊆ E) : A ⊆ E := hinv ▸ hev

/-- Act law of a world-to-mind attitude: the next world is drawn from the attitude when feasible. -/
def Guides (act : Set Ω → Set Ω → Set Ω) : Prop :=
  ∀ A F, (A ∩ F).Nonempty → act A F ⊆ A ∩ F ∧ (act A F).Nonempty

/-- Under a guiding act law with feasible overlap, some next world fulfils every will. -/
theorem guided_fulfils (act : Set Ω → Set Ω → Set Ω) (hG : Guides act) (P : ι → Set Ω)
    (F : Set Ω) (h : (agreementSet P ∩ F).Nonempty) :
    ∃ ω ∈ act (agreementSet P) F, ∀ i, ω ∈ P i := by
  obtain ⟨hsub, ω, hω⟩ := hG _ F h
  exact ⟨ω, hω, fun i => Set.mem_iInter.1 (hsub hω).1 i⟩

end Update

end Agree.WillShape
