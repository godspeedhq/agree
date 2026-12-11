/-
Stage 98. AgreementLayers: joint consistency as the root; richer forms of agreement as derived structure.

Plan of the file.
* §0  The root. `JointConsistent P` is 09.DEF1's "A(P) ≠ ∅" under its accurate name. Bridges show it
      is the same notion as `Commitment.Agr`, `ObligationFamilies.JointlySatisfiable` and
      `OverlapAgr id`. Structure theorems show what it can and cannot see.
* §1  Stances: coherence, taking a stance, shared stance (the dual of joint consistency), concord.
* §2  Distinctness (Agr₂₃) as a separate component.
* §3  Absence of opposition: neutrality, abstention, indifference, incoherence vs conflict,
      pairwise vs joint, identical acts.
* §4  Knowledge and recognition (E, CK from `Common`).
* §5  Non-coincidence from existing counterfactual structure (09.DEF3 difference-making, 80's
      restricted difference-making), with necessary alignment kept possible.
* §6  Realisation and the GJ core (J3′ and J4).
* §7  Commitment over time (58's non-narrowing) and covenants.
* §8  Comparability (00.DEF1's third value) without fixing the grain of the matter.
* §9  Bridges to the existing forms (Levels K1, Agr_that).

Free parameters vs derived quantities (standing check (a)) are stated per section.
-/
import Agree.Profiles
import Agree.Boundaries
import Agree.Roles
import Agree.WillShape
import Agree.Common
import Agree.Intervene
import Agree.Commitment
import Agree.Bridges
import Agree.ObligationFamilies
import Agree.Levels
import Mathlib.Tactic

namespace Agree.AgreementLayers

open Agree Set

/-! ## §0. The root: joint consistency

Free parameters: the party type `ι`, the outcome type `X`, the profile `P`. Nothing is derived. -/

section Root

variable {ι κ X : Type*}

/-- The root notion (09.DEF1 / 09.DEF2 "agree", Agr₀₉), renamed: some outcome lies in every will. -/
def JointConsistent (P : Profile ι X) : Prop := (agreementSet P).Nonempty

theorem jc_iff_exists (P : Profile ι X) : JointConsistent P ↔ ∃ x, ∀ i, x ∈ P i := by
  simp [JointConsistent, agreementSet, Set.Nonempty, Set.mem_iInter]

/-- Bridge (immediate): the root is `OverlapAgr` under the identity encoding (82, 84). -/
theorem jc_iff_overlapAgr_id (P : Profile ι X) :
    JointConsistent P ↔ WillShape.OverlapAgr (fun L : Set X => L) P := Iff.rfl

/-- Bridge (immediate): 72.THM1. The root applied to obligations is joint satisfiability. Nothing in
the notion refers to parties holding stances: it is the consistency of a family of constraints. -/
theorem jc_iff_jointlySatisfiable (O : ι → Set (ι → X)) :
    JointConsistent O ↔ ObligationFamilies.JointlySatisfiable O := Iff.rfl

/-- Bridge: 58's `Commitment.Agr` on finite wills is the root. -/
theorem jc_iff_commitment_agr {α : Type*} (W : ι → Finset α) :
    Commitment.Agr W ↔ JointConsistent (fun i => (W i : Set α)) :=
  Bridges.commitment_agr_eq W

/-- Decidable form for finite wills. -/
theorem jc_coe {α : Type*} (W : ι → Finset α) :
    JointConsistent (fun i => (W i : Set α)) ↔ ∃ x, ∀ i, x ∈ W i := by
  rw [jc_iff_exists]; simp

/-- (R1) Upward closure: enlarging any will preserves joint consistency. -/
theorem jc_mono {P Q : Profile ι X} (h : ∀ i, P i ⊆ Q i) (hP : JointConsistent P) :
    JointConsistent Q := by
  obtain ⟨x, hx⟩ := (jc_iff_exists P).1 hP
  exact (jc_iff_exists Q).2 ⟨x, fun i => h i (hx i)⟩

/-- (R2) Parties with no stance at all are jointly consistent. -/
theorem jc_univ [Nonempty X] : JointConsistent (fun _ : ι => (univ : Set X)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (jc_iff_exists _).2 ⟨x, fun _ => mem_univ x⟩

/-- (R3) One internally inconsistent party makes the family inconsistent, whatever the others will. -/
theorem not_jc_of_empty (P : Profile ι X) (i : ι) (hi : P i = ∅) : ¬ JointConsistent P := by
  rw [jc_iff_exists]
  rintro ⟨x, hx⟩
  have := hx i
  rw [hi] at this
  exact this

/-- (R4) Reindexing along a surjection does not change the agreement set: the root cannot count
parties or see duplicates. -/
theorem agreementSet_comp_surj (P : Profile ι X) (σ : κ → ι) (hσ : Function.Surjective σ) :
    agreementSet (P ∘ σ) = agreementSet P := by
  ext x
  simp only [agreementSet, mem_iInter, Function.comp]
  constructor
  · intro h i
    obtain ⟨k, rfl⟩ := hσ i
    exact h k
  · intro h k
    exact h (σ k)

theorem jc_comp_surj (P : Profile ι X) (σ : κ → ι) (hσ : Function.Surjective σ) :
    JointConsistent (P ∘ σ) ↔ JointConsistent P := by
  unfold JointConsistent
  rw [agreementSet_comp_surj P σ hσ]

/-- (R5) Heredity: any subfamily (or reindexing) of a jointly consistent family is consistent. -/
theorem jc_comp (P : Profile ι X) (σ : κ → ι) (h : JointConsistent P) :
    JointConsistent (P ∘ σ) := by
  obtain ⟨x, hx⟩ := (jc_iff_exists P).1 h
  exact (jc_iff_exists _).2 ⟨x, fun k => hx (σ k)⟩

/-- (R6) The root depends only on the *set* of wills present, not on who holds them. -/
theorem jc_iff_sInter_range (P : Profile ι X) :
    JointConsistent P ↔ (⋂₀ Set.range P).Nonempty := by
  rw [sInter_range]; rfl

/-- (R7) 00.CONJ1 made exact: a family is jointly consistent iff the single will "their
conjunction" is consistent (non-empty), i.e. iff one party holding A(P) would be self-consistent. -/
theorem jc_iff_one_party (P : Profile ι X) :
    JointConsistent P ↔ JointConsistent (fun _ : Unit => agreementSet P) := by
  unfold JointConsistent
  rw [agreementSet_one_party]

/-- (R8) With one party, the root is self-consistency (31.THM1 boundary). -/
theorem jc_one_party (L : Set X) : JointConsistent (fun _ : Unit => L) ↔ L.Nonempty := by
  unfold JointConsistent
  rw [agreementSet_one_party]

/-- (R9) With no parties, the root holds iff some outcome exists (vacuity, 31.THM1). -/
theorem jc_no_parties (P : Profile Empty X) : JointConsistent P ↔ Nonempty X := by
  unfold JointConsistent
  rw [agreementSet_no_parties]
  exact ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, mem_univ x⟩⟩

/-- Two parties willing opposite singletons are not jointly consistent. -/
theorem not_jc_singletons : ¬ JointConsistent (fun i : Bool => ({i} : Set Bool)) := by
  rw [jc_iff_exists]
  rintro ⟨x, hx⟩
  have h1 : x = true := hx true
  have h2 : x = false := hx false
  rw [h1] at h2
  exact Bool.noConfusion h2

end Root

/-! ## §1. Stances, shared stance, concord

Free parameters: the profile. Derived: coherence, stance-taking, shared stance, informativeness. -/

section Stance

variable {ι X : Type*}

/-- A will is coherent if it accepts something (internal consistency of one party). -/
def Coherent (L : Set X) : Prop := L.Nonempty

/-- A will takes a stance if it excludes something. `univ` is neutrality: no stance. -/
def TakesStance (L : Set X) : Prop := L ≠ univ

/-- A meaningful stance is coherent and excludes something. -/
def Meaningful (L : Set X) : Prop := Coherent L ∧ TakesStance L

def AllMeaningful (P : Profile ι X) : Prop := ∀ i, Meaningful (P i)

/-- Shared stance (alignment): some outcome every party excludes. -/
def SharedStance (P : Profile ι X) : Prop := ∃ x, ∀ i, x ∉ P i

/-- 45's (M1), informativeness: the agreement set is not everything. -/
def Informative (P : Profile ι X) : Prop := agreementSet P ≠ univ

/-- Concord: jointly consistent, with a shared stance. -/
def Concord (P : Profile ι X) : Prop := JointConsistent P ∧ SharedStance P

/-- Shared stance is the root applied to the *complements*: the dual of joint consistency. -/
theorem shared_iff_jc_compl (P : Profile ι X) :
    SharedStance P ↔ JointConsistent (fun i => (P i)ᶜ) := by
  rw [jc_iff_exists]; rfl

/-- Shared stance is Agr_that (P5, `AgreeThat`) on some proposition that excludes something. -/
theorem shared_iff_agreeThat (P : Profile ι X) :
    SharedStance P ↔ ∃ φ : Set X, φ ≠ univ ∧ ∀ i, P i ⊆ φ := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨{x}ᶜ, fun h => ?_, fun i y hy hyx => hx i (hyx ▸ hy)⟩
    have : x ∈ ({x}ᶜ : Set X) := h ▸ mem_univ x
    exact this rfl
  · rintro ⟨φ, hφ, hsub⟩
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem φ).1 hφ
    exact ⟨x, fun i hi => hx (hsub i hi)⟩

/-- A shared stance makes every party take a stance. -/
theorem takes_of_shared {P : Profile ι X} (h : SharedStance P) (i : ι) : TakesStance (P i) := by
  obtain ⟨x, hx⟩ := h
  intro hi
  exact hx i (hi ▸ mem_univ x)

/-- Shared stance is downward closed (the root is upward closed, R1). -/
theorem shared_anti {P Q : Profile ι X} (h : ∀ i, Q i ⊆ P i) (hP : SharedStance P) :
    SharedStance Q := by
  obtain ⟨x, hx⟩ := hP
  exact ⟨x, fun i hq => hx i (h i hq)⟩

/-- 45's (M1) is "some party takes a stance", not "every party does". -/
theorem informative_iff (P : Profile ι X) : Informative P ↔ ∃ i, TakesStance (P i) := by
  unfold Informative TakesStance agreementSet
  rw [Ne, iInter_eq_univ]
  push Not
  rfl

/-- Dependency: joint consistency together with a shared stance gives meaningful stances. -/
theorem meaningful_of_concord {P : Profile ι X} (h : Concord P) : AllMeaningful P := by
  obtain ⟨x, hx⟩ := (jc_iff_exists P).1 h.1
  exact fun i => ⟨⟨x, hx i⟩, takes_of_shared h.2 i⟩

/-- Equal wills (09.DEF2 "coincide") that are meaningful give concord. -/
theorem concord_of_equal [Nonempty ι] {P : Profile ι X} (heq : ∀ i j, P i = P j)
    (hm : AllMeaningful P) : Concord P := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨⟨x, hx⟩, hs⟩ := hm i₀
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hs
  refine ⟨(jc_iff_exists P).2 ⟨x, fun i => heq i₀ i ▸ hx⟩, y, fun i hi => hy ?_⟩
  rw [heq i₀ i]; exact hi

/-! Decidable forms on finite wills, for the combination theorem. -/

theorem allMeaningful_coe {α : Type*} [Fintype α] (W : ι → Finset α) :
    AllMeaningful (fun i => (W i : Set α)) ↔ ∀ i, (W i).Nonempty ∧ W i ≠ Finset.univ := by
  simp [AllMeaningful, Meaningful, Coherent, TakesStance, Finset.coe_nonempty, Finset.coe_eq_univ]

theorem shared_coe {α : Type*} (W : ι → Finset α) :
    SharedStance (fun i => (W i : Set α)) ↔ ∃ x, ∀ i, x ∉ W i := by
  simp [SharedStance]

/-- A two-party profile on three outcomes from two finite wills. -/
def fp (s t : Finset (Fin 3)) : Profile Bool (Fin 3) :=
  fun i => ((if i then s else t : Finset (Fin 3)) : Set (Fin 3))

theorem fp_eq (s t : Finset (Fin 3)) :
    fp s t = fun i => ((fun j : Bool => if j then s else t) i : Set (Fin 3)) := rfl

/-- THM-L1 (independence of the will-level components). For two parties and three outcomes, every
combination of (joint consistency, all stances meaningful, shared stance) occurs except the one
excluded by `meaningful_of_concord`: seven of eight. -/
theorem seven_combinations (a b c : Bool) (h : a = true → c = true → b = true) :
    ∃ P : Profile Bool (Fin 3),
      (JointConsistent P ↔ a = true) ∧ (AllMeaningful P ↔ b = true) ∧
        (SharedStance P ↔ c = true) := by
  have key : ∀ s t : Finset (Fin 3),
      (JointConsistent (fp s t) ↔ ∃ x, ∀ i : Bool, x ∈ (if i then s else t)) ∧
      (AllMeaningful (fp s t) ↔
        ∀ i : Bool, (if i then s else t).Nonempty ∧ (if i then s else t) ≠ Finset.univ) ∧
      (SharedStance (fp s t) ↔ ∃ x, ∀ i : Bool, x ∉ (if i then s else t)) := fun s t =>
    ⟨by rw [fp_eq, jc_coe], by rw [fp_eq, allMeaningful_coe], by rw [fp_eq, shared_coe]⟩
  cases a <;> cases b <;> cases c
  · exact ⟨fp ∅ Finset.univ, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩
  · exact ⟨fp ∅ {0}, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩
  · exact ⟨fp {0, 1} {2}, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩
  · exact ⟨fp {0} {1}, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩
  · exact ⟨fp Finset.univ Finset.univ, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩
  · exact absurd (h rfl rfl) (by decide)
  · exact ⟨fp {0, 1} {0, 2}, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩
  · exact ⟨fp {0} {0}, by rw [(key _ _).1, (key _ _).2.1, (key _ _).2.2]; decide⟩

/-- CEX-L1 (compatibility is not alignment): {0,1} and {0,2} are jointly consistent and meaningful,
with no shared stance. -/
theorem compatible_not_aligned :
    JointConsistent (fp {0, 1} {0, 2}) ∧ AllMeaningful (fp {0, 1} {0, 2}) ∧
      ¬ SharedStance (fp {0, 1} {0, 2}) := by
  obtain ⟨P, h1, h2, h3⟩ := seven_combinations true true false (fun _ h => absurd h (by decide))
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fp_eq, jc_coe, allMeaningful_coe, shared_coe] <;> decide

/-- CEX-L2 (alignment is not consistency): {0} and {1} share the stance "not 2", and are disjoint. -/
theorem aligned_not_jc : SharedStance (fp {0} {1}) ∧ ¬ JointConsistent (fp {0} {1}) := by
  refine ⟨?_, ?_⟩ <;> simp only [fp_eq, jc_coe, shared_coe] <;> decide

/-- CEX-L3 (concord is neither upward nor downward closed). -/
theorem concord_not_monotone :
    (Concord (fp {0} {0}) ∧ (∀ i, fp {0} {0} i ⊆ fp Finset.univ Finset.univ i) ∧
        ¬ Concord (fp Finset.univ Finset.univ)) ∧
      (Concord (fp {0, 1} {0, 1}) ∧ (∀ i, fp {0} {1} i ⊆ fp {0, 1} {0, 1} i) ∧
        ¬ Concord (fp {0} {1})) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact ⟨by simp only [fp_eq, jc_coe]; decide, by simp only [fp_eq, shared_coe]; decide⟩
  · intro i; cases i <;> simp [fp]
  · rintro ⟨-, h⟩; revert h; simp only [fp_eq, shared_coe]; decide
  · exact ⟨by simp only [fp_eq, jc_coe]; decide, by simp only [fp_eq, shared_coe]; decide⟩
  · intro i; cases i <;> simp [fp]
  · rintro ⟨h, -⟩; revert h; simp only [fp_eq, jc_coe]; decide

end Stance

/-! ## §2. Distinctness (Agr₂₃) is a separate component

Free parameters: a record type `σ` (each party's whole attitude on the matter), a projection `will`,
and the records `R`. Derived: the will profile `will ∘ R`. Distinctness is read off the records, as
in 23.DEF1 when outcomes do not mention parties (24.REV3). -/

section Distinct

variable {ι X σ : Type*}

def Agr23 (will : σ → Set X) (R : ι → σ) : Prop :=
  JointConsistent (will ∘ R) ∧ ∃ i j, R i ≠ R j

theorem agr23_jc {will : σ → Set X} {R : ι → σ} (h : Agr23 will R) : JointConsistent (will ∘ R) :=
  h.1

/-- CEX-L4 (Padoa pair for distinctness). Two record families with the *same* will profile: one
satisfies Agr₂₃ (records differ in a second attitude, 30.THM1), the other does not (one record
duplicated). So distinctness is not a function of the will profile, and the root cannot see it. -/
theorem agr23_padoa :
    let R₁ : Bool → Set Bool × ℕ := fun _ => ({true}, 0)
    let R₂ : Bool → Set Bool × ℕ := fun b => ({true}, if b then 0 else 1)
    (Prod.fst ∘ R₁ = Prod.fst ∘ R₂) ∧ JointConsistent (Prod.fst ∘ R₁) ∧
      ¬ Agr23 Prod.fst R₁ ∧ Agr23 Prod.fst R₂ := by
  intro R₁ R₂
  have hjc : JointConsistent (Prod.fst ∘ R₁) := (jc_iff_exists _).2 ⟨true, fun _ => rfl⟩
  refine ⟨rfl, hjc, fun ⟨_, i, j, h⟩ => h rfl, hjc, true, false, ?_⟩
  simp [R₂]

/-- Distinct records with disjoint wills: distinctness without joint consistency. -/
theorem distinct_not_agr23 :
    let R : Bool → Set Bool × ℕ := fun b => ({b}, 0)
    R true ≠ R false ∧ ¬ JointConsistent (Prod.fst ∘ R) ∧ ¬ Agr23 Prod.fst R := by
  intro R
  have hn : ¬ JointConsistent (Prod.fst ∘ R) := not_jc_singletons
  exact ⟨by simp [R], hn, fun h => hn h.1⟩

end Distinct

/-! ## §3. Absence of opposition is not agreement

Free parameters: profiles; for indifference, an evaluation `u`. -/

section Absence

variable {ι X : Type*}

/-- Neutrality: the will accepts everything. -/
def Neutral (L : Set X) : Prop := L = univ

/-- Indifference: the evaluation (P4b) is flat. A property of evaluation, not of will. -/
def Indifferent (u : X → ℕ) : Prop := ∀ x y, u x = u y

/-- Abstention: a party submits no stance; for the root it is read as accepting everything. -/
def withAbstention (Q : ι → Option (Set X)) : Profile ι X := fun i => (Q i).getD univ

/-- A neutral (or abstaining) extra party is invisible to the root: adding it leaves the agreement
set unchanged. -/
theorem neutral_party_invisible (P : Profile ι X) :
    agreementSet (Sum.elim P (fun _ : Unit => (univ : Set X))) = agreementSet P := by
  ext x
  simp only [agreementSet, mem_iInter]
  constructor
  · intro h i; exact h (Sum.inl i)
  · intro h k
    cases k with
    | inl i => exact h i
    | inr _ => exact mem_univ x

/-- Abstention and neutrality give the same root verdict. -/
theorem abstention_is_neutrality (Q : ι → Option (Set X)) (i : ι) (hi : Q i = none) :
    Neutral (withAbstention Q i) := by
  simp [Neutral, withAbstention, hi]

/-- CEX-L5 (indifference and neutrality are independent; immediate, they are different data). -/
theorem neutral_indifferent_independent :
    (Neutral (univ : Set Bool) ∧ ¬ Indifferent (fun b : Bool => if b then 1 else 0)) ∧
      (¬ Neutral ({true} : Set Bool) ∧ Indifferent (fun _ : Bool => 0)) := by
  refine ⟨⟨rfl, fun h => by simpa using h true false⟩, ⟨fun h => ?_, fun _ _ => rfl⟩⟩
  have : false ∈ ({true} : Set Bool) := h ▸ mem_univ false
  simp at this

/-- Conflict between parties: each is coherent and the family is not consistent. -/
def Conflict (P : Profile ι X) : Prop := (∀ i, Coherent (P i)) ∧ ¬ JointConsistent P

/-- Incoherence of a party. -/
def Incoherent (P : Profile ι X) : Prop := ∃ i, ¬ Coherent (P i)

/-- The root's failure lumps two different things together. -/
theorem not_jc_iff (P : Profile ι X) : ¬ JointConsistent P ↔ Conflict P ∨ Incoherent P := by
  constructor
  · intro h
    by_cases hc : ∀ i, Coherent (P i)
    · exact Or.inl ⟨hc, h⟩
    · push Not at hc; exact Or.inr hc
  · rintro (⟨-, h⟩ | ⟨i, hi⟩)
    · exact h
    · exact not_jc_of_empty P i (Set.not_nonempty_iff_eq_empty.1 hi)

/-- CEX-L6: incoherence without conflict. One empty will; the other parties' wills are equal. -/
theorem incoherent_not_conflict :
    let P : Profile (Fin 3) Bool := fun i => if i = 0 then ∅ else {true}
    ¬ JointConsistent P ∧ Incoherent P ∧ ¬ Conflict P ∧ P 1 = P 2 := by
  intro P
  have h0 : P 0 = ∅ := rfl
  refine ⟨not_jc_of_empty P 0 h0, ⟨0, fun ⟨x, hx⟩ => by rw [h0] at hx; exact hx⟩,
    fun ⟨hc, _⟩ => ?_, rfl⟩
  obtain ⟨x, hx⟩ := hc 0
  rw [h0] at hx; exact hx

/-- No pairwise conflict. -/
def PairwiseConsistent (P : Profile ι X) : Prop := ∀ i j, (P i ∩ P j).Nonempty

/-- CEX-L7 (00.CEX1): pairwise consistency does not give joint consistency. "Not both p and q",
"p", "q" on Bool × Bool. -/
theorem pairwise_not_joint :
    let W : Fin 3 → Finset (Bool × Bool) :=
      ![{(false, false), (false, true), (true, false)}, {(true, false), (true, true)},
        {(false, true), (true, true)}]
    PairwiseConsistent (fun i => (W i : Set (Bool × Bool))) ∧
      ¬ JointConsistent (fun i => (W i : Set (Bool × Bool))) := by
  intro W
  refine ⟨?_, ?_⟩
  · have : ∀ i j, ∃ x, x ∈ W i ∧ x ∈ W j := by decide
    intro i j
    obtain ⟨x, h1, h2⟩ := this i j
    exact ⟨x, Finset.mem_coe.2 h1, Finset.mem_coe.2 h2⟩
  · rw [jc_coe]; decide

/-- CEX-L8 (no opposition, no agreement): neutral parties have no pairwise conflict and are jointly
consistent, and none takes a stance. -/
theorem no_opposition_no_stance :
    PairwiseConsistent (fun _ : Bool => (univ : Set Bool)) ∧
      JointConsistent (fun _ : Bool => (univ : Set Bool)) ∧
      ∀ i, ¬ TakesStance ((fun _ : Bool => (univ : Set Bool)) i) :=
  ⟨fun _ _ => ⟨true, mem_univ _, mem_univ _⟩, jc_univ, fun _ h => h rfl⟩

/-- CEX-L9 (identical acts are not agreement): both parties perform the same act (the joint act
has equal components), yet their wills are disjoint: Ben acts against his will. -/
theorem identical_acts_not_jc :
    let x : Bool × Bool := (true, true)
    let P : Profile Bool (Bool × Bool) := fun b => if b then {(true, true)} else {(false, false)}
    x.1 = x.2 ∧ ¬ JointConsistent P := by
  intro x P
  refine ⟨rfl, ?_⟩
  rw [jc_iff_exists]
  rintro ⟨y, hy⟩
  have h1 : y = (true, true) := hy true
  have h2 : y = (false, false) := hy false
  rw [h1] at h2
  simp at h2

end Absence

/-! ## §4. Knowledge and recognition

Free parameters: states `Ω`, information `π i : Ω → C`, the state-dependent profile `P : Ω → Profile`.
Derived: the event "the profile is jointly consistent", E and CK of it (from `Common`). -/

section Epistemic

variable {Ω ι X C : Type*}

def JCEvent (P : Ω → Profile ι X) : Set Ω := {ω | JointConsistent (P ω)}

/-- J4 for the root: everyone knows the wills are jointly consistent. -/
def EachKnowsJC (π : ι → Ω → C) (P : Ω → Profile ι X) (ω : Ω) : Prop :=
  ω ∈ Common.E (C := fun _ => C) π (JCEvent P)

/-- 16/33: it is common knowledge that the wills are jointly consistent. -/
def CommonKnowsJC (π : ι → Ω → C) (P : Ω → Profile ι X) (ω : Ω) : Prop :=
  ω ∈ Common.CK (C := fun _ => C) π (JCEvent P)

/-- Recognition: `i` knows what `j` wills. -/
def Recognises (π : ι → Ω → C) (P : Ω → Profile ι X) (i j : ι) (ω : Ω) : Prop :=
  Knows (π i) {ω' | P ω' j = P ω j} ω

theorem ck_each {π : ι → Ω → C} {P : Ω → Profile ι X} {ω : Ω} (h : CommonKnowsJC π P ω) :
    EachKnowsJC π P ω := h 0

/-- Knowledge is factive, so known joint consistency is joint consistency (immediate). -/
theorem each_jc [Nonempty ι] {π : ι → Ω → C} {P : Ω → Profile ι X} {ω : Ω}
    (h : EachKnowsJC π P ω) : JointConsistent (P ω) :=
  Common.E_subset (C := fun _ => C) π (JCEvent P) h

/-- CEX-L10 (consistency without knowledge): at state `true` the wills are consistent; a blind
party cannot tell it from state `false`, where they are not. -/
theorem jc_not_known :
    let P : Bool → Profile Bool Bool := fun ω i => if ω then univ else {i}
    let π : Bool → Bool → Unit := fun _ _ => ()
    JointConsistent (P true) ∧ ¬ EachKnowsJC π P true := by
  intro P π
  refine ⟨jc_univ, fun h => ?_⟩
  have := h true false rfl
  exact not_jc_singletons this

/-- CEX-L11 (everyone knows, not common knowledge): 39.CEX1's information on three states, with the
wills consistent except at state 2. -/
theorem each_not_common :
    let P : Fin 3 → Profile Bool Bool := fun ω i => if ω = 2 then {i} else univ
    let π : Bool → Fin 3 → Bool := fun i ω => if i then decide (ω = 2) else decide (ω = 0)
    EachKnowsJC π P 0 ∧ ¬ CommonKnowsJC π P 0 := by
  intro P π
  have hev : JCEvent P = {ω | ω ≠ 2} := by
    ext ω
    show JointConsistent (P ω) ↔ ω ≠ 2
    by_cases h : ω = 2
    · subst h
      exact ⟨fun hj => absurd hj not_jc_singletons, fun hn => absurd rfl hn⟩
    · have hP : P ω = fun _ => univ := funext fun i => by simp [P, h]
      rw [hP]
      exact ⟨fun _ => h, fun _ => jc_univ⟩
  have key := Common.nonnested_no_ck
  simp only at key
  unfold EachKnowsJC CommonKnowsJC
  rw [hev]
  exact key

/-- CEX-L12 (knowing consistency without recognising the other's stance). Ann (`true`) wills
{true}; Ben's will is {true} or everything, and Ann cannot tell which. The wills are consistent in
both states, so everyone knows it; Ann does not know what Ben wills. -/
theorem known_without_recognition :
    let P : Bool → Profile Bool Bool := fun ω i => if i then {true} else (if ω then {true} else univ)
    let π : Bool → Bool → Bool := fun i ω => if i then true else ω
    EachKnowsJC π P true ∧ ¬ Recognises π P true false true := by
  intro P π
  refine ⟨fun i ω' _ => ?_, fun h => ?_⟩
  · show JointConsistent (P ω')
    exact (jc_iff_exists _).2 ⟨true, fun j => by cases j <;> cases ω' <;> simp [P]⟩
  · have h' : P false false = P true false := h false rfl
    have : false ∈ P true false := h' ▸ (by simp [P])
    simp [P] at this

end Epistemic

/-! ## §5. Non-coincidence from existing counterfactual structure

Free parameters: a response map `g : Profile ι X → ι → A` (each party's contribution as a function
of the whole will profile; 16's J3, 80's mechanisms), and for the restricted reading a domain `R` of
possible profiles (80). Derived: responsiveness via 09.DEF3 `DifferenceMaker` and 39/80's
`DifferenceMakerOn`. No new primitive. -/

section NonCoincidence

variable {ι X A : Type*}

/-- `j`'s will makes a difference to `i`'s contribution (09.DEF3 applied to `i`'s contribution). -/
def Responds (g : Profile ι X → ι → A) (i j : ι) : Prop := DifferenceMaker (fun P => g P i) j

/-- 16.DEF1's J3′ (cross-responsiveness), counterpossible reading. -/
def CrossResponsive (g : Profile ι X → ι → A) : Prop := ∀ i, ∃ j, j ≠ i ∧ Responds g i j

/-- J3′ restricted to the possible profiles `R` (80's reading (i)). -/
def CrossResponsiveOn (R : Set (Profile ι X)) (g : Profile ι X → ι → A) : Prop :=
  ∀ i, ∃ j, j ≠ i ∧ Deference.DifferenceMakerOn R (fun P => g P i) j

/-- Separable response (the picnickers, 16.CEX1): each contribution depends on its owner's will only. -/
def Separable (g : Profile ι X → ι → A) : Prop := ∀ P Q i, P i = Q i → g P i = g Q i

theorem not_responds_of_separable {g : Profile ι X → ι → A} (h : Separable g) {i j : ι}
    (hij : j ≠ i) : ¬ Responds g i j := by
  rintro ⟨P, Q, hPQ, hne⟩
  exact hne (h P Q i (hPQ i (Ne.symm hij)))

theorem not_cross_of_separable [Nonempty ι] {g : Profile ι X → ι → A} (h : Separable g) :
    ¬ CrossResponsive g := by
  intro hc
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, hj, hr⟩ := hc i
  exact not_responds_of_separable h hj hr

/-- Under necessary linkage of all wills (one will, 12/80), the restricted reading fails (80.THM1). -/
theorem not_crossOn_of_linked {R : Set (Profile ι X)} (hR : Intervene.LinkedOn R univ)
    [Nonempty ι] (g : Profile ι X → ι → A) : ¬ CrossResponsiveOn R g := by
  intro hc
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, hj, hdm⟩ := hc i
  exact Intervene.no_differenceMakerOn_of_linked R (fun P => g P i) (Ne.symm hj)
    (fun P hP => hR P hP j (mem_univ j) i (mem_univ i)) hdm

/-- Picnickers: each runs to the shelter iff its own will accepts the shelter outcome `true`. -/
def gSep : Profile Bool Bool → Bool → Prop := fun P i => true ∈ P i

/-- Cross-responsive version: each runs iff both wills accept `true` (the other's will matters). -/
def gResp : Profile Bool Bool → Bool → Prop := fun P i => true ∈ P i ∧ true ∈ P (!i)

theorem gSep_separable : Separable gSep := fun P Q i h => by simp only [gSep, h]

theorem gResp_cross : CrossResponsive gResp := by
  intro i
  refine ⟨!i, by cases i <;> decide, fun _ => univ, fun k => if k = !i then ∅ else univ, ?_, ?_⟩
  · intro k hk; simp [hk]
  · intro h
    have hl : gResp (fun _ => univ) i := ⟨mem_univ _, mem_univ _⟩
    simp only [] at h
    rw [h] at hl
    cases i <;> simp [gResp] at hl

/-- The actual profile in the snapshot: both will the shelter. -/
def P0 : Profile Bool Bool := fun _ => {true}

/-- THM-L2 (00.ARG1 machine-checked: a snapshot cannot tell agreement from coincidence). The two
response maps produce the same contributions at the actual profile, which is jointly consistent,
meaningful and realised at `true`; one is cross-responsive and the other is not. So
non-coincidence is not a function of the actual profile, contributions and outcome. -/
theorem snapshot_padoa :
    gSep P0 = gResp P0 ∧ JointConsistent P0 ∧ true ∈ agreementSet P0 ∧
      CrossResponsive gResp ∧ ¬ CrossResponsive gSep := by
  refine ⟨?_, (jc_iff_exists _).2 ⟨true, fun _ => rfl⟩, mem_iInter.2 fun _ => rfl, gResp_cross,
    not_cross_of_separable gSep_separable⟩
  funext i
  simp [gSep, gResp, P0]

/-- Profiles with all wills equal and non-empty: "one will", necessarily aligned. -/
def allEqualNE : Set (Profile ι X) := {P | (∀ i j, P i = P j) ∧ ∀ i, (P i).Nonempty}

theorem jc_on_allEqualNE [Nonempty ι] : ∀ P ∈ (allEqualNE : Set (Profile ι X)), JointConsistent P := by
  rintro P ⟨heq, hne⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, hx⟩ := hne i₀
  exact (jc_iff_exists P).2 ⟨x, fun i => heq i₀ i ▸ hx⟩

/-- THM-L3 (necessary alignment with non-coincidence). On the one-will domain, joint consistency is
necessary; the counterpossible reading of J3′ holds and the restricted reading fails. -/
theorem necessary_alignment_noncoincident :
    (∀ P ∈ (allEqualNE : Set (Profile Bool Bool)), JointConsistent P) ∧
      CrossResponsive gResp ∧ ¬ CrossResponsiveOn allEqualNE gResp :=
  ⟨jc_on_allEqualNE, gResp_cross,
    not_crossOn_of_linked
      (fun P hP i _ j _ => (show (∀ i j, P i = P j) ∧ _ from hP).1 i j) gResp⟩

/-- THM-L4 (necessary consistency with *restricted* non-coincidence). On the domain of all
jointly consistent profiles, joint consistency is necessary by construction, and J3′ holds even
in the restricted reading: what it needs is possible variation of wills, not possible
disagreement. -/
theorem necessary_jc_restricted_noncoincident :
    (∀ P ∈ {P : Profile Bool Bool | JointConsistent P}, JointConsistent P) ∧
      CrossResponsiveOn {P : Profile Bool Bool | JointConsistent P} gResp := by
  refine ⟨fun _ h => h, fun i => ⟨!i, by cases i <;> decide, fun _ => univ, jc_univ,
    fun k => if k = !i then {false} else univ, ?_, ?_, ?_⟩⟩
  · exact (jc_iff_exists _).2 ⟨false, fun k => by by_cases hk : k = !i <;> simp [hk]⟩
  · intro k hk; simp [hk]
  · intro h
    have hl : gResp (fun _ => univ) i := ⟨mem_univ _, mem_univ _⟩
    simp only [] at h
    rw [h] at hl
    cases i <;> simp [gResp] at hl

/-- CEX-L13 (non-coincidence without consistency): the responsive map with disjoint wills. -/
theorem cross_not_jc : CrossResponsive gResp ∧ ¬ JointConsistent (fun i : Bool => ({i} : Set Bool)) :=
  ⟨gResp_cross, not_jc_singletons⟩

end NonCoincidence

/-! ## §6. Joint realisation and the GJ core (J3′, J4)

Free parameters: states, information, state-dependent profile and outcome `x : Ω → X`, and a fixed
response map. Derived: realisation (J1, K1), known realisation (J4). -/

section Realisation

variable {Ω ι X C : Type*}

/-- J1 / K1: the actual outcome lies in every will. -/
def Realised (P : Profile ι X) (x : X) : Prop := x ∈ agreementSet P

theorem realised_jc {P : Profile ι X} {x : X} (h : Realised P x) : JointConsistent P := ⟨x, h⟩

/-- J4: every party knows that the actual outcome fits every will. -/
def KnownFit (π : ι → Ω → C) (P : Ω → Profile ι X) (x : Ω → X) (ω : Ω) : Prop :=
  ∀ i, Knows (π i) {ω' | Realised (P ω') (x ω')} ω

/-- J4 implies J1 under factive (S5) knowledge, so J1 is redundant in GJ (immediate). -/
theorem knownFit_realised [Nonempty ι] {π : ι → Ω → C} {P : Ω → Profile ι X} {x : Ω → X} {ω : Ω}
    (h : KnownFit π P x ω) : Realised (P ω) (x ω) :=
  (knows_true (h (Classical.arbitrary ι)) : ω ∈ {ω' | Realised (P ω') (x ω')})

/-- CEX-L14 (realisation is not consistency's equal): consistent wills, actual outcome outside. -/
theorem jc_not_realised :
    JointConsistent (fun _ : Bool => ({true} : Set Bool)) ∧
      ¬ Realised (fun _ : Bool => ({true} : Set Bool)) false := by
  refine ⟨(jc_iff_exists _).2 ⟨true, fun _ => rfl⟩, fun h => ?_⟩
  have : false ∈ ({true} : Set Bool) := mem_iInter.1 h true
  simp at this

/-- CEX-L15 (realised, no stance): the outcome fits because nobody excludes anything. -/
theorem realised_no_stance :
    Realised (fun _ : Bool => (univ : Set Bool)) true ∧
      ∀ i, ¬ TakesStance ((fun _ : Bool => (univ : Set Bool)) i) :=
  ⟨mem_iInter.2 fun _ => mem_univ _, fun _ h => h rfl⟩

/-- CEX-L16 (picnickers with full information): one state, everyone knows the outcome fits, the wills
are meaningful and share a stance, and the contributions are separable: J1, J4, stance, concord
all hold and J3′ fails. Identical outcomes do not establish non-coincidence. -/
theorem picnic_full_information :
    let π : Bool → Unit → Unit := fun _ _ => ()
    KnownFit π (fun _ => P0) (fun _ => true) () ∧ AllMeaningful P0 ∧ Concord P0 ∧
      ¬ CrossResponsive gSep := by
  intro π
  have hc : Concord P0 := ⟨(jc_iff_exists _).2 ⟨true, fun _ => rfl⟩, false, fun _ h => by
    simp [P0] at h⟩
  refine ⟨fun i ω' _ => mem_iInter.2 fun _ => rfl, meaningful_of_concord hc, hc,
    not_cross_of_separable gSep_separable⟩

/-- CEX-L17 (responsive and realised, not known): the cross-responsive map; at state `true` the
outcome fits, but a blind party cannot rule out state `false`, where it does not. -/
theorem responsive_not_known :
    let P : Bool → Profile Bool Bool := fun ω _ => if ω then {true} else {false}
    let π : Bool → Bool → Unit := fun _ _ => ()
    CrossResponsive gResp ∧ Realised (P true) true ∧ ¬ KnownFit π P (fun _ => true) true := by
  intro P π
  refine ⟨gResp_cross, mem_iInter.2 fun _ => rfl, fun h => ?_⟩
  have h1 : Realised (P false) true := h true false rfl
  have : true ∈ ({false} : Set Bool) := mem_iInter.1 h1 true
  simp at this

end Realisation

/-! ## §7. Commitment over time and covenants

Free parameters: will trajectories `L : ι → ℕ → Set X`. Derived: commitment as non-narrowing (58,
05.DEF5), covenant = commitment of all with consistency at some time. -/

section Commitment

variable {ι X : Type*}

def Committed (L : ℕ → Set X) : Prop := ∀ t, L t ⊆ L (t + 1)

def Covenant (L : ι → ℕ → Set X) (s : ℕ) : Prop :=
  (∀ i, Committed (L i)) ∧ JointConsistent (fun i => L i s)

/-- 58.THM1 on sets: a covenant's consistency endures (composition of commitment and the root). -/
theorem covenant_endures {L : ι → ℕ → Set X} {s : ℕ} (h : Covenant L s) :
    ∀ t, s ≤ t → JointConsistent (fun i => L i t) := by
  intro t hst
  exact jc_mono (fun i => monotone_nat_of_le_succ (h.1 i) hst) h.2

/-- CEX-L18 (a consistent snapshot that breaks): consistent at time 0, not at time 1. -/
theorem snapshot_breaks :
    let L : Bool → ℕ → Set Bool := fun i t => if t = 0 then {true} else {i}
    JointConsistent (fun i => L i 0) ∧ ¬ JointConsistent (fun i => L i 1) := by
  intro L
  exact ⟨(jc_iff_exists _).2 ⟨true, fun _ => rfl⟩, not_jc_singletons⟩

/-- CEX-L19 (commitment without consistency): committed strangers with fixed disjoint wills. -/
theorem committed_not_jc :
    let L : Bool → ℕ → Set Bool := fun i _ => {i}
    (∀ i, Committed (L i)) ∧ ∀ t, ¬ JointConsistent (fun i => L i t) :=
  ⟨fun _ _ => le_rfl, fun _ => not_jc_singletons⟩

/-- THM-L6 (composition): commitment preserves joint consistency (`covenant_endures`) but not a
shared stance. Both parties will {0} at time 0 and widen to everything at time 1 without breach. -/
theorem committed_breaks_concord :
    let L : Bool → ℕ → Set (Fin 3) := fun _ t => if t = 0 then {0} else univ
    (∀ i, Committed (L i)) ∧ Concord (fun i => L i 0) ∧ JointConsistent (fun i => L i 1) ∧
      ¬ Concord (fun i => L i 1) := by
  intro L
  refine ⟨fun i t => ?_, ⟨(jc_iff_exists _).2 ⟨0, fun _ => rfl⟩, 1, fun _ h => ?_⟩, jc_univ,
    fun ⟨_, x, hx⟩ => hx true (by simp [L])⟩
  · by_cases ht : t = 0
    · subst ht; simp [L]
    · simp [L, ht]
  · simp [L] at h

end Commitment

/-! ## §8. Comparability (00.DEF1): a third verdict

Free parameters: each party's own outcome type, its will there, and an optional reading of that
type on a common matter `M`. This reinstates "incomparable" as a value. It does **not** settle who
fixes the matter or its grain (challenge F1, skipped by the user and left open). -/

section Comparability

structure HProfile (ι M : Type) where
  X : ι → Type
  will : ∀ i, Set (X i)
  read : ∀ i, Option (X i → M)

variable {ι M : Type}

def Comparable (H : HProfile ι M) : Prop := ∃ r : ∀ i, H.X i → M, ∀ i, H.read i = some (r i)

def AgreeOn (H : HProfile ι M) : Prop :=
  ∃ r : ∀ i, H.X i → M, (∀ i, H.read i = some (r i)) ∧ JointConsistent (fun i => r i '' H.will i)

def DisagreeOn (H : HProfile ι M) : Prop :=
  ∃ r : ∀ i, H.X i → M, (∀ i, H.read i = some (r i)) ∧ ¬ JointConsistent (fun i => r i '' H.will i)

theorem read_unique {H : HProfile ι M} {r r' : ∀ i, H.X i → M}
    (h : ∀ i, H.read i = some (r i)) (h' : ∀ i, H.read i = some (r' i)) : r = r' :=
  funext fun i => Option.some_injective _ ((h i).symm.trans (h' i))

/-- THM-L5 (trichotomy): exactly one of agree, disagree, incomparable. -/
theorem trichotomy (H : HProfile ι M) :
    (AgreeOn H ∨ DisagreeOn H ∨ ¬ Comparable H) ∧ ¬ (AgreeOn H ∧ DisagreeOn H) ∧
      ¬ (AgreeOn H ∧ ¬ Comparable H) ∧ ¬ (DisagreeOn H ∧ ¬ Comparable H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hc : Comparable H
    · obtain ⟨r, hr⟩ := hc
      by_cases hj : JointConsistent (fun i => r i '' H.will i)
      · exact Or.inl ⟨r, hr, hj⟩
      · exact Or.inr (Or.inl ⟨r, hr, hj⟩)
    · exact Or.inr (Or.inr hc)
  · rintro ⟨⟨r, hr, hj⟩, ⟨r', hr', hj'⟩⟩
    rw [read_unique hr hr'] at hj
    exact hj' hj
  · rintro ⟨⟨r, hr, -⟩, hc⟩; exact hc ⟨r, hr⟩
  · rintro ⟨⟨r, hr, -⟩, hc⟩; exact hc ⟨r, hr⟩

/-- A homogeneous profile, read by the identity. -/
def ofProfile {X : Type} (P : Profile ι X) : HProfile ι X := ⟨fun _ => X, P, fun _ => some id⟩

/-- The root is the comparable case of the three-valued verdict. -/
theorem agreeOn_ofProfile {X : Type} (P : Profile ι X) : AgreeOn (ofProfile P) ↔ JointConsistent P := by
  constructor
  · rintro ⟨r, hr, hj⟩
    have : r = fun _ => id := read_unique hr (fun _ => rfl)
    subst this
    simpa [ofProfile] using hj
  · intro h
    exact ⟨fun _ => id, fun _ => rfl, by simpa [ofProfile] using h⟩

/-- CEX-L20 (incomparable is not disagreement): two coherent, meaningful stances, one with no
reading on the matter. Not comparable, hence neither agree nor disagree. -/
theorem incomparable_coherent :
    let H : HProfile Bool Bool := ⟨fun _ => Bool, fun _ => {true}, fun i => if i then some id else none⟩
    (∀ i, (H.will i).Nonempty) ∧ ¬ Comparable H ∧ ¬ AgreeOn H ∧ ¬ DisagreeOn H := by
  intro H
  have hnc : ¬ Comparable H := fun ⟨r, hr⟩ => by
    have := hr false
    simp [H] at this
  exact ⟨fun _ => ⟨true, rfl⟩, hnc, fun ⟨r, hr, _⟩ => hnc ⟨r, hr⟩, fun ⟨r, hr, _⟩ => hnc ⟨r, hr⟩⟩

end Comparability

/-! ## §9. Bridges to existing forms -/

section Bridges

/-- 11/54's K1 (fit of the actual outcome) gives the root for the two wills. -/
theorem k1_jc (P : Levels.Pair) (h : Levels.K1 P) :
    JointConsistent (fun b : Bool => {x | (if b then P.LA else P.LB) x = true}) :=
  (jc_iff_exists _).2 ⟨P.x, fun b => by cases b <;> simp [h.1, h.2]⟩

/-- 54.THM2's model with only K2 off and K3–K5 on: commitment, help, regard and relationship do
not give fit, hence not the root at the actual outcome. -/
theorem levels_without_fit :
    ¬ Levels.K1 (Levels.model false false true true true true true true) ∧
      Levels.K3a (Levels.model false false true true true true true true) ∧
      Levels.K4b (Levels.model false false true true true true true true) ∧
      Levels.K5 (Levels.model false false true true true true true true) := by
  decide

/-- Agr_that (P5) does not give the root, and the root does not give Agr_that on a proposition that
excludes something. -/
theorem agreeThat_vs_jc :
    (fp {0} {1} true ⊆ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∧
        fp {0} {1} false ⊆ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∧
        ¬ JointConsistent (fp {0} {1})) ∧
      (JointConsistent (fp {0, 1} {0, 2}) ∧
        ¬ ∃ φ : Set (Fin 3), φ ≠ univ ∧ ∀ i, fp {0, 1} {0, 2} i ⊆ φ) := by
  refine ⟨⟨?_, ?_, aligned_not_jc.2⟩, compatible_not_aligned.1, ?_⟩
  · intro x hx; simp [fp] at hx; simp [hx]
  · intro x hx; simp [fp] at hx; simp [hx]
  · rw [← shared_iff_agreeThat]; exact compatible_not_aligned.2.2

end Bridges

end Agree.AgreementLayers
