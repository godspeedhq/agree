/-
Stage 95. WillOrders: (A) graded wills (degrees of acceptance, A7); (B) commitment as a second-order will.
For the consolidation challenge, findings 4 and 5.
-/
import Agree.Profiles
import Agree.WillShape
import Agree.Primitives
import Agree.Restraint
import Agree.Commitment

namespace Agree.WillOrders

open Agree Agree.WillShape

/-! ## A. Graded wills -/

section Graded

variable {X D : Type*} [LinearOrder D]

/-- A graded will: a degree of acceptance for each outcome. Same type as an evaluation. -/
abbrev GradedWill (X D : Type*) := X → D

/-- The cut at degree `d`: outcomes accepted to degree at least `d`. -/
def cut (g : GradedWill X D) (d : D) : Set X := {x | d ≤ g x}

theorem cut_antitone (g : GradedWill X D) {d e : D} (h : d ≤ e) : cut g e ⊆ cut g d :=
  fun _ hx => le_trans h hx

/-- A graded will is recovered from its cuts (20.THM4 again). -/
theorem cut_injective {g h : GradedWill X D} (hc : ∀ d, cut g d = cut h d) : g = h := by
  funext x
  have h1 : x ∈ cut h (g x) := hc (g x) ▸ (le_refl (g x) : g x ≤ g x)
  have h2 : x ∈ cut g (h x) := (hc (h x)).symm ▸ (le_refl (h x) : h x ≤ h x)
  exact le_antisymm h1 h2

/-- Graph enrichment with the degree as the condition coordinate (82.DEF1 with `C = D`). -/
def hyp (g : GradedWill X D) : Set (D × X) := graphOf (fun d => cut g d)

theorem mem_hyp (g : GradedWill X D) (d : D) (x : X) : (d, x) ∈ hyp g ↔ d ≤ g x := Iff.rfl

theorem hyp_injective : Function.Injective (hyp (X := X) (D := D)) := by
  intro g h e
  apply cut_injective
  intro d
  ext x
  exact Set.ext_iff.1 e (d, x)

/-- The image of `hyp`: sets over `D × X` whose fibre over each outcome is a principal down-set. -/
theorem hyp_range_iff (G : Set (D × X)) :
    (∃ g, hyp g = G) ↔ ∀ x, ∃ m : D, ∀ d, (d, x) ∈ G ↔ d ≤ m := by
  constructor
  · rintro ⟨g, rfl⟩ x
    exact ⟨g x, fun d => Iff.rfl⟩
  · intro h
    choose m hm using h
    exact ⟨m, by ext ⟨d, x⟩; exact (hm x d).symm⟩

/-- Agreement to degree `d`: some outcome every party accepts to degree at least `d`. -/
def AgreeDeg {ι : Type*} (d : D) (P : ι → GradedWill X D) : Prop :=
  AgreeAt d (fun i => fun e => cut (P i) e)

theorem agreeDeg_iff {ι : Type*} (d : D) (P : ι → GradedWill X D) :
    AgreeDeg d P ↔ ∃ x, ∀ i, d ≤ P i x := by
  simp [AgreeDeg, AgreeAt, cut, Set.Nonempty]

theorem agreeDeg_antitone {ι : Type*} (P : ι → GradedWill X D) {d e : D} (h : d ≤ e)
    (he : AgreeDeg e P) : AgreeDeg d P := by
  obtain ⟨x, hx⟩ := (agreeDeg_iff e P).1 he
  exact (agreeDeg_iff d P).2 ⟨x, fun i => le_trans h (hx i)⟩

/-- Each degree gives an overlap notion under a uniform encoding (the cut at `d`). Immediate. -/
theorem agreeDeg_iff_overlap {ι : Type*} (d : D) (P : ι → GradedWill X D) :
    AgreeDeg d P ↔ OverlapAgr (fun g : GradedWill X D => cut g d) P := Iff.rfl

/-- Maximin: with finitely many parties, agreement to degree `d` is "the best worst degree
reaches `d`". -/
theorem agreeDeg_iff_maximin {ι : Type*} [Fintype ι] [Nonempty ι] (d : D)
    (P : ι → GradedWill X D) :
    AgreeDeg d P ↔ ∃ x, d ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => P i x) := by
  rw [agreeDeg_iff]
  simp [Finset.le_inf'_iff]

/-- The common graded set (graph-wise intersection) has, at each degree, the overlap of the cuts. -/
theorem mem_common_hyp {ι : Type*} (P : ι → GradedWill X D) (d : D) (x : X) :
    (d, x) ∈ agreementSet (fun i => hyp (P i)) ↔ ∀ i, d ≤ P i x := by
  simp [agreementSet, mem_hyp]

/-- Every threshold notion factors through the common graded set. -/
theorem agreeDeg_of_common {ι : Type*} (P Q : ι → GradedWill X D)
    (h : agreementSet (fun i => hyp (P i)) = agreementSet (fun i => hyp (Q i))) (d : D) :
    AgreeDeg d P ↔ AgreeDeg d Q := by
  rw [agreeDeg_iff, agreeDeg_iff]
  simp only [← mem_common_hyp, h]

/-- "Lift": some outcome all accept to degree at least 1 and some party to degree at least 2
(agreement at the common level, with someone above it). -/
def Lift {ι : Type} (P : ι → GradedWill Bool ℕ) : Prop :=
  ∃ x, (∀ i, 1 ≤ P i x) ∧ ∃ i, 2 ≤ P i x

def PA : Bool → GradedWill Bool ℕ := fun i x => if i && x then 2 else 1
def PB : Bool → GradedWill Bool ℕ := fun _ _ => 1

theorem common_PA_PB : agreementSet (fun i => hyp (PA i)) = agreementSet (fun i => hyp (PB i)) := by
  ext ⟨d, x⟩
  rw [mem_common_hyp, mem_common_hyp]
  constructor
  · intro h i
    have := h false
    simpa [PA, PB] using this
  · intro h i
    have h1 : d ≤ 1 := by simpa [PB] using h false
    cases i <;> cases x <;> simp [PA] <;> omega

theorem lift_PA : Lift PA := ⟨true, fun i => by cases i <;> simp [PA], true, by simp [PA]⟩

theorem not_lift_PB : ¬ Lift PB := by
  rintro ⟨x, _, i, h⟩
  simp [PB] at h

/-- Padoa pair: same common graded set (hence same agreement at every degree), different Lift.
So Lift is not a function of the common graded set, nor of the threshold pattern. -/
theorem lift_not_from_common :
    ¬ ∃ F : Set (ℕ × Bool) → Prop,
      ∀ P : Bool → GradedWill Bool ℕ, Lift P ↔ F (agreementSet (fun i => hyp (P i))) := by
  rintro ⟨F, hF⟩
  have h1 := (hF PA).1 lift_PA
  rw [common_PA_PB] at h1
  exact not_lift_PB ((hF PB).2 h1)

/-- Lift is not hereditary, so it is overlap under no uniform encoding (82.THM3). -/
theorem lift_not_overlap :
    ¬ ∃ (Y : Type) (e : GradedWill Bool ℕ → Set Y),
      (OverlapAgr e PA ↔ Lift PA) ∧ (OverlapAgr e (fun _ : Unit => PA false) ↔
        Lift (fun _ : Unit => PA false)) := by
  refine not_overlap_of_not_hereditary (S := GradedWill Bool ℕ) (fun P => Lift P) PA
    (fun _ : Unit => PA false) ?_ lift_PA ?_
  · rintro _ ⟨_, rfl⟩; exact ⟨false, rfl⟩
  · rintro ⟨x, _, _, h⟩
    simp [PA] at h

/-- Agreement to a degree needs a scale common to the parties: two profiles with the same
per-party orderings of outcomes differ on agreement to degree 2. -/
def S1 : Bool → GradedWill Bool ℕ := fun _ x => if x then 2 else 1
def S2 : Bool → GradedWill Bool ℕ := fun i x => if i then (if x then 2 else 1) else (if x then 1 else 0)

theorem degree_needs_common_scale :
    (∀ i x y, S1 i x ≤ S1 i y ↔ S2 i x ≤ S2 i y) ∧ AgreeDeg 2 S1 ∧ ¬ AgreeDeg 2 S2 := by
  refine ⟨?_, (agreeDeg_iff _ _).2 ⟨true, fun i => by simp [S1]⟩, ?_⟩
  · intro i x y
    cases i <;> cases x <;> cases y <;> simp [S1, S2]
  · rw [agreeDeg_iff]
    rintro ⟨x, hx⟩
    have := hx false
    cases x <;> simp [S2] at this

/-- Graded restraint (20.THM1 for degrees): if `b` is valued at least as highly as `a` but willed
to a strictly lower degree, the graded will is no monotone function of the evaluation. -/
theorem graded_restraint_not_monotone {α : Type*} [Preorder α] (u : X → α) (g : GradedWill X D)
    {a b : X} (hab : u a ≤ u b) (hg : g b < g a) :
    ¬ ∃ f : α → D, Monotone f ∧ g = f ∘ u := by
  rintro ⟨f, hf, rfl⟩
  exact absurd (hf hab) (not_le.2 hg)

/-- The graded will is still not definable from the evaluation (25.THM1 with degrees). -/
theorem graded_will_not_from_evaluation :
    ¬ ∃ F : (Bool → ℕ) → GradedWill Bool ℕ, ∀ m : (Bool → ℕ) × GradedWill Bool ℕ, m.2 = F m.1 := by
  rintro ⟨F, hF⟩
  have h := (hF (fun _ => 0, fun _ => 0)).trans (hF (fun _ => 0, fun _ => 1)).symm
  have := congrFun h true
  simp at this

/-- Ordinal grading commutes with intersection cut by cut (the min-join of 28 at each degree). -/
theorem cut_min (g h : GradedWill X D) (d : D) :
    cut (fun x => min (g x) (h x)) d = cut g d ∩ cut h d := by
  ext x; simp [cut]

/-- Max-projection commutes with cuts: the cut of a projection is the image of the cut. -/
theorem cut_proj {Y : Type*} (p : X → Y) (g : GradedWill X D) (d : D) :
    {y | ∃ x, p x = y ∧ d ≤ g x} = p '' cut g d := by
  ext y; simp [cut, and_comm]

end Graded

/-! ## B. Commitment as a second-order will -/

section SecondOrder

variable {X : Type*}

/-- A second-order will about one's own will: a set of admissible first-order wills. -/
abbrev Will2 (X : Type*) := Set (Set X)

/-- "My will stays within φ" (60.DEF1, committed). -/
def within (φ : Set X) : Will2 X := {L | L ⊆ φ}

/-- "My will keeps L open" (58, non-narrowing from L). -/
def keepOpen (L : Set X) : Will2 X := {L' | L ⊆ L'}

/-- 60.DEF1 is membership in a second-order will. Immediate. -/
theorem committed_iff (L φ : Set X) : L ∈ within φ ↔ L ⊆ φ := Iff.rfl

/-- 58 non-narrowing is faithfulness to the second-order will `keepOpen` re-issued at each time.
Immediate. -/
theorem nonNarrowing_iff_second {α : Type*} (L : ℕ → Finset α) :
    Commitment.NonNarrowing L ↔ ∀ t, L (t + 1) ∈ {L' : Finset α | L t ⊆ L'} := Iff.rfl

/-- A second-order will is of the form `within φ` iff it is down-closed and contains its union. -/
theorem eq_within_iff (K : Will2 X) :
    (∃ φ, K = within φ) ↔ (∀ A ∈ K, ∀ B ⊆ A, B ∈ K) ∧ ⋃₀ K ∈ K := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨fun A hA B hB => subset_trans hB hA, ?_⟩
    exact Set.sUnion_subset fun A hA => hA
  · rintro ⟨hd, hu⟩
    refine ⟨⋃₀ K, ?_⟩
    ext L
    exact ⟨fun hL => Set.subset_sUnion_of_mem hL, fun hL => hd _ hu L hL⟩

/-- A second-order will is of the form `keepOpen L` iff it is up-closed and contains its
intersection. -/
theorem eq_keepOpen_iff (K : Will2 X) :
    (∃ L, K = keepOpen L) ↔ (∀ A ∈ K, ∀ B, A ⊆ B → B ∈ K) ∧ ⋂₀ K ∈ K := by
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨fun A hA B hB => subset_trans hA hB, ?_⟩
    exact Set.subset_sInter fun A hA => hA
  · rintro ⟨hu, hi⟩
    refine ⟨⋂₀ K, ?_⟩
    ext L
    exact ⟨fun hL => Set.sInter_subset_of_mem hL, fun hL => hu _ hi L hL⟩

/-- 58.THM5's family for party 0, as a second-order will: "my will is {0,1} or {0,2}". -/
def famK : Will2 (Fin 3) := {L | L = {0, 1} ∨ L = {0, 2}}

/-- It is neither a "stay within" nor a "keep open" will: it cannot be stored as one first-order
set. -/
theorem famK_not_principal : (¬ ∃ φ, famK = within φ) ∧ ¬ ∃ L, famK = keepOpen L := by
  constructor
  · rintro ⟨φ, h⟩
    have : (∅ : Set (Fin 3)) ∈ famK := h ▸ (Set.empty_subset φ)
    rcases this with h0 | h0
    · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h0 ▸ (by simp)
      exact this
    · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h0 ▸ (by simp)
      exact this
  · rintro ⟨L, h⟩
    have : (Set.univ : Set (Fin 3)) ∈ famK := h ▸ (Set.subset_univ L)
    rcases this with h0 | h0
    · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h0 ▸ Set.mem_univ _
      simp at this
    · have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h0 ▸ Set.mem_univ _
      simp at this

/-- Synchronic level conflict: the first-order will lies outside one's own second-order will. -/
def LevelConflict (L : ℕ → Set X) (K : ℕ → Will2 X) (t : ℕ) : Prop := L t ∉ K t

/-- Diachronic violation: the next will lies outside the second-order will held now. -/
def Violation (L : ℕ → Set X) (K : ℕ → Will2 X) (t : ℕ) : Prop := L (t + 1) ∉ K t

/-- Conflict that resolves without violation (coming into line). By construction. -/
theorem conflict_without_violation :
    let L : ℕ → Set Bool := fun t => if t = 0 then Set.univ else {true}
    let K : ℕ → Will2 Bool := fun _ => within {true}
    LevelConflict L K 0 ∧ ¬ Violation L K 0 ∧ ¬ LevelConflict L K 1 := by
  intro L K
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : false ∈ ({true} : Set Bool) := h (Set.mem_univ false)
    simp at this
  · simp [Violation, L, K, within]
  · simp [LevelConflict, L, K, within]

/-- Violation with no conflict at any moment (the second-order will is revised in step). Whether
this is breach or legitimate revision is not fixed by (L, K): it needs a rule about revising K.
By construction. -/
theorem violation_without_conflict :
    let L : ℕ → Set Bool := fun t => if t = 0 then {true} else Set.univ
    let K : ℕ → Will2 Bool := fun t => if t = 0 then within {true} else within Set.univ
    Violation L K 0 ∧ ∀ t, ¬ LevelConflict L K t := by
  intro L K
  refine ⟨?_, ?_⟩
  · intro h
    have : false ∈ ({true} : Set Bool) := h (Set.mem_univ false)
    simp at this
  · intro t
    by_cases ht : t = 0
    · subst ht; simp [LevelConflict, L, K, within]
    · simp [LevelConflict, L, K, within, ht]

/-- The Cantor limit is about self-inclusion, not about others: no space carries, at its points,
every profile of wills over itself, for any nonempty set of holders (one holder = oneself). -/
theorem no_universal_profile_space {ι Ω : Type*} (i₀ : ι) (rec : Ω → ι → Set Ω) :
    ¬ Function.Surjective rec := by
  intro h
  apply Function.cantor_surjective (fun ω => rec ω i₀)
  intro S
  obtain ⟨ω, hω⟩ := h (fun _ => S)
  exact ⟨ω, congrFun hω i₀⟩

/-- Wills conditioned on others' first-order wills over a fixed X need no hierarchy: the
conditional will "I accept x iff you accept x" is a set over (others' will) × X (82 graph). -/
theorem conditioned_on_other_is_graph (x : X) :
    ∃ G : Set (Set X × X), ∀ M : Set X, (M, x) ∈ G ↔ x ∈ M :=
  ⟨graphOf (fun M : Set X => M), fun _ => Iff.rfl⟩

end SecondOrder

end Agree.WillOrders
