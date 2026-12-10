/-
Stage 87. Shared act types (14.OPEN2), directedness (26.OPEN1), entitlement without promise (67.OPEN2).
-/
import Mathlib
import Agree.WillShape
import Agree.Obligation

namespace Agree.Directed

open Set

/-! ## A. Cross-agent identification of act types -/

section ActTypes

variable {Ω S T : Type*}

/-- Under a cross-agent identification `f` (i's type ↦ j's type), i and j do the same act at ω. -/
def SameAt (f : S → T) (s : Ω → S) (t : Ω → T) (ω : Ω) : Prop := f (s ω) = t ω

/-- 01.DEF4 for two agents, relative to an identification. -/
def RobustSame (f : S → T) (s : Ω → S) (t : Ω → T) : Prop := ∀ ω, SameAt f s t ω

/-- 01.DEF6: equal kernels. Uses only each agent's own types. -/
def Codetermined (s : Ω → S) (t : Ω → T) : Prop := ∀ ω ω', (s ω = s ω' ↔ t ω = t ω')

/-- Padoa pair: the same scenarios, the same response functions (so the same within-agent types
and kernels); only the cross-agent identification differs, and "the same act" flips from never to
always. -/
theorem identification_padoa :
    (∀ ω : Bool, ¬ SameAt (id : Bool → Bool) id not ω) ∧
      RobustSame (not : Bool → Bool) id not ∧ Codetermined (id : Bool → Bool) not := by
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω ω' => ?_⟩
  · cases ω <;> simp [SameAt]
  · cases ω <;> simp [SameAt]
  · cases ω <;> cases ω' <;> simp

/-- Sameness up to some faithful (injective on what occurs) identification is exactly
co-determination. Without a fixed identification, 01's sameness collapses to 01.DEF6. -/
theorem same_up_to_identification_iff [Nonempty T] (s : Ω → S) (t : Ω → T) :
    (∃ f : S → T, InjOn f (range s) ∧ RobustSame f s t) ↔ Codetermined s t := by
  classical
  constructor
  · rintro ⟨f, hinj, hf⟩ ω ω'
    constructor
    · intro h
      rw [← hf ω, ← hf ω', h]
    · intro h
      apply hinj (mem_range_self ω) (mem_range_self ω')
      rw [hf ω, hf ω', h]
  · intro hc
    let f : S → T := fun x => if h : ∃ ω, s ω = x then t h.choose else Classical.arbitrary T
    have hf : ∀ ω, f (s ω) = t ω := by
      intro ω
      have h : ∃ ω', s ω' = s ω := ⟨ω, rfl⟩
      show (if h : ∃ ω', s ω' = s ω then t h.choose else Classical.arbitrary T) = t ω
      split_ifs
      exact (hc _ _).1 h.choose_spec
    refine ⟨f, ?_, hf⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [hf a, hf b] at h
    exact (hc a b).2 h

/-- With free (non-faithful) aspect maps, sameness is vacuous. -/
theorem aspect_sameness_trivial (s : Ω → S) (t : Ω → T) :
    ∃ (π₁ : S → Unit) (π₂ : T → Unit), ∀ ω, π₁ (s ω) = π₂ (t ω) :=
  ⟨fun _ => (), fun _ => (), fun _ => rfl⟩

end ActTypes

section Invariance

variable {ι X Y : Type*}

/-- Overlap is invariant under any relabelling of the outcome space applied to every will,
in particular under independent relabelling of each agent's act types in a profile space. -/
theorem overlap_invariant (e : X ≃ Y) (P : ι → Set X) :
    (⋂ i, e '' P i).Nonempty ↔ (⋂ i, P i).Nonempty := by
  rw [← Set.image_iInter e.bijective]
  exact Set.image_nonempty

/-- Fit (J1) is invariant likewise. -/
theorem fit_invariant (e : X ≃ Y) (P : ι → Set X) (x : X) :
    e x ∈ (⋂ i, e '' P i) ↔ x ∈ ⋂ i, P i := by
  rw [← Set.image_iInter e.bijective]
  exact e.injective.mem_set_image

/-- The negation as an equivalence of `Bool`. -/
def notEquiv : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- Relabelling only j's types (product of independent relabellings). -/
def relabelJ : Bool × Bool ≃ Bool × Bool := Equiv.prodCongr (Equiv.refl Bool) notEquiv

/-- The will "we do the same act" is not a property of the will as a set: an independent
relabelling of j's types sends the diagonal to the anti-diagonal, while overlap is preserved. -/
theorem matching_not_invariant :
    relabelJ '' {p : Bool × Bool | p.1 = p.2} = {p | p.1 ≠ p.2} := by
  ext ⟨a, b⟩
  rw [Equiv.image_eq_preimage_symm]
  cases a <;> cases b <;> simp [relabelJ, notEquiv, Equiv.prodCongr]

end Invariance

/-! ## B, C. Directedness under T_S and T_N -/

/-- One obliged party `i`. Fields beyond 67's `NormModel`: `addr` (addressee of the committing
act, 60.DEF2; `none` for an undirected resolution), `dirN` (direction of an independent obligation,
T_N only), `ben` (beneficiaries of a content), `observers` (who saw the committing act), `will`
(other parties' wills). -/
structure DirModel (Ag H : Type*) where
  acts : Set (Set H)
  promised : Prop
  content : Set H
  addr : Option Ag
  indep : Set (Set H)
  dirN : Set H → Option Ag
  ben : Set H → Set Ag
  observers : Set Ag
  will : Ag → Set H

variable {Ag H : Type*}

def toNorm (M : DirModel Ag H) : Obligation.NormModel H := ⟨M.acts, M.promised, M.content, M.indep⟩

/-- Undirected obligations (67). -/
def obl (M : DirModel Ag H) : Set (Set H) := Obligation.obl (toNorm M)

def TS (M : DirModel Ag H) : Prop := M.indep = ∅

/-- Owed from a committing act: to its addressee (60.DEF1 entitlement under T_S). -/
def OwedC (M : DirModel Ag H) (j : Ag) (φ : Set H) : Prop :=
  M.promised ∧ φ = M.content ∧ M.addr = some j

/-- Owed from an independent obligation (T_N): to its direction. -/
def OwedI (M : DirModel Ag H) (j : Ag) (φ : Set H) : Prop := φ ∈ M.indep ∧ M.dirN φ = some j

/-- Directed obligation; on the correlative reading, j's entitlement against i. -/
def Owed (M : DirModel Ag H) (j : Ag) (φ : Set H) : Prop := OwedC M j φ ∨ OwedI M j φ

/-- Half of correlativity, for both readings: what is owed is an obligation. Immediate. -/
theorem owed_is_obligation (M : DirModel Ag H) (j : Ag) (φ : Set H) (h : Owed M j φ) :
    φ ∈ obl M := by
  rcases h with ⟨hp, he, _⟩ | ⟨hi, _⟩
  · exact Or.inl ⟨hp, he⟩
  · exact Or.inr hi

/-- Under T_S, directed obligation = obligation + addressee of the committing act. Immediate. -/
theorem ts_owed_iff (M : DirModel Ag H) (hT : TS M) (j : Ag) (φ : Set H) :
    Owed M j φ ↔ φ ∈ obl M ∧ M.addr = some j := by
  constructor
  · intro h
    refine ⟨owed_is_obligation M j φ h, ?_⟩
    rcases h with ⟨_, _, ha⟩ | ⟨hi, _⟩
    · exact ha
    · rw [TS] at hT
      rw [hT] at hi
      exact absurd hi (Set.notMem_empty _)
  · rintro ⟨hφ | hφ, ha⟩
    · exact Or.inl ⟨hφ.1, hφ.2, ha⟩
    · change φ ∈ M.indep at hφ
      rw [TS] at hT
      rw [hT] at hφ
      exact absurd hφ (Set.notMem_empty _)

/-- Under T_S nothing is owed without a committing act. Immediate. -/
theorem ts_owed_needs_promise (M : DirModel Ag H) (hT : TS M) (j : Ag) (φ : Set H)
    (h : Owed M j φ) : M.promised := by
  rcases h with ⟨hp, _⟩ | ⟨hi, _⟩
  · exact hp
  · rw [TS] at hT
    rw [hT] at hi
    exact absurd hi (Set.notMem_empty _)

/-- Agents: `true` = j, `false` = k. -/
def common (a : Option Bool) : DirModel Bool Bool :=
  ⟨{{true}, {false}}, True, {true}, a, ∅, fun _ => none, fun _ => {true}, Set.univ,
    fun _ => {true}⟩

/-- T_S Padoa (third-party beneficiary): the two models agree on acts, the committing act, its
content, (empty) independent obligations, beneficiaries, observers and wills; they differ only in
the addressee, and so in to whom the obligation is owed. In the first it is owed to k while j is
the sole beneficiary. A non-directed resolution (`none`) binds and is owed to no one. -/
theorem ts_direction_padoa :
    let A := common (some false)
    let B := common (some true)
    let C := common none
    A.acts = B.acts ∧ (A.promised ↔ B.promised) ∧ A.content = B.content ∧ A.indep = B.indep ∧
      A.ben = B.ben ∧ A.observers = B.observers ∧ A.will = B.will ∧ TS A ∧ TS B ∧
      Owed A false {true} ∧ ¬ Owed A true {true} ∧ A.ben {true} = {true} ∧
      Owed B true {true} ∧ ¬ Owed B false {true} ∧
      TS C ∧ ({true} : Set Bool) ∈ obl C ∧ ∀ j, ¬ Owed C j {true} := by
  refine ⟨rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨trivial, rfl, rfl⟩, ?_, rfl,
    Or.inl ⟨trivial, rfl, rfl⟩, ?_, rfl, Or.inl ⟨trivial, rfl⟩, ?_⟩
  · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
    · simp [common] at h
    · exact h
  · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
    · simp [common] at h
    · exact h
  · rintro j (⟨_, _, h⟩ | ⟨h, _⟩)
    · simp [common] at h
    · exact h

/-- No rule from beneficiaries yields the addressee under T_S. -/
theorem no_benefit_rule_ts :
    ¬ ∃ r : Set Bool → Option Bool, ∀ M : DirModel Bool Bool, TS M → M.promised →
      M.addr = r (M.ben M.content) := by
  rintro ⟨r, hr⟩
  have h1 := hr (common (some false)) rfl trivial
  have h2 := hr (common (some true)) rfl trivial
  simp only [common] at h1 h2
  rw [← h1] at h2
  simp at h2

/-- T_N models: no committing act, one independent obligation ψ = {true} with sole beneficiary j;
they differ only in its direction. -/
def tn (d : Option Bool) : DirModel Bool Bool :=
  ⟨{{true}, {false}}, False, ∅, none, {{true}}, fun _ => d, fun _ => {true}, Set.univ,
    fun _ => {true}⟩

/-- T_N Padoa: the same undirected obligation, beneficiary, acts, promise, observers and wills;
in one it is owed to j (entitlement without promise), in the other to no one, in a third to k
(owed to a non-beneficiary). So direction is not definable from undirected obligation plus
beneficiary under T_N. -/
theorem tn_direction_padoa :
    let A := tn (some true)
    let B := tn none
    let C := tn (some false)
    A.acts = B.acts ∧ (A.promised ↔ B.promised) ∧ A.content = B.content ∧ A.indep = B.indep ∧
      A.ben = B.ben ∧ A.observers = B.observers ∧ A.will = B.will ∧ obl A = obl B ∧
      ¬ A.promised ∧ Owed A true {true} ∧ ({true} : Set Bool) ∈ obl B ∧
      (∀ j, ¬ Owed B j {true}) ∧ Owed C false {true} ∧ C.ben {true} = {true} := by
  refine ⟨rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Or.inr ⟨rfl, rfl⟩,
    Or.inr rfl, ?_, Or.inr ⟨rfl, rfl⟩, rfl⟩
  rintro j (⟨h, _⟩ | ⟨_, h⟩)
  · exact h
  · simp [tn] at h

theorem no_benefit_rule_tn :
    ¬ ∃ r : Set (Set Bool) → (Set Bool → Set Bool) → Set Bool → Option Bool,
      ∀ M : DirModel Bool Bool, ∀ ψ ∈ M.indep, M.dirN ψ = r M.indep M.ben ψ := by
  rintro ⟨r, hr⟩
  have h1 := hr (tn (some true)) {true} rfl
  have h2 := hr (tn none) {true} rfl
  simp only [tn] at h1 h2
  rw [← h1] at h2
  simp at h2

/-- A separate entitlement component. -/
structure EntModel (Ag H : Type*) extends DirModel Ag H where
  ent : Ag → Set (Set H)

/-- Hohfeld correlativity: entitlement is exactly directed obligation. -/
def Correlative (E : EntModel Ag H) : Prop := ∀ j φ, φ ∈ E.ent j ↔ Owed E.toDirModel j φ

/-- If entitlement is a free component, it is a further one: same directed obligations,
different entitlements, one correlative and one with an entitlement matching no obligation.
By construction. -/
theorem ent_further_padoa :
    ∃ E₁ E₂ : EntModel Bool Bool, E₁.toDirModel = E₂.toDirModel ∧ Correlative E₁ ∧
      ¬ Correlative E₂ ∧ ∃ j φ, φ ∈ E₂.ent j ∧ φ ∉ obl E₂.toDirModel := by
  refine ⟨⟨tn (some true), fun j => if j then {{true}} else ∅⟩,
    ⟨tn (some true), fun _ => ({{false}} : Set (Set Bool))⟩, rfl, ?_, ?_, true, {false},
    Set.mem_singleton _, ?_⟩
  · intro j φ
    constructor
    · intro h
      cases j
      · simp at h
      · simp at h
        subst h
        exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨h, _⟩ | ⟨hi, hd⟩)
      · exact absurd h id
      · simp only [tn] at hi hd
        simp at hd
        subst hd
        simpa using hi
  · intro h
    have := ((h true {false}).1 rfl)
    have h' := owed_is_obligation _ _ _ this
    rcases h' with ⟨hf, _⟩ | hi
    · exact hf
    · simp [toNorm, tn] at hi
  · rintro (⟨hf, _⟩ | hi)
    · exact hf
    · simp [toNorm, tn] at hi

/-- The priority reading of 67 breaks correlativity unless obligation is revised too: in 67's
witness the promised content is an obligation, yet the promise is invalid, so j is not entitled. -/
theorem priority_gap :
    ∃ M : Obligation.NormModel Bool, M.content ∈ Obligation.obl M ∧ M.promised ∧
      ¬ Obligation.Valid M := by
  refine ⟨⟨{{true}, {false}}, True, {true}, {{false}}⟩, Or.inl ⟨trivial, rfl⟩, trivial, ?_⟩
  rintro ⟨_, a, ha, hc, hall⟩
  have hf := hall {false} (Set.mem_singleton _)
  rcases ha with rfl | rfl
  · exact absurd (hf rfl) (by simp)
  · exact absurd (hc rfl) (by simp)

end Agree.Directed
