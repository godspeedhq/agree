/-
Stage 58: commitment over time (05.DEF5–6, 06.CEX3, 07.THM3, 13.THM3, 14.DEF9).

Wills change over discrete time t : ℕ. Agreement of wills at a time is a common admissible outcome
(09.DEF1). A will trajectory is *non-narrowing* (05.DEF5, 11.DEF1 K3a) if it never withdraws what it
has admitted. All notions here are structural; nothing says whether breaking a commitment is wrong.
-/
import Mathlib
import Agree.Tree

namespace Agree.Commitment

variable {ι α : Type*}

/-- Agreement of wills (09.DEF1): some outcome every party admits. -/
def Agr (W : ι → Finset α) : Prop := ∃ x, ∀ i, x ∈ W i

instance [Fintype ι] [Fintype α] [DecidableEq α] (W : ι → Finset α) : Decidable (Agr W) := by
  unfold Agr; infer_instance

/-- Non-narrowing commitment (05.DEF5, K3a): what is admitted stays admitted. -/
def NonNarrowing (L : ℕ → Finset α) : Prop := ∀ t, L t ⊆ L (t + 1)

theorem nonNarrowing_mono {L : ℕ → Finset α} (h : NonNarrowing L) {s t : ℕ} (hst : s ≤ t) :
    L s ⊆ L t :=
  monotone_nat_of_le_succ h hst

/-- 58.THM1: if every party keeps a non-narrowing commitment, agreement once reached endures. -/
theorem covenant_endures (L : ι → ℕ → Finset α) (h : ∀ i, NonNarrowing (L i)) {s : ℕ}
    (ha : Agr fun i => L i s) : ∀ t, s ≤ t → Agr fun i => L i t := by
  intro t hst
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, fun i => nonNarrowing_mono (h i) hst (hx i)⟩

/-- 58.THM2 (13.THM3(b)): if agreement ends, some party narrowed its will at that step. Under
non-narrowing commitments, that party is in breach; if nobody narrowed, agreement could not end. -/
theorem end_needs_narrowing (L : ι → ℕ → Finset α) {t : ℕ} (ha : Agr fun i => L i t)
    (hn : ¬ Agr fun i => L i (t + 1)) : ∃ i, ¬ L i t ⊆ L i (t + 1) := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := ha
  exact hn ⟨x, fun i => h i (hx i)⟩

/-- 58.THM3 (05.THM2): delayed deference to `L` is safe for every evaluation of the deferrer
iff every possible next will of the leader contains `L` (commitment). -/
theorem deference_safe_iff (L : Finset α) (Next : Set (Finset α)) :
    (∀ u : α → ℕ, ∀ x ∈ L, (∀ y ∈ L, u y ≤ u x) → ∀ L' ∈ Next, x ∈ L') ↔
      ∀ L' ∈ Next, L ⊆ L' := by
  classical
  constructor
  · intro h L' hL' y hy
    refine h (fun z => if z = y then 1 else 0) y hy (fun z _ => ?_) L' hL'
    split_ifs <;> simp_all
  · intro h u x hx _ L' hL'
    exact h L' hL' hx

/-- 05.REM1: knowing the deferrer's evaluation, a weaker, tailored commitment suffices.
The leader may withdraw `false`; deference is safe for this deferrer, but not committed. -/
theorem tailored_safe :
    (∀ x ∈ (Finset.univ : Finset Bool), (∀ y ∈ (Finset.univ : Finset Bool),
        (fun b : Bool => if b then 1 else 0) y ≤ (fun b : Bool => if b then 1 else 0) x) →
        ∀ L' ∈ ({{true}} : Set (Finset Bool)), x ∈ L') ∧
      ¬ ∀ L' ∈ ({{true}} : Set (Finset Bool)), (Finset.univ : Finset Bool) ⊆ L' := by
  refine ⟨?_, ?_⟩
  · intro x _ hmax L' hL'
    rw [Set.mem_singleton_iff] at hL'
    subst hL'
    have := hmax true (Finset.mem_univ _)
    cases x <;> simp_all
  · intro h
    have := h {true} rfl
    exact absurd this (by decide)

/-! ### 06.CEX3 in time -/

/-- Strangers (06.CEX3 M6): agreement now, no commitment, disagreement later. -/
def strangers (i : Fin 2) (t : ℕ) : Finset Bool :=
  if t = 0 then Finset.univ else if i = 0 then {true} else {false}

theorem strangers_model :
    (Agr fun i => strangers i 0) ∧ ¬ (Agr fun i => strangers i 1) ∧
      ¬ NonNarrowing (strangers 0) := by
  refine ⟨by decide, by decide, fun h => absurd (h 0) (by decide)⟩

/-- Covenant without agreement in act (06.CEX3 M7): both keep non-narrowing commitments (wills
constant), each act lies within its own will, the wills agree, and the acts differ. -/
def openWill (_ : Fin 2) (_ : ℕ) : Finset Bool := Finset.univ
def act (i : Fin 2) (_ : ℕ) : Bool := i = 0

theorem covenant_without_act :
    (∀ i, NonNarrowing (openWill i)) ∧ (∀ i t, act i t ∈ openWill i t) ∧
      (∀ t, Agr fun i => openWill i t) ∧ ∀ t, act 0 t ≠ act 1 t := by
  refine ⟨fun _ _ => subset_refl _, fun _ _ => Finset.mem_univ _,
    fun _ => ⟨true, fun _ => Finset.mem_univ _⟩, fun _ => by simp [act]⟩

/-- Endurance without a non-narrowing commitment: both keep the point `true` (a commitment to the
agreed outcome, K3c-like) while withdrawing `false`. Agreement endures at every time. -/
def keepPoint (_ : Fin 2) (t : ℕ) : Finset Bool := if t = 0 then Finset.univ else {true}

theorem endures_without_nonNarrowing :
    (∀ t, Agr fun i => keepPoint i t) ∧ ¬ NonNarrowing (keepPoint 0) := by
  refine ⟨fun t => ⟨true, fun _ => ?_⟩, fun h => absurd (h 0) (by decide)⟩
  unfold keepPoint; split_ifs <;> simp

/-! ### Breach and restoration (07.THM3, 07.DEF3) -/

/-- No party has narrowed before time `t`: an unbroken record of non-narrowing. -/
def Unbroken (L : ι → ℕ → Finset α) (t : ℕ) : Prop := ∀ s < t, ∀ i, L i s ⊆ L i (s + 1)

/-- 58.THM4 (07.THM3): once the record is broken, it stays broken. -/
theorem record_stays_broken (L : ι → ℕ → Finset α) {t t' : ℕ} (hb : ¬ Unbroken L t)
    (htt : t ≤ t') : ¬ Unbroken L t' :=
  fun h => hb fun s hs => h s (lt_of_lt_of_le hs htt)

/-- A breach and restoration (07.DEF3): agreement at 0, ended at 1 by narrowing, re-entered at 2
by widening. Agreement is restored; the unbroken record is not. -/
def breakAndMend (i : Fin 2) (t : ℕ) : Finset Bool :=
  if t = 1 then (if i = 0 then {true} else {false}) else Finset.univ

theorem restored_but_record_broken :
    (Agr fun i => breakAndMend i 0) ∧ ¬ (Agr fun i => breakAndMend i 1) ∧
      (Agr fun i => breakAndMend i 2) ∧ ∀ t, 2 ≤ t → ¬ Unbroken breakAndMend t := by
  refine ⟨by decide, by decide, by decide, fun t ht => record_stays_broken _ ?_ ht⟩
  intro h
  exact absurd (h 0 (by decide) 0) (by decide)

/-! ### Endurance without a common anchor -/

/-- Each party's possible wills, at any time. -/
def fam : Fin 2 → Finset (Finset (Fin 3))
  | 0 => {{0, 1}, {0, 2}}
  | 1 => {{0, 1}, {1, 2}}

/-- 58.THM5: every will one party may hold meets every will the other may hold, so agreement
endures however each moves within its family, and without coordination. Yet no outcome lies in
every possible will: there is no fixed anchor. -/
theorem cross_no_anchor :
    (∀ A ∈ fam 0, ∀ B ∈ fam 1, A ∩ B ≠ ∅) ∧ ¬ ∃ x, ∀ i, ∀ A ∈ fam i, x ∈ A := by
  decide

theorem endures_without_anchor (L : Fin 2 → ℕ → Finset (Fin 3)) (h : ∀ i t, L i t ∈ fam i) :
    ∀ t, Agr fun i => L i t := by
  intro t
  have hne : L 0 t ∩ L 1 t ≠ ∅ := cross_no_anchor.1 _ (h 0 t) _ (h 1 t)
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
  rw [Finset.mem_inter] at hx
  exact ⟨x, fun i => by fin_cases i <;> simp [hx.1, hx.2]⟩



/-! ### Time without a first moment (59.ARG on John 17:5, 17:24) -/

/-- 59.THM1: 58.THM1 needs no first moment. Over any ordered time (e.g. the integers), if every
party's will is non-narrowing (monotone), agreement at `s` gives agreement at every later time. -/
theorem covenant_endures_order {T : Type*} [Preorder T] (L : ι → T → Finset α)
    (h : ∀ i, Monotone (L i)) {s : T} (ha : Agr fun i => L i s) :
    ∀ t, s ≤ t → Agr fun i => L i t := by
  intro t hst
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, fun i => h i hst (hx i)⟩

/-- 59.THM2: on integer time, an agreement can hold at every moment with no moment at which it
begins: every moment at which it holds has an earlier one at which it already held. -/
theorem agreement_without_beginning :
    ∃ L : Fin 2 → ℤ → Finset Bool, (∀ i, Monotone (L i)) ∧
      ∀ t, (Agr fun i => L i t) ∧ (Agr fun i => L i (t - 1)) :=
  ⟨fun _ _ => {true}, fun _ _ _ _ => le_rfl,
    fun _ => ⟨⟨true, fun _ => Finset.mem_singleton_self _⟩,
      ⟨true, fun _ => Finset.mem_singleton_self _⟩⟩⟩

/-! ### Commitment in the branching tree (58.OPEN1, 14.DEF9) -/

section InTree

open Agree.DTree

universe u

variable {N : Type u}

/-- 14.DEF9: a history is faithful to `i`'s strategy if, at every node it passes, it lies in the
cell the strategy prescribes for `i`. Nothing is required of the others. -/
def Faithful (i : N) : (t : DTree N) → Strat i t → Hist t → Prop
  | .leaf, _, _ => True
  | .node _ _ c next, σ, ⟨s, h⟩ => c i s = σ.1 ∧ Faithful i (next s) (σ.2 s) h

/-- 58.THM6: being faithful to each agent's strategy separately is the same as realising the
profile. Faithfulness composes. -/
theorem realises_iff_faithful :
    ∀ (t : DTree N) (σ : ∀ i, Strat i t) (h : Hist t), Realises t σ h ↔ ∀ i, Faithful i t (σ i) h
  | .leaf, _, _ => by simp [Realises, Faithful]
  | .node _ _ _ next, σ, ⟨s, h⟩ => by
      simp only [Realises, Faithful, realises_iff_faithful (next s)]
      exact ⟨fun ⟨a, b⟩ i => ⟨a i, b i⟩, fun H => ⟨fun i => (H i).1, fun i => (H i).2⟩⟩

/-- Commitments (sets of strategies, one set per agent) can be kept together: some history is
faithful, for every agent, to some strategy within that agent's commitment. -/
def JointlyKeepable (t : DTree N) (K : ∀ i, Set (Strat i t)) : Prop :=
  ∃ h : Hist t, ∀ i, ∃ σ ∈ K i, Faithful i t σ h

/-- 58.THM7: every combination of non-empty commitments can be kept together iff every profile
of strategies is realised. So (32.THM1–2) iff the tree is viable, and with no nature iff IA holds
at every node. -/
theorem keepable_iff_allRealisable (t : DTree N) :
    (∀ K : ∀ i, Set (Strat i t), (∀ i, (K i).Nonempty) → JointlyKeepable t K) ↔
      AllRealisable t := by
  constructor
  · intro hK σ
    obtain ⟨h, hh⟩ := hK (fun i => {σ i}) (fun i => Set.singleton_nonempty _)
    refine ⟨h, (realises_iff_faithful t σ h).2 fun i => ?_⟩
    obtain ⟨τ, hτ, hf⟩ := hh i
    rw [Set.mem_singleton_iff] at hτ
    exact hτ ▸ hf
  · intro hall K hK
    obtain ⟨h, hh⟩ := hall (fun i => (hK i).some)
    exact ⟨h, fun i => ⟨_, (hK i).some_mem, (realises_iff_faithful t _ h).1 hh i⟩⟩


/-- Commitments can be kept together **whatever nature does**: some profile drawn from them is
robustly realised (38.DEF1). -/
def RobustlyKeepable (t : DTree N) (K : ∀ i, Set (Strat i t)) : Prop :=
  ∃ σ : ∀ i, Strat i t, (∀ i, σ i ∈ K i) ∧ RobustReal t σ

/-- 58.THM8: in well-formed trees, every family of non-empty commitments can be kept together
whatever nature does iff IA holds at every node (with or without nature; via 38.THM1). -/
theorem robustlyKeepable_iff_iaAll (t : DTree N) (hw : WellFormed t) :
    (∀ K : ∀ i, Set (Strat i t), (∀ i, (K i).Nonempty) → RobustlyKeepable t K) ↔ IAAll t := by
  rw [← allRobust_iff_iaAll t hw]
  constructor
  · intro hK σ
    obtain ⟨τ, hτ, hr⟩ := hK (fun i => {σ i}) (fun i => Set.singleton_nonempty _)
    have : τ = σ := funext fun i => hτ i
    exact this ▸ hr
  · intro hall K hK
    exact ⟨fun i => (hK i).some, fun i => (hK i).some_mem, hall _⟩

/-- Two agents whose choices are tied: both choose `true` or both choose `false`. -/
def tied : DTree (Fin 2) := .node Bool (fun _ => Bool) (fun _ s => s) (fun _ => .leaf)

/-- The strategy of choosing `b` at the root. -/
def choose (i : Fin 2) (b : Bool) : Strat i tied := (b, fun _ => PUnit.unit)

/-- 58.CEX3: each commitment can be kept on its own; they cannot be kept together. The conflict
comes from the world (IA fails), not from the content of the commitments. -/
theorem conflict_through_world :
    (∃ h, Faithful 0 tied (choose 0 true) h) ∧ (∃ h, Faithful 1 tied (choose 1 false) h) ∧
      ¬ JointlyKeepable tied (fun i => {choose i (i = 0)}) := by
  refine ⟨⟨⟨true, PUnit.unit⟩, by simp [Faithful, choose, tied]⟩,
    ⟨⟨false, PUnit.unit⟩, by simp [Faithful, choose, tied]⟩, ?_⟩
  rintro ⟨⟨s, _⟩, hh⟩
  obtain ⟨σ0, h0, f0⟩ := hh 0
  obtain ⟨σ1, h1, f1⟩ := hh 1
  rw [Set.mem_singleton_iff] at h0 h1
  subst h0 h1
  simp [Faithful, choose, tied] at f0 f1
  simp_all

end InTree

end Agree.Commitment
