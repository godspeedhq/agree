/-
Stage 67: T_N alongside T_S. A general normative model in which a party's obligations are the union
of **commitment-derived** obligations (created by a committing act) and **independent** obligations
(a further assignment, not created by any act of the party). T_S is the special case with no
independent obligations. Nothing here says that independent obligations exist or are justified: the
model represents them, it does not vindicate them.
-/
import Mathlib
import Agree.Normative

namespace Agree.Obligation

variable {H : Type*}

/-- One party `i` at one moment. `acts`: the cells `i` can choose (each a set of histories).
`promised`: whether `i` performed a committing act (a promise to `j`). `content`: what was promised.
`indep`: obligations of `i` not created by any act of `i` (empty under T_S). -/
structure NormModel (H : Type*) where
  acts : Set (Set H)
  promised : Prop
  content : Set H
  indep : Set (Set H)

/-- Commitment-derived obligations. -/
def oblC (M : NormModel H) : Set (Set H) := {φ | M.promised ∧ φ = M.content}

/-- All obligations: commitment-derived together with independent ones. -/
def obl (M : NormModel H) : Set (Set H) := oblC M ∪ M.indep

/-- T_S: no independent obligations. -/
def TS (M : NormModel H) : Prop := M.indep = ∅

/-- 67.THM1 (T_S is the special case; obligation needs consent there). Under T_S, the obligations
are exactly the commitment-derived ones, and `i` has an obligation only if `i` made a committing
act. -/
theorem ts_obligations (M : NormModel H) (h : TS M) :
    obl M = oblC M ∧ ∀ φ ∈ obl M, M.promised := by
  have he : obl M = oblC M := by simp [obl, h.symm ▸ Set.union_empty (oblC M)]
  refine ⟨he, fun φ hφ => ?_⟩
  rw [he] at hφ
  exact hφ.1

/-- Two models that agree on every component except the independent obligations. -/
def m₁ : NormModel Bool := ⟨{{true}, {false}}, False, ∅, ∅⟩
def m₂ : NormModel Bool := ⟨{{true}, {false}}, False, ∅, {{true}}⟩

/-- 67.THM2 (independent obligations are not determined by the rest). `m₁` and `m₂` agree on every
other component (acts, the committing act, its content) and differ in their obligations. So the
independent part is not a function of the other data: if present, it is a further ingredient
(Padoa's method, 25). In `m₂` an obligation exists without any committing act (without consent). -/
theorem indep_not_determined :
    m₁.acts = m₂.acts ∧ (m₁.promised ↔ m₂.promised) ∧ m₁.content = m₂.content ∧
      obl m₁ ≠ obl m₂ ∧ ¬ m₂.promised ∧ ({true} : Set Bool) ∈ obl m₂ := by
  have h2 : ({true} : Set Bool) ∈ obl m₂ := Or.inr (Set.mem_singleton _)
  refine ⟨rfl, Iff.rfl, rfl, fun h => ?_, id, h2⟩
  rw [← h] at h2
  rcases h2 with ⟨hf, _⟩ | hi
  · exact hf
  · exact hi

/-- An act satisfies an obligation if it guarantees its content. -/
def Satisfies (a φ : Set H) : Prop := a ⊆ φ

/-- 67.THM3 (dilemma reading of a conflict). If `i` promised `content`, has an independent
obligation `ψ`, and no available act guarantees both, then on the reading where both stand, every
available act violates some obligation. -/
theorem dilemma (M : NormModel H) (hp : M.promised) {ψ : Set H} (hψ : ψ ∈ M.indep)
    (hconf : ∀ a ∈ M.acts, ¬ (Satisfies a M.content ∧ Satisfies a ψ)) :
    ∀ a ∈ M.acts, ∃ φ ∈ obl M, ¬ Satisfies a φ := by
  intro a ha
  by_cases hc : Satisfies a M.content
  · exact ⟨ψ, Or.inr hψ, fun hs => hconf a ha ⟨hc, hs⟩⟩
  · exact ⟨M.content, Or.inl ⟨hp, rfl⟩, hc⟩

/-- Priority reading: a commitment is **valid** only if some available act keeps it while meeting
every independent obligation. `j`'s entitlement (60.DEF1) is then validity, not the bare promise. -/
def Valid (M : NormModel H) : Prop :=
  M.promised ∧ ∃ a ∈ M.acts, Satisfies a M.content ∧ ∀ ψ ∈ M.indep, Satisfies a ψ

/-- 67.THM4 (priority reading). Under T_S, validity is "promised and keepable"; with independent
obligations, a promise that conflicts with them is invalid, so a party can promise without
entitling. -/
theorem valid_ts (M : NormModel H) (h : TS M) :
    Valid M ↔ M.promised ∧ ∃ a ∈ M.acts, Satisfies a M.content := by
  unfold Valid TS at *
  simp [h]

theorem promise_without_entitlement :
    ∃ M : NormModel Bool, M.promised ∧ ¬ Valid M := by
  refine ⟨⟨{{true}, {false}}, True, {true}, {{false}}⟩, trivial, ?_⟩
  rintro ⟨_, a, ha, hc, hall⟩
  have hf := hall {false} (Set.mem_singleton _)
  rcases ha with rfl | rfl
  · exact absurd (hf rfl) (by simp)
  · exact absurd (hc rfl) (by simp)

/-! ### Composition with covenant networks (66) -/

/-- 67.THM5 (independent obligations as unconditional members). In a network of conditional
covenants (66), let a party be "unconditional" if it has an unconditional commitment **or** an
independent obligation to perform. Then the network is determinate iff no self-supporting group
remains among parties with neither. If every party has an independent obligation to perform, the
only consistent state is "everyone performs". -/
theorem indep_settles {V : Type*} (pred : V → Set V) (uncondCommit indepOb : V → Prop) :
    (∀ X, Normative.NetConsistent pred (fun v => uncondCommit v ∨ indepOb v) X → X = Set.univ) ↔
      ¬ ∃ S, Normative.SelfSupporting pred (fun v => uncondCommit v ∨ indepOb v) S :=
  Normative.determinate_iff pred _

theorem all_indep_settles {V : Type*} (pred : V → Set V) (indepOb : V → Prop)
    (h : ∀ v, indepOb v) :
    ∀ X, Normative.NetConsistent pred indepOb X → X = Set.univ := by
  rw [Normative.determinate_iff]
  rintro ⟨S, ⟨w, hw⟩, hS⟩
  exact (hS w hw).1 (h w)

/-! ### A shared standard and agreement (08.THM1, 23.THM6) -/

/-- 67.THM6 (a determinate shared standard forces agreement under compliance). If every party's
(non-empty) will complies with a shared obligation whose content is a single outcome, all wills
coincide on it. -/
theorem determinate_standard_forces {ι α : Type*} (L : ι → Set α) (x : α)
    (comply : ∀ i, L i ⊆ {x}) (ne : ∀ i, (L i).Nonempty) : ∀ i, L i = {x} :=
  fun i => Set.Nonempty.subset_singleton_iff (ne i) |>.1 (comply i)

/-- 67.CEX1 (an indeterminate shared standard does not). Two parties comply with the shared
obligation "choose 0 or 1" and still have disjoint wills. -/
theorem indeterminate_standard :
    ∃ L : Fin 2 → Set (Fin 3), (∀ i, L i ⊆ {0, 1}) ∧ (∀ i, (L i).Nonempty) ∧
      ¬ ∃ x, ∀ i, x ∈ L i := by
  refine ⟨fun i => if i = 0 then {0} else {1}, fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · rintro ⟨x, hx⟩
    have h0 := hx 0
    have h1 := hx 1
    simp at h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)

end Agree.Obligation
