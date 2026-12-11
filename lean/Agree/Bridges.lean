/-
Stage 68: bridges between modules. Several modules re-state a core notion in their own form. These
lemmas prove that the re-statements coincide with the core definitions, so results proved in an
extension module apply to the core notion (and conversely). Composition is checked, not assumed.
-/
import Agree.Knowledge
import Agree.Profiles
import Agree.Commitment
import Agree.Normative
import Agree.Obligation
import Agree.Threshold

namespace Agree.Bridges

variable {Ω O ι α : Type*}

/-- Normative's knowledge (predicates) is the core's knowledge (sets), 27. -/
theorem normative_knows_eq (obs : Ω → O) (φ : Ω → Prop) (h : Ω) :
    Normative.Knows obs φ h ↔ Agree.Knows obs {x | φ x} h := Iff.rfl

/-- Commitment's agreement over finite wills is the core's agreement set being non-empty (09.DEF1). -/
theorem commitment_agr_eq (W : ι → Finset α) :
    Commitment.Agr W ↔ (agreementSet (fun i => (W i : Set α))).Nonempty := by
  simp [Commitment.Agr, agreementSet, Set.Nonempty, Set.mem_iInter]

/-- 60.THM1 transported to the core's knowledge operator. -/
theorem no_knowledge_of_free_choice_core {C : Type*} (obs : Ω → O) (cell : Ω → C) (φ : Set Ω)
    (h : Ω) (unanticipated : ∀ c, ∃ h', obs h' = obs h ∧ cell h' = c)
    (free : ∃ c, ∀ h', cell h' = c → h' ∉ φ) : ¬ Agree.Knows obs φ h :=
  Normative.no_knowledge_of_free_choice obs cell (· ∈ φ) h unanticipated free

/-- 58.THM1 stated for the core's agreement set. -/
theorem covenant_endures_core (L : ι → ℕ → Finset α) (h : ∀ i, Commitment.NonNarrowing (L i))
    {s : ℕ} (ha : (agreementSet (fun i => (L i s : Set α))).Nonempty) :
    ∀ t, s ≤ t → (agreementSet (fun i => (L i t : Set α))).Nonempty := by
  intro t hst
  rw [← commitment_agr_eq] at ha ⊢
  exact Commitment.covenant_endures L h ha t hst

/-- T_S composes with the covenant networks: with no independent obligations, 67.THM5 reduces to
66.THM1 with unconditional commitments only. Immediate (`or_false`); a restatement, not a
substantive bridge (lean-audit F7). -/
theorem ts_network {V : Type*} (pred : V → Set V) (uncondCommit : V → Prop) :
    (∀ X, Normative.NetConsistent pred (fun v => uncondCommit v ∨ False) X → X = Set.univ) ↔
      (∀ X, Normative.NetConsistent pred uncondCommit X → X = Set.univ) := by
  simp only [or_false]

/-- 70 vs 66 (74.REV): the conjunctive threshold step is 66's `bindStep` on the same (finite)
dependency sets. -/
theorem threshold_conj_eq_bindStep {V : Type*} (pred : V → Finset V) (uncond : V → Prop)
    (X : Set V) :
    Threshold.thStep pred (fun v => (pred v).card) uncond X =
      Normative.bindStep (fun v => (pred v : Set V)) uncond X := by
  rw [Threshold.conj_step]; rfl

/-- 70 vs 66 (74.REV): in the conjunctive case, a collapsible group is exactly 66's
self-supporting group. -/
theorem threshold_conj_collapsible_eq {V : Type*} (pred : V → Finset V) (uncond : V → Prop)
    (S : Set V) :
    Threshold.Collapsible pred (fun v => (pred v).card) uncond S ↔
      Normative.SelfSupporting (fun v => (pred v : Set V)) uncond S := by
  rw [Threshold.conj_collapsible]
  simp [Normative.SelfSupporting]

end Agree.Bridges
