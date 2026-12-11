/-
Stage 94. Adversarial counterexamples against the claims of notes/93 (consolidation challenge).
-/
import Agree.Profiles
import Agree.WillShape
import Agree.Powers
import Agree.Persistence
import Agree.Tree
import Agree.Belief
import Agree.Outcome
import Mathlib.Tactic

open Agree Agree.WillShape

namespace Agree.Challenge

/-! ## C1. "Overlap under a uniform encoding" includes total disagreement.

82.THM3 (`overlap_of_downClosed`) gives, for any down-closed family of agreeable sets of wills,
a uniform encoding under which that family is exactly overlap. Take the family "every two
distinct wills present are disjoint" (pairwise total disagreement). It is down-closed. So
pairwise total disagreement is "overlap" under a uniform encoding, while the core agreement
set of the same profile is empty. -/

/-- Pairwise total disagreement among the wills present. -/
def PairwiseDisjointFam : Set (Set (Set Bool)) :=
  {A | ∀ s ∈ A, ∀ t ∈ A, s ≠ t → Disjoint s t}

theorem pdf_down : ∀ A ∈ PairwiseDisjointFam, ∀ B ⊆ A, B ∈ PairwiseDisjointFam :=
  fun _ hA _ hB s hs t ht hst => hA s (hB hs) t (hB ht) hst

/-- The disagreement profile: one party wills {true}, the other {false}. -/
def Pdis : Bool → Set Bool := fun b => {b}

theorem pdis_core_disagree : agreementSet Pdis = ∅ := by
  ext x
  simp only [agreementSet, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨!x, by cases x <;> simp [Pdis]⟩

theorem pdis_in_family : Set.range Pdis ∈ PairwiseDisjointFam := by
  rintro s ⟨a, rfl⟩ t ⟨b, rfl⟩ hst
  have hab : a ≠ b := fun h => hst (h ▸ rfl)
  simpa [Pdis, Set.disjoint_singleton] using hab

/-- C1. There is a uniform encoding `e` such that "overlap of the encoded wills" holds exactly
for pairwise total disagreement. In particular the disagreement profile `Pdis` "agrees" under
`e`, although its core agreement set is empty. -/
theorem disagreement_is_uniform_overlap :
    ∃ (Y : Type) (e : Set Bool → Set Y),
      OverlapAgr e Pdis ∧ agreementSet Pdis = ∅ := by
  obtain ⟨Y, e, he⟩ := overlap_of_downClosed PairwiseDisjointFam pdf_down
  exact ⟨Y, e, (he Bool Pdis).2 pdis_in_family, pdis_core_disagree⟩

/-! ## C2. Agreement is upward closed in each will: a party with no stance "agrees".

The core notion is monotone: enlarging any will preserves agreement, and a party whose will is
everything agrees with every consistent group. Abstention and acquiescence count as agreement. -/

theorem agree_mono {ι X : Type*} (P Q : Profile ι X) (h : ∀ i, P i ⊆ Q i)
    (hP : (agreementSet P).Nonempty) : (agreementSet Q).Nonempty := by
  obtain ⟨x, hx⟩ := hP
  exact ⟨x, Set.mem_iInter.2 fun i => h i (Set.mem_iInter.1 hx i)⟩

/-- Two parties with no stance at all agree. -/
theorem no_stance_agrees {X : Type*} [Nonempty X] :
    (agreementSet (fun _ : Bool => (Set.univ : Set X))).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨x, by simp [agreementSet]⟩

/-- One internally inconsistent party (empty will) makes every group "disagree", whatever the
others will: inconsistency of one party and conflict between parties are not distinguished. -/
theorem one_incoherent_kills {ι X : Type*} (P : Profile ι X) (i : ι) (hi : P i = ∅) :
    agreementSet P = ∅ := by
  ext x
  simp only [agreementSet, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨i, by simp [hi]⟩

/-! ## C3. Agreement is not invariant under redescription of the outcome space.

Who fixes X? Coarsening outcomes (noon / one o'clock ↦ "meet") turns disagreement into
agreement. The core verdict depends on the grain of X, which no primitive fixes. -/

/-- Fine outcomes: 0 = meet at noon, 1 = meet at one, 2 = do not meet. -/
def fineWills : Bool → Set (Fin 3) := fun b => if b then {0} else {1}
/-- Coarse description: meet (true) / not (false). -/
def coarse : Fin 3 → Bool := fun x => decide (x ≠ 2)

theorem fine_disagree : agreementSet fineWills = ∅ := by
  ext x
  simp only [agreementSet, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  by_cases h : x = 0
  · exact ⟨false, by simp [fineWills, h]⟩
  · exact ⟨true, by simp [fineWills, h]⟩

theorem coarse_agree : (agreementSet fun b => coarse '' fineWills b).Nonempty := by
  refine ⟨true, Set.mem_iInter.2 fun b => ?_⟩
  cases b
  · exact ⟨1, by simp [fineWills], by decide⟩
  · exact ⟨0, by simp [fineWills], by decide⟩

/-! ## C4. "Persistence is idle for agreement" fails for subgroup agreement over time.

81.THM1 is proved for the whole-group `Agr`, which is invariant under renaming because it
quantifies over all holders. The local/collective structure (68.ARG2 item 2) asks which
subgroups agree. "Parties 0 and 1 agreed at time 0 and still agree at time 1" is not
persistence-free: a re-identification at time 1 changes its truth value with the same slices. -/

open Agree.Persistence Agree.Commitment

/-- Three holders, wills over Bool. At time 0: holders 0, 1 will {true}, holder 2 wills {false}.
At time 1: the same. -/
def W3 : Fin 3 → ℕ → Finset Bool := fun i _ => if i = 2 then {false} else {true}

/-- "The pair {0,1} agrees at time t". -/
def pairAgr (L : Fin 3 → ℕ → Finset Bool) (t : ℕ) : Prop := ∃ x, x ∈ L 0 t ∧ x ∈ L 1 t

/-- Re-identification: identity at 0, swap holders 1 and 2 at later times. -/
def swap12 : ℕ → Equiv.Perm (Fin 3) := fun t => if t = 0 then 1 else Equiv.swap 1 2

theorem pair_endures_identity : pairAgr W3 0 ∧ pairAgr W3 1 :=
  ⟨⟨true, by decide, by decide⟩, ⟨true, by decide, by decide⟩⟩

theorem pair_endures_not_persistence_free :
    Slices (Relabel W3 swap12) = Slices W3 ∧
    (pairAgr W3 0 ∧ pairAgr W3 1) ∧
    ¬ (pairAgr (Relabel W3 swap12) 0 ∧ pairAgr (Relabel W3 swap12) 1) := by
  refine ⟨slices_relabel W3 swap12, pair_endures_identity, ?_⟩
  rintro ⟨-, x, h0, h1⟩
  have e0 : Relabel W3 swap12 0 1 = {true} := by decide
  have e1 : Relabel W3 swap12 1 1 = {false} := by decide
  rw [e0] at h0; rw [e1] at h1
  simp at h0 h1
  rw [h0] at h1
  exact Bool.noConfusion h1

/-! ## C5. T_S's empty state already holds an unconferred normative power.

92 calls T_S "reachability from a state with no duties and no powers over others". In `Powers`,
the power to bind oneself by promising is not in the state: it is in the law `Can`, held in
every state including `empty`. The power to decide for another must be in the state. So the
normative force of promising is a datum placed in the transition law, conferred by no act. -/

open Agree.Powers

theorem empty_can_promise {ι K : Type*} (x y : ι) (φ : K) :
    Can (empty : St ι K) (.promise x y φ) := trivial

theorem empty_cannot_decide {ι K : Type*} (p x y : ι) (φ : K) :
    ¬ Can (empty : St ι K) (.decide p x y φ) := by
  simp [Can, empty]

/-- An alternative law in which binding oneself also needs a power recorded in the state
(a practice of promising, held as (x, x) ∈ pow). From `empty`, no duty is ever reachable by
promising: whether T_S yields any obligation at all depends on the law, not on any act. -/
def Can' {ι K : Type*} (s : St ι K) : Act ι K → Prop
  | .promise x _ _ => (x, x) ∈ s.pow
  | .acceptDec _ _ _ => False
  | .accept _ _ _ => False
  | a => Can s a

noncomputable def step' {ι K : Type*} (s : St ι K) (a : Act ι K) : St ι K :=
  by classical exact if Can' s a then eff false s a else s

noncomputable def run' {ι K : Type*} (h : ℕ → Act ι K) : ℕ → St ι K
  | 0 => empty
  | t + 1 => step' (run' h t) (h t)

theorem stepHeld_empty {ι K : Type*} (a : Act ι K) : step' (empty : St ι K) a = empty := by
  unfold step'
  split_ifs with hc
  · cases a <;> simp_all [Can', Can, eff, empty]
  · rfl

theorem runHeld_inert {ι K : Type*} (h : ℕ → Act ι K) : ∀ t, run' h t = empty
  | 0 => rfl
  | t + 1 => by
    show step' (run' h t) (h t) = empty
    rw [runHeld_inert h t, stepHeld_empty]

theorem no_duty_without_promise_power {ι K : Type*} (h : ℕ → Act ι K) (t : ℕ) :
    (run' h t).duty = ∅ := by rw [runHeld_inert]; rfl

/-! ## C6. Self-bonds can never be released: duties under T_S only accumulate.

No act removes a `.self` bond (there is no waiver by the promisee). So the reachable T_S states
are monotone in self-duties; a promisee's power of release (Hohfeld) is absent. -/

theorem self_bond_permanent {ι K : Type*} (ac : Bool) (s : St ι K) (a : Act ι K) (b : Bond ι K)
    (hb : b ∈ s.duty) (hs : b.src = .self) : b ∈ (step ac s a).duty :=
  step_keeps_nonproc ac s a b hb (fun p h => by rw [hs] at h; cases h)

/-! ## C7. T_S-reachability separates bonds only by their provenance tag.

A duty with given bearer, addressee and content is T_S-reachable when tagged `.self` and
unreachable when tagged `.indep`. Nothing but the free tag differs: "T_S = reachability" is a
statement about the tag the model attaches, not about who owes what to whom. -/

theorem reachability_is_tag {ι K : Type*} (x y : ι) (φ : K) (ac : Bool) :
    let b₁ : Bond ι K := ⟨x, y, φ, .self⟩
    let b₂ : Bond ι K := ⟨x, y, φ, .indep⟩
    (b₁.bearer = b₂.bearer ∧ b₁.owedTo = b₂.owedTo ∧ b₁.content = b₂.content) ∧
    (∃ (h : ℕ → Act ι K) (t : ℕ), b₁ ∈ (run ac empty h t).duty) ∧
    ¬ (∃ (h : ℕ → Act ι K) (t : ℕ), b₂ ∈ (run ac empty h t).duty) := by
  intro b₁ b₂
  refine ⟨⟨rfl, rfl, rfl⟩, (ts_reachable_iff ac b₁).2 (by simp [b₁]), fun h => ?_⟩
  exact (ts_reachable_iff ac b₂).1 h rfl

end Agree.Challenge

/-! ## Axiom checks for results the notes call constructive. -/
#print axioms Agree.DTree.viable_iff_iaAll_of_noNature
#print axioms Agree.DTree.allRobust_of_iaAll
#print axioms Agree.Belief.cg_of_transparent
#print axioms Agree.Outcome.five_combinations
#print axioms Agree.Outcome.sel_exec
#print axioms Challenge.disagreement_is_uniform_overlap
#print axioms Challenge.pair_endures_not_persistence_free
#print axioms Challenge.runHeld_inert
#print axioms Challenge.reachability_is_tag
#print axioms Challenge.coarse_agree
#print axioms Challenge.self_bond_permanent
