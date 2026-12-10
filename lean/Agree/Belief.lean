/-
Agree.Belief — stage 35: interdependent intentions conditioned on belief (33.OPEN1).

Modelling choice (a definition, not an axiom): an agent has information `π : Ω → D` and a set `pl`
of plausible states. It believes `φ` at `ω` if `φ` holds at every plausible state it cannot
distinguish from `ω`. If every cell meets `pl`, this is KD45 belief: consistent, positively and
negatively introspective, not factive. Positive introspection (`B_B`) holds whatever `pl` is.
-/
import Agree.Common

namespace Agree
namespace Belief

variable {Ω ι D : Type*} {C : ι → Type*}

/-! ### Common closure for any monotone operators -/

/-- "Everyone's operator holds", for an arbitrary family of operators. -/
def Eg (op : ι → Set Ω → Set Ω) (φ : Set Ω) : Set Ω := {ω | ∀ i, ω ∈ op i φ}

/-- The levels `Eg φ`, `Eg (Eg φ)`, … -/
def Egit (op : ι → Set Ω → Set Ω) (φ : Set Ω) : ℕ → Set Ω
  | 0 => Eg op φ
  | n + 1 => Eg op (Egit op φ n)

/-- The common closure: every level holds. -/
def Cg (op : ι → Set Ω → Set Ω) (φ : Set Ω) : Set Ω := {ω | ∀ n, ω ∈ Egit op φ n}

/-- 33.THM1 for any monotone operators: an event contained in "everyone's operator holds of it" is
contained in its common closure. Factivity and partitions are not used. -/
theorem cg_of_transparent (op : ι → Set Ω → Set Ω) (mono : ∀ i φ ψ, φ ⊆ ψ → op i φ ⊆ op i ψ)
    {J : Set Ω} (hJ : J ⊆ Eg op J) : J ⊆ Cg op J := by
  have key : ∀ n, J ⊆ Egit op J n := by
    intro n
    induction n with
    | zero => exact hJ
    | succ n ih => exact fun ω hω i => mono i _ _ ih (hJ hω i)
  exact fun ω hω n => key n hω

/-! ### Belief -/

/-- Belief with information `π` and plausible states `pl`. -/
def Believes (π : Ω → D) (pl : Set Ω) (φ : Set Ω) (ω : Ω) : Prop :=
  ∀ ω', π ω' = π ω → ω' ∈ pl → ω' ∈ φ

def B (π : Ω → D) (pl : Set Ω) (φ : Set Ω) : Set Ω := {ω | Believes π pl φ ω}

theorem B_mono (π : Ω → D) (pl : Set Ω) {φ ψ : Set Ω} (h : φ ⊆ ψ) : B π pl φ ⊆ B π pl ψ :=
  fun _ hω ω' e p => h (hω ω' e p)

/-- Positive introspection. -/
theorem B_B (π : Ω → D) (pl : Set Ω) (φ : Set Ω) : B π pl φ ⊆ B π pl (B π pl φ) :=
  fun _ hω _ e _ ω'' e' p => hω ω'' (e'.trans e) p

/-- Common belief. -/
def CB (π : ∀ i, Ω → C i) (pl : ι → Set Ω) (φ : Set Ω) : Set Ω :=
  Cg (fun i => B (π i) (pl i)) φ

/-- Interdependent intentions conditioned on belief: each intends exactly when disposed to and
believing that every other party intends. -/
def InterdependentB (π : ∀ i, Ω → C i) (pl : ι → Set Ω) (I X : ι → Set Ω) : Prop :=
  ∀ i, X i = I i ∩ {ω | ∀ j, j ≠ i → Believes (π i) (pl i) (X j) ω}

/-- 35.THM1 (belief conditioning still generates common belief, given self-belief). Suppose each
party believes its own disposition wherever it has it. Then wherever a party intends, it believes
that all intend; and wherever all intend, it is common belief that all do. -/
theorem interdependentB_common {π : ∀ i, Ω → C i} {pl : ι → Set Ω} {I X : ι → Set Ω}
    (h : InterdependentB π pl I X) (hI : ∀ i, I i ⊆ B (π i) (pl i) (I i)) :
    (∀ i, X i ⊆ B (π i) (pl i) (⋂ j, X j)) ∧ (⋂ j, X j) ⊆ CB π pl (⋂ j, X j) := by
  classical
  -- Each party believes its own intention.
  have self : ∀ i, X i ⊆ B (π i) (pl i) (X i) := by
    intro i ω hω
    rw [h i] at hω
    obtain ⟨hIi, hB⟩ := hω
    intro ω' e p
    rw [h i]
    refine ⟨hI i hIi ω' e p, fun j hj => ?_⟩
    exact B_B (π i) (pl i) (X j) (hB j hj) ω' e p
  have each : ∀ i, X i ⊆ B (π i) (pl i) (⋂ j, X j) := by
    intro i ω hω ω' e p
    refine Set.mem_iInter.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj; exact self j hω ω' e p
    · have hω' := hω
      rw [h i] at hω'
      exact hω'.2 j hj ω' e p
  refine ⟨each, cg_of_transparent _ (fun i _ _ hφψ => B_mono (π i) (pl i) hφψ) ?_⟩
  intro ω hω i
  exact each i (Set.mem_iInter.mp hω i)

/-- 35.THM2 (belief conditioning does not force coincidence). Agent `false` sees nothing and finds
only state `false` plausible; agent `true` sees the state. Agent `false` is always disposed; agent
`true` only at state `false`. At state `true`, agent `false` intends, believing wrongly that the
other does. Every cell contains a plausible state (KD45). -/
theorem interdependentB_not_coincide :
    let π : ∀ _ : Bool, Bool → Bool := fun i ω => if i then ω else false
    let pl : Bool → Set Bool := fun i => if i then Set.univ else {false}
    let I : Bool → Set Bool := fun i => if i then {false} else Set.univ
    let X : Bool → Set Bool := fun i => if i then {false} else Set.univ
    InterdependentB π pl I X ∧ X false ≠ X true := by
  intro π pl I X
  refine ⟨fun i => ?_, fun hEq => ?_⟩
  · cases i
    · ext ω
      simp only [X, I, π, pl, Believes, Bool.false_eq_true, ite_false, Set.mem_inter_iff,
        Set.mem_univ, Set.mem_ofPred_eq, true_and]
      constructor
      · intro _ j hj ω' _ hp
        cases j
        · exact absurd rfl hj
        · simpa using hp
      · intro _; trivial
    · ext ω
      simp only [X, I, π, pl, Believes, ite_true, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq]
      constructor
      · intro hω
        refine ⟨hω, fun j hj ω' _ _ => ?_⟩
        cases j
        · trivial
        · exact absurd rfl hj
      · exact fun h => h.1
  · have : (true : Bool) ∈ X false := by simp [X]
    rw [hEq] at this
    simp [X] at this

/-- 35.THM3 (self-belief is needed for 35.THM1). Neither agent sees anything. Agent `false` is
disposed only at state `false` but finds only state `true` plausible, so it does not believe its own
disposition; agent `true` is always disposed and finds only `false` plausible. At state `false` both
intend, yet agent `false` does not believe that both do: there is not even mutual belief. -/
theorem interdependentB_needs_self_belief :
    let π : ∀ _ : Bool, Bool → Unit := fun _ _ => ()
    let pl : Bool → Set Bool := fun i => if i then {false} else {true}
    let I : Bool → Set Bool := fun i => if i then Set.univ else {false}
    let X : Bool → Set Bool := fun i => if i then Set.univ else {false}
    InterdependentB π pl I X ∧ false ∈ (⋂ j, X j) ∧
      ¬ Believes (π false) (pl false) (⋂ j, X j) false ∧
      ¬ (I false ⊆ B (π false) (pl false) (I false)) := by
  intro π pl I X
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · cases i
    · ext ω
      simp only [X, I, π, pl, Believes, Bool.false_eq_true, ite_false, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hω
        refine ⟨hω, fun j hj ω' _ _ => ?_⟩
        cases j
        · exact absurd rfl hj
        · trivial
      · exact fun h => h.1
    · ext ω
      simp only [X, I, π, pl, Believes, ite_true, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq,
        true_and]
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      intro j hj ω' _ hp
      cases j
      · simpa using hp
      · exact absurd rfl hj
  · simp only [Set.mem_iInter]
    intro j; cases j <;> simp [X]
  · intro hB
    have := Set.mem_iInter.mp (hB true rfl (by simp [pl])) false
    simp [X] at this
  · intro hsub
    have := hsub (show false ∈ I false by simp [I]) true rfl (by simp [pl])
    simp [I] at this

/-- 36.OPEN1: belief-conditioned intentions along a conditioning graph. -/
def InterdependentBG (G : ι → ι → Prop) (π : ∀ i, Ω → C i) (pl : ι → Set Ω) (I X : ι → Set Ω) :
    Prop :=
  ∀ i, X i = I i ∩ {ω | ∀ j, G i j → Believes (π i) (pl i) (X j) ω}

/-- 39.THM5 (a ring is not enough under belief). Three parties in a ring: 0 conditions on 1, 1 on 2,
2 on 0. Party 2 sees the state and is disposed only at `true`; parties 0 and 1 see nothing, party 1
finds only `true` plausible, party 0 finds both plausible. Everyone believes its own disposition.
At `true` all three intend, yet party 0 does not believe that party 2 intends. Under knowledge a
ring forces common knowledge (36.THM1); under belief it does not even give mutual belief. -/
theorem ring_not_enough_under_belief :
    let G : Fin 3 → Fin 3 → Prop := fun i j => j = i + 1
    let π : ∀ _ : Fin 3, Bool → Bool := fun i ω => if i = 2 then ω else true
    let pl : Fin 3 → Set Bool := fun i => if i = 1 then {true} else Set.univ
    let I : Fin 3 → Set Bool := fun i => if i = 2 then {true} else Set.univ
    let X : Fin 3 → Set Bool := fun i => if i = 2 then {true} else Set.univ
    InterdependentBG G π pl I X ∧ (∀ i, I i ⊆ B (π i) (pl i) (I i)) ∧
      (∀ i, true ∈ X i) ∧ ¬ Believes (π 0) (pl 0) (X 2) true := by
  intro G π pl I X
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · ext ω
    fin_cases i <;> cases ω <;>
      simp [G, π, pl, I, X, Believes, Bool.forall_bool]
  · intro ω hω
    fin_cases i <;> cases ω <;> simp_all [π, pl, I, B, Believes]
  · fin_cases i <;> simp [X]
  · intro h
    have := h false rfl (by simp [pl])
    simp [X] at this

end Belief
end Agree
