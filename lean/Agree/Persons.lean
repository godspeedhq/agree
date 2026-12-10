/-
Knowledge of persons (59.OPEN7). Stage 69 (59.OPEN7).
Knowledge is partitional (27.DEF1, `Knows`). An entity `e` has a profile `F e : Ω → R` (its
properties, or its dispositions when `R = Sit → Act`) varying with the state.
-/
import Agree.Knowledge
import Agree.Primitives
import Mathlib.Tactic

namespace Agree.Persons

open Agree

variable {Ω E R C Sit Act : Type*}

/-- An event is *about* `e` if it is determined by `e`'s profile. -/
def About (F : E → Ω → R) (e : E) (φ : Set Ω) : Prop :=
  ∀ ω ω', F e ω = F e ω' → (ω ∈ φ ↔ ω' ∈ φ)

/-- Candidate (Q): knowing the answer to "what is e like?" (the question whose cells are the
values of `F e`). -/
def KnowsWhat (π : Ω → C) (F : E → Ω → R) (e : E) (ω : Ω) : Prop :=
  ∀ ω', π ω' = π ω → F e ω' = F e ω

/-- Candidate (B): knowing every true proposition about `e`. -/
def KnowsAllAbout (π : Ω → C) (F : E → Ω → R) (e : E) (ω : Ω) : Prop :=
  ∀ φ, About F e φ → ω ∈ φ → Knows π φ ω

/-- THM P1(a). (B) collapses to (Q). -/
theorem knowsAll_iff (π : Ω → C) (F : E → Ω → R) (e : E) (ω : Ω) :
    KnowsAllAbout π F e ω ↔ KnowsWhat π F e ω := by
  constructor
  · intro h ω' hω'
    exact h {v | F e v = F e ω} (fun a b hab => by simp [hab]) rfl ω' hω'
  · intro h φ hφ hω ω' hω'
    exact (hφ ω' ω (h ω' hω')).2 hω

/-- THM P1(b). Candidate (D), knowing e's response in each situation, collapses to (Q) for the
disposition profile. -/
theorem knows_dispositions_iff (π : Ω → C) (D : E → Ω → Sit → Act) (e : E) (ω : Ω) :
    (∀ s, KnowsWhat π (fun e v => D e v s) e ω) ↔ KnowsWhat π D e ω := by
  constructor
  · intro h ω' hω'; funext s; exact h s ω' hω'
  · intro h s ω' hω'; exact congrFun (h ω' hω') s

/-- Candidate (W): knowing who satisfies a description `n` ("which one is in seat 1?"). -/
def KnowsWho (π : Ω → C) (n : Ω → E) (ω : Ω) : Prop := ∀ ω', π ω' = π ω → n ω' = n ω

/-- CEX P2. (W) and (Q) are independent. States `(seat, mood)`: the occupant of seat 1 is
`ω.1`; every entity's profile is the mood `ω.2`. Agent 1 sees the mood, agent 2 sees the seat. -/
theorem what_who_independent :
    let F : Bool → Bool × Bool → Bool := fun _ ω => ω.2
    let n : Bool × Bool → Bool := fun ω => ω.1
    (KnowsWhat (fun ω : Bool × Bool => ω.2) F false (false, false) ∧
      ¬ KnowsWho (fun ω : Bool × Bool => ω.2) n (false, false)) ∧
    (KnowsWho (fun ω : Bool × Bool => ω.1) n (false, false) ∧
      ¬ KnowsWhat (fun ω : Bool × Bool => ω.1) F false (false, false)) := by
  intro F n
  refine ⟨⟨fun ω' h => h, fun h => ?_⟩, ⟨fun ω' h => h, fun h => ?_⟩⟩
  · exact absurd (h (true, false) rfl) (by simp [n])
  · exact absurd (h (false, true) rfl) (by simp [F])

/-- THM P3 (a necessary profile is known by everyone; so exclusive knowledge needs contingency). -/
theorem constant_profile_known (π : Ω → C) (F : E → Ω → R) (e : E) (hc : ∀ ω ω', F e ω = F e ω')
    (ω : Ω) : KnowsWhat π F e ω := fun ω' _ => hc ω' ω

/-- THM P4 (twins). If two entities have the same profile, the propositions about each are the
same events, and every notion computed from the knower's partition and an entity's profile treats
them alike. -/
theorem twins (F : E → Ω → R) {a b : E} (hab : F a = F b) :
    (∀ φ, About F a φ ↔ About F b φ) ∧
    ∀ (G : (Ω → R) → Prop), G (F a) ↔ G (F b) := by
  refine ⟨fun φ => ?_, fun G => by rw [hab]⟩
  unfold About; rw [hab]

/-- A model with provenance: each entity's acts, and the entity whose act is the knower's
channel. The knower's information is the observation of that act (27.DEF4, witness). -/
structure Prov (Ω E R : Type*) where
  act : E → Ω → R
  src : E

def Prov.info {Ω E R : Type*} (m : Prov Ω E R) : Ω → R := m.act m.src

/-- CEX P5 (Padoa). Acquaintance as provenance is not definable from the knower's partition and
all entities' profiles: two twins act alike, the knower observes one of them in model 1 and the
other in model 2. -/
theorem provenance_not_definable :
    ¬ ∃ G : ((Bool → Bool) × (Bool → Bool → Bool)) → Bool,
      ∀ m : Prov Bool Bool Bool, m.src = G (m.info, m.act) := by
  let m₁ : Prov Bool Bool Bool := ⟨fun _ ω => ω, false⟩
  let m₂ : Prov Bool Bool Bool := ⟨fun _ ω => ω, true⟩
  exact not_definable_of_pair (fun m : Prov Bool Bool Bool => (m.info, m.act)) Prov.src m₁ m₂
    rfl (by simp [m₁, m₂])

/-- THM P6 (one twin known by encounter, the other not, with identical propositional knowledge).
In a single model the knower's channel is twin `false`; it knows exactly the same about both
(here: everything), yet its channel is one of them only. -/
theorem one_twin :
    let m : Prov Bool Bool Bool := ⟨fun _ ω => ω, false⟩
    (∀ e ω, KnowsWhat m.info m.act e ω) ∧ m.act false = m.act true ∧
      m.src = false ∧ m.src ≠ true := by
  intro m
  refine ⟨fun e ω ω' h => ?_, rfl, rfl, by simp [m]⟩
  simpa [Prov.info, m] using h

end Agree.Persons
