/-
Stage 76 (75.OPEN1, 40.OPEN1): exactly when a neutral determinate rule exists. Relabelling
outcomes acts on will profiles. A neutral rule picking one outcome exists iff, at every profile, the
relabellings that leave the profile unchanged (its symmetries) fix some outcome. The obstruction of
17.THM1 / 75.THM1 is therefore located exactly at profiles whose symmetries move every outcome.
-/
import Agree.Profiles

namespace Agree.NeutralRules

variable {ι X : Type*}

/-- Relabelling outcomes, applied to a will profile. -/
def act (σ : Equiv.Perm X) (P : Profile ι X) : Profile ι X := fun i => σ '' P i

theorem act_mul (σ τ : Equiv.Perm X) (P : Profile ι X) : act (σ * τ) P = act σ (act τ P) := by
  funext i; simp [act, Set.image_image]

theorem act_one (P : Profile ι X) : act 1 P = P := by
  funext i; simp [act]

theorem act_inv (σ : Equiv.Perm X) (P : Profile ι X) : act σ⁻¹ (act σ P) = P := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- `Neutral` (09.DEF5) in terms of `act`. -/
theorem neutral_iff (f : Profile ι X → X) : Neutral f ↔ ∀ σ P, f (act σ P) = σ (f P) := Iff.rfl

/-- The symmetries of a profile fix some outcome. -/
def HasFixedOutcome (P : Profile ι X) : Prop := ∃ x, ∀ σ : Equiv.Perm X, act σ P = P → σ x = x

/-- 76.THM1 (necessity, full domain). A neutral rule's value at `P` is fixed by every symmetry of `P`. -/
theorem fixed_of_neutral {f : Profile ι X → X} (hN : Neutral f) (P : Profile ι X) :
    HasFixedOutcome P :=
  ⟨f P, fun σ hσ => by rw [← hN σ P]; exact congrArg f hσ⟩

/-- The orbit of a profile under relabelling. -/
def orbit (P : Profile ι X) : Set (Profile ι X) := Set.range fun σ : Equiv.Perm X => act σ P

theorem orbit_act (σ : Equiv.Perm X) (P : Profile ι X) : orbit (act σ P) = orbit P := by
  ext Q; constructor
  · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, act_mul τ σ P⟩
  · rintro ⟨τ, rfl⟩
    refine ⟨τ * σ⁻¹, ?_⟩
    show act (τ * σ⁻¹) (act σ P) = act τ P
    rw [act_mul, act_inv]

/-- A domain of profiles closed under relabelling outcomes. -/
def Closed (D : Set (Profile ι X)) : Prop := ∀ σ P, P ∈ D → act σ P ∈ D

/-- Neutrality required only on a domain. -/
def NeutralOn (D : Set (Profile ι X)) (f : Profile ι X → X) : Prop :=
  ∀ σ P, P ∈ D → f (act σ P) = σ (f P)

/-- 76.THM1' (necessity on a domain). -/
theorem fixed_of_neutralOn {D : Set (Profile ι X)} {f : Profile ι X → X} (hN : NeutralOn D f)
    {P : Profile ι X} (hP : P ∈ D) : HasFixedOutcome P :=
  ⟨f P, fun σ hσ => by rw [← hN σ P hP]; exact congrArg f hσ⟩

/-- 76.THM2 (sufficiency). On a domain closed under relabelling, if every profile's symmetries fix
some outcome, a rule neutral on the domain exists. -/
theorem neutral_exists_of_fixed [Nonempty X] {D : Set (Profile ι X)} (hD : Closed D)
    (h : ∀ P ∈ D, HasFixedOutcome P) : ∃ f : Profile ι X → X, NeutralOn D f := by
  classical
  have : Nonempty (Profile ι X) := ⟨fun _ => ∅⟩
  let rep : Profile ι X → Profile ι X := fun P => Classical.epsilon (· ∈ orbit P)
  have rep_mem : ∀ P, rep P ∈ orbit P := fun P =>
    Classical.epsilon_spec (p := (· ∈ orbit P)) ⟨P, 1, act_one P⟩
  have rep_act : ∀ σ P, rep (act σ P) = rep P := fun σ P => by
    simp only [rep, orbit_act]
  have rep_D : ∀ P ∈ D, rep P ∈ D := fun P hP => by
    obtain ⟨ρ, hρ⟩ := rep_mem P
    rw [← hρ]; exact hD ρ P hP
  have hτ : ∀ P, ∃ τ : Equiv.Perm X, act τ (rep P) = P := fun P => by
    obtain ⟨ρ, hρ⟩ := rep_mem P
    exact ⟨ρ⁻¹, by rw [← hρ, act_inv]⟩
  choose τ hτ using hτ
  let x : Profile ι X → X := fun Q => if hQ : Q ∈ D then (h Q hQ).choose else Classical.arbitrary X
  have hx : ∀ Q ∈ D, ∀ σ : Equiv.Perm X, act σ Q = Q → σ (x Q) = x Q := fun Q hQ σ hσ => by
    simp only [x, hQ, dite_true]; exact (h Q hQ).choose_spec σ hσ
  refine ⟨fun P => τ P (x (rep P)), fun σ P hP => ?_⟩
  show τ (act σ P) (x (rep (act σ P))) = σ (τ P (x (rep P)))
  rw [rep_act]
  have hsym : act ((τ (act σ P))⁻¹ * σ * τ P) (rep P) = rep P := by
    have e1 := hτ (act σ P)
    rw [rep_act] at e1
    generalize τ (act σ P) = A at e1 ⊢
    rw [act_mul, act_mul, hτ P, ← e1, act_inv]
  have hfix := hx (rep P) (rep_D P hP) _ hsym
  have : σ (τ P (x (rep P))) = τ (act σ P) (((τ (act σ P))⁻¹ * σ * τ P) (x (rep P))) := by
    simp [Equiv.Perm.mul_apply]
  rw [this, hfix]

/-- 76.THM3 (characterisation). On a domain closed under relabelling outcomes, a rule picking one
outcome and neutral on the domain exists iff every profile in the domain has a symmetry-fixed
outcome. -/
theorem neutral_exists_iff [Nonempty X] {D : Set (Profile ι X)} (hD : Closed D) :
    (∃ f : Profile ι X → X, NeutralOn D f) ↔ ∀ P ∈ D, HasFixedOutcome P :=
  ⟨fun ⟨_, hN⟩ _ hP => fixed_of_neutralOn hN hP, neutral_exists_of_fixed hD⟩

/-- On the full domain, neutrality on `univ` is `Neutral`. -/
theorem neutralOn_univ (f : Profile ι X → X) : NeutralOn Set.univ f ↔ Neutral f :=
  ⟨fun h σ P => h σ P trivial, fun h σ P _ => h σ P⟩

/-- 76.COR1 (the all-indifferent profile is always an obstruction). With two outcomes, the profile
where everyone wills everything has no fixed outcome (recovering 17.THM1). -/
theorem indifference_no_fixed [Nontrivial X] : ¬ HasFixedOutcome (fun _ : ι => (Set.univ : Set X)) := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have := hx (Equiv.swap x y) (by funext i; exact Set.image_univ_of_surjective (Equiv.surjective _))
  rw [Equiv.swap_apply_left] at this
  exact hy this

/-- Profiles in which every party wills exactly one outcome (open disagreement or agreement). -/
def Decided : Set (Profile ι X) := {P | ∀ i, ∃ b, P i = {b}}

theorem decided_closed : Closed (Decided : Set (Profile ι X)) := fun σ P hP i => by
  obtain ⟨b, hb⟩ := hP i
  exact ⟨σ b, by simp [act, hb]⟩

/-- 76.EX1 (non-vacuous). With at least one party, on decided profiles a neutral rule exists:
every symmetry of a decided profile fixes the outcome party `i₀` wills. (Such a rule cannot also be
anonymous with two parties and two outcomes: 10.THM8.) -/
theorem decided_neutral_exists [Nonempty X] (i₀ : ι) :
    ∃ f : Profile ι X → X, NeutralOn (Decided : Set (Profile ι X)) f := by
  refine neutral_exists_of_fixed decided_closed fun P hP => ?_
  obtain ⟨b, hb⟩ := hP i₀
  refine ⟨b, fun σ hσ => ?_⟩
  have := congrFun hσ i₀
  simp only [act, hb, Set.image_singleton] at this
  exact Set.singleton_eq_singleton_iff.1 this

end Agree.NeutralRules
