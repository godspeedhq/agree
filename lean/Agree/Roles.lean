/-
Agree.Roles — stage 26: leadership, authority and other roles.

Informal sources: 26.THM2 (irresolute rule), 26.THM4 (equal standing, different roles),
26.THM5 (authority confined to residual indeterminacy).
-/
import Agree.Profiles

namespace Agree

variable {ι X : Type*}

/-! ### 26.THM2 — without resoluteness, nothing forces a leader

The rule "return the whole agreement set" is anonymous and neutral (and trivially fitting). The
impossibility of 17.THM1 / `no_neutral_resolute` is entirely due to demanding *one* outcome. -/

/-- Rule-anonymity for set-valued rules. -/
def AnonymousSet (F : Profile ι X → Set X) : Prop :=
  ∀ (π : Equiv.Perm ι) (P : Profile ι X), F (P ∘ π) = F P

/-- Neutrality for set-valued rules. -/
def NeutralSet (F : Profile ι X → Set X) : Prop :=
  ∀ (σ : Equiv.Perm X) (P : Profile ι X), F (fun i => σ '' P i) = σ '' F P

theorem agreementSet_anonymous : AnonymousSet (agreementSet : Profile ι X → Set X) := by
  intro π P
  ext x
  simp only [agreementSet, Set.mem_iInter, Function.comp]
  constructor
  · intro h i
    simpa using h (π.symm i)
  · intro h i
    exact h (π i)

theorem agreementSet_neutral : NeutralSet (agreementSet : Profile ι X → Set X) := by
  intro σ P
  simp only [agreementSet]
  rw [Set.image_iInter σ.bijective]

/-! ### 26.THM5 — a fitting rule's discretion is confined to residual indeterminacy -/

/-- When the parties' wills leave exactly one admissible outcome, every fitting rule returns it.
So whatever authority a fitting rule gives anyone, it is exercised only where the agreement set has
several elements: authority is scoped to what the parties left open. -/
theorem fitting_forced_on_singleton (f : Profile ι X → X) (hfit : Fitting f) (P : Profile ι X)
    {x : X} (hP : agreementSet P = {x}) : f P = x := by
  have h := hfit P (by rw [hP]; exact Set.singleton_nonempty x)
  rw [hP] at h
  exact h

/-- Consequently no party is a difference-maker *between* two profiles whose agreement sets are the
same singleton. -/
theorem no_discretion_on_singletons (f : Profile ι X → X) (hfit : Fitting f) (P Q : Profile ι X)
    {x : X} (hP : agreementSet P = {x}) (hQ : agreementSet Q = {x}) : f P = f Q := by
  rw [fitting_forced_on_singleton f hfit P hP, fitting_forced_on_singleton f hfit Q hQ]

/-! ### 26.THM4 — equal standing, different responsibilities

Two parties, two roles. The set of admissible role assignments (the bijections) is invariant under
swapping the parties — neither party is privileged by the structure — yet no single assignment is
invariant: every realised state is asymmetric. Symmetry of standing, asymmetry of role. -/

/-- The admissible assignments of two roles to two parties: each role to exactly one party. -/
abbrev Assignment := Equiv.Perm Bool

/-- Standing is symmetric: swapping the parties maps admissible assignments to admissible ones. -/
theorem assignments_swap_closed (a : Assignment) :
    ∃ b : Assignment, ∀ p, b p = a (Equiv.swap true false p) :=
  ⟨Equiv.trans (Equiv.swap true false) a, fun _ => rfl⟩

/-- Roles are asymmetric: no admissible assignment is fixed by the swap. -/
theorem no_assignment_swap_fixed (a : Assignment) :
    ¬ ∀ p, a (Equiv.swap true false p) = a p := by
  intro h
  have := a.injective (h true)
  simp at this

end Agree
