/-
Agree.Identity — stage 23: does identity on a matter give alignment?

Informal source: 23.DEF1, 23.THM1. Found during the audit (24.REV3): 23.THM1 holds only when the
party-swap fixes every outcome. If outcomes mention the parties ("who gets the cake"), the swap also
permutes outcomes, and swap-symmetric parties can have disjoint wills.
-/
import Agree.Profiles

namespace Agree

variable {ι X : Type*}

/-- Indistinctness when outcomes do not mention parties: the swap fixes the profile. -/
theorem eq_of_swap_fixed [DecidableEq ι] (P : Profile ι X) (i j : ι)
    (h : P ∘ Equiv.swap i j = P) : P i = P j := by
  have := congrFun h j
  simpa [Function.comp, Equiv.swap_apply_right] using this

/-- 23.THM1, corrected: if the swap fixes the profile and a will is non-empty, the two agree. -/
theorem aligned_of_swap_fixed [DecidableEq ι] (P : Profile ι X) (i j : ι)
    (h : P ∘ Equiv.swap i j = P) (hne : (P i).Nonempty) : (P i ∩ P j).Nonempty := by
  rw [← eq_of_swap_fixed P i j h, Set.inter_self]
  exact hne

/-- Counterexample to 23.THM1 as written: outcomes name a party (`Bool` = who gets the cake).
Each party wills that it gets the cake. Swapping parties *and* outcomes maps the profile to itself,
so the parties are indistinct in the structural sense, yet their wills are disjoint. -/
theorem symmetric_but_disjoint :
    let P : Profile Bool Bool := fun b => {b}
    (∀ b, P (Equiv.swap true false b) = Equiv.swap true false '' P b) ∧ P true ∩ P false = ∅ := by
  intro P
  refine ⟨?_, ?_⟩
  · intro b; cases b <;> simp [P, Set.image_singleton]
  · ext x; cases x <;> simp [P]

/-! ### 30.THM1 — necessary, total coincidence of will without identity

A matter-structure assigns each party a will and an evaluation (20: two roles). Indistinctness on the
matter = the swap fixes the structure. Two parties whose wills coincide in *every* possible situation,
but whose evaluations differ in some situation, are aligned necessarily and are not indistinct. -/

/-- In each possible situation `w`, each party has a will and an evaluation. -/
abbrev MStructure (W ι X : Type*) := W → ι → Set X × (X → ℕ)

theorem necessary_coincidence_not_identity {W X : Type*} (S : MStructure W Bool X)
    (hwill : ∀ w, (S w true).1 = (S w false).1) (hne : ∀ w, (S w true).1.Nonempty)
    (w₀ : W) (heval : (S w₀ true).2 ≠ (S w₀ false).2) :
    (∀ w, ((S w true).1 ∩ (S w false).1).Nonempty) ∧
    ¬ (∀ w, (fun i => S w (Equiv.swap true false i)) = S w) := by
  refine ⟨fun w => by rw [hwill w, Set.inter_self]; exact (hwill w) ▸ hne w, ?_⟩
  intro hsym
  have := congrFun (hsym w₀) true
  simp only [Equiv.swap_apply_left] at this
  exact heval (congrArg Prod.snd this).symm

end Agree
