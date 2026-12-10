/-
Agree.Witness — stage 43: the repaired 16.CEX4 rows, built rather than described.

39.REV5 found that 16.CEX4's rows N2 and N5 (genuine joint agreement without common knowledge of fit)
cannot exist with nested information (39.THM2). Here is a witness with non-nested information.
Two parties, `true` = Ann and `false` = Ben, each willing "we both go" (Ann's and Ben's wills are
the same: P-Pref holds). States `0, 1, 2`: at `2` Ann is prevented and stays home. Ann cannot tell `0`
from `1`; Ben cannot tell `1` from `2` (the information of `Common.nonnested_no_ck`).
Each goes iff both will it, except that Ann stays at `2`. Each act depends on the state only
through its own information.
-/
import Agree.Common
import Mathlib.Tactic

namespace Agree
namespace Witness

open Common

/-- Information: Ann sees whether the state is `2`, Ben whether it is `0`. -/
def π : ∀ _ : Bool, Fin 3 → Bool := fun i ω => if i then decide (ω = 2) else decide (ω = 0)

/-- Acts, given the state and both wills (`W i = true`: party `i` wills that both go). -/
def act (i : Bool) (ω : Fin 3) (W : Bool → Bool) : Bool :=
  if i then W true && W false && decide (ω ≠ 2) else W true && W false

/-- Each will: "both go" if willing, "neither goes" if not; the agreement set is their intersection. -/
def A (W : Bool → Bool) : Set (Bool → Bool) := {x | ∀ i, x = fun _ => W i}

/-- The fit event (J1) for the profile `W`. -/
def fit (W : Bool → Bool) : Set (Fin 3) := {ω | (fun i => act i ω W) ∈ A W}

def W₀ : Bool → Bool := fun _ => true

/-- Acts depend on the state only through the actor's own information. -/
theorem act_measurable (i : Bool) (ω ω' : Fin 3) (W : Bool → Bool) (h : π i ω = π i ω') :
    act i ω W = act i ω' W := by
  cases i <;> revert ω ω' <;> decide +revert

theorem fit_W₀ : fit W₀ = {ω | ω ≠ 2} := by
  ext ω
  simp only [fit, A, W₀, act, Set.mem_ofPred_eq]
  revert ω
  decide

/-- 43.THM1: at state `0`, J1 (fit), J4 (each knows fit) and J3′ (cross-responsiveness: had either
party's will been different, the other's act would have been different) hold, and the wills are the
same, yet fit is not common knowledge. -/
theorem gj_without_ck :
    (0 : Fin 3) ∈ fit W₀ ∧
    (0 : Fin 3) ∈ E (C := fun _ => Bool) π (fit W₀) ∧
    (∀ i, act (!i) 0 (Function.update W₀ i false) ≠ act (!i) 0 W₀) ∧
    W₀ true = W₀ false ∧
    (0 : Fin 3) ∉ CK (C := fun _ => Bool) π (fit W₀) := by
  have h := nonnested_no_ck
  simp only at h
  rw [fit_W₀]
  refine ⟨by decide, h.1, by decide, rfl, h.2⟩

end Witness
end Agree
