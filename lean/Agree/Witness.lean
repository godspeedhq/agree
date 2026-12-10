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

/-- A will on the matter: "both go", "neither goes", or "either, as long as we go together". -/
inductive Will
  | both
  | neither
  | either
  deriving DecidableEq

instance : Fintype Will := ⟨{.both, .neither, .either}, fun x => by cases x <;> simp⟩

/-- The outcomes each will accepts (an outcome says who goes). -/
def L : Will → (Bool → Bool) → Bool
  | .both, x => x true && x false
  | .neither, x => !x true && !x false
  | .either, x => x true == x false

/-- The agreement set A(P): outcomes every party's will accepts. -/
def A (W : Bool → Will) : Set (Bool → Bool) := {x | ∀ i, L (W i) x = true}

instance (W : Bool → Will) (x : Bool → Bool) : Decidable (x ∈ A W) := by
  unfold A; infer_instance

/-- Acts, given the state and both wills: each goes iff "both go" is in the agreement set, except
that Ann stays at `2`. -/
def act (i : Bool) (ω : Fin 3) (W : Bool → Will) : Bool :=
  if i then L (W true) (fun _ => true) && L (W false) (fun _ => true) && decide (ω ≠ 2)
  else L (W true) (fun _ => true) && L (W false) (fun _ => true)

/-- The fit event (J1) for the profile `W`. -/
def fit (W : Bool → Will) : Set (Fin 3) := {ω | (fun i => act i ω W) ∈ A W}

def W₀ : Bool → Will := fun _ => .both

/-- Acts depend on the state only through the actor's own information. -/
theorem act_measurable (i : Bool) (ω ω' : Fin 3) (W : Bool → Will) (h : π i ω = π i ω') :
    act i ω W = act i ω' W := by
  cases i
  · rfl
  · simp only [π, ite_true] at h
    have h' : decide (ω ≠ 2) = decide (ω' ≠ 2) := by
      simp only [decide_not, h]
    simp only [act, ite_true, h']

theorem fit_W₀ : fit W₀ = {ω | ω ≠ 2} := by
  ext ω
  simp only [fit, Set.mem_ofPred_eq]
  revert ω
  decide

/-- 43.THM1 (revised in 47): at state `0`,
* J1: the outcome fits;
* J3: had either party's will been any other will (the other's fixed), the outcome would still have
  fitted whenever the new agreement set is non-empty (tested non-vacuously: "either" leaves it
  non-empty);
* cross-responsiveness (the rest of J3′): had either party's will been different, the other's act
  would have been different;
* J4: each knows fit;
* the wills are the same;
yet fit is not common knowledge. -/
theorem gj_without_ck :
    (0 : Fin 3) ∈ fit W₀ ∧
    (∀ i w, (∃ x, x ∈ A (Function.update W₀ i w)) →
      (fun j => act j 0 (Function.update W₀ i w)) ∈ A (Function.update W₀ i w)) ∧
    (∀ i, ∃ w, act (!i) 0 (Function.update W₀ i w) ≠ act (!i) 0 W₀) ∧
    (0 : Fin 3) ∈ E (C := fun _ => Bool) π (fit W₀) ∧
    W₀ true = W₀ false ∧
    (0 : Fin 3) ∉ CK (C := fun _ => Bool) π (fit W₀) := by
  have h := nonnested_no_ck
  simp only at h
  rw [fit_W₀]
  exact ⟨by decide, by decide, by decide, h.1, rfl, h.2⟩

/-- J3 is not vacuous here: changing Ann's will to "either" keeps the agreement set non-empty. -/
theorem j3_nonvacuous : ∃ x, x ∈ A (Function.update W₀ true .either) := ⟨fun _ => true, by decide⟩

end Witness
end Agree
