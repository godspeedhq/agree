/-
Agree.Freedoms — stage 34: the five freedoms of 21.DEF1, in a one-step model.

Informal sources: 21.DEF1, 21.THM1, 31.REV3, 31.OPEN2, 31.OPEN4. Formalised in notes/34.

Modelling choice. One moment, two agents (i and another). Histories through the moment are pairs of
bits: i's cell is the first bit, the other agent's the second (IA holds, no nature). Every label at
the successors is compared with i's current value, written `false`:
* `τ` gives the act type of each of i's cells;
* `pref` is i's evaluation at each successor;
* `will` is i's will at each successor;
* `W` is the shared will at each successor;
* `allowed` marks the cells i's commitments permit.
Ownership (07.ASM2) is respected in `model`: i's evaluation and will depend only on i's own cell.
Only the shared will `W` depends on both agents' cells.
-/
import Mathlib.Tactic

namespace Agree
namespace Freedoms

/-- A one-step model of 21.DEF1's ingredients. -/
structure OneStep where
  τ : Bool → Bool
  pref : Bool × Bool → Bool
  will : Bool × Bool → Bool
  W : Bool × Bool → Bool
  allowed : Bool → Bool

/-- F-act: two cells of i with different act types. -/
abbrev FAct (M : OneStep) : Prop := ∃ k k', M.τ k ≠ M.τ k'

/-- F-pref: some reachable successor has a different evaluation. -/
abbrev FPref (M : OneStep) : Prop := ∃ s, M.pref s ≠ false

/-- F-will-alone: some cell of i guarantees a different will, whatever the other agent does. -/
abbrev FWillAlone (M : OneStep) : Prop := ∃ k, ∀ s : Bool × Bool, s.1 = k → M.will s ≠ false

/-- F-will-joint: the group can reach a different shared will, and i cannot guarantee it alone. -/
abbrev FWillJoint (M : OneStep) : Prop :=
  (∃ s, M.W s ≠ false) ∧ ¬ ∃ k, ∀ s : Bool × Bool, s.1 = k → M.W s ≠ false

/-- F-open: F-will-alone through a cell that i's commitments allow. -/
abbrev FOpen (M : OneStep) : Prop :=
  ∃ k, M.allowed k = true ∧ ∀ s : Bool × Bool, s.1 = k → M.will s ≠ false

/-- The definitional dependence of 21.THM1. -/
theorem fOpen_willAlone (M : OneStep) : FOpen M → FWillAlone M :=
  fun ⟨k, _, hk⟩ => ⟨k, hk⟩

/-- A model with each freedom switched by its own parameter. -/
def model (a p wa wj o : Bool) : OneStep where
  τ k := a && k
  pref s := p && s.1
  will s := wa && s.1
  W s := wj && s.1 && s.2
  allowed k := o || !k

/-- 34.THM1 (full independence on one matter). Every combination of the five freedoms that respects
F-open ⇒ F-will-alone occurs, in one model, at one moment, on one matter. There are 24 such
combinations. -/
theorem all_combinations :
    ∀ a p wa wj o : Bool, (o = true → wa = true) →
      ((FAct (model a p wa wj o) ↔ a = true) ∧
       (FPref (model a p wa wj o) ↔ p = true) ∧
       (FWillAlone (model a p wa wj o) ↔ wa = true) ∧
       (FWillJoint (model a p wa wj o) ↔ wj = true) ∧
       (FOpen (model a p wa wj o) ↔ o = true)) := by
  unfold model
  decide

end Freedoms
end Agree
