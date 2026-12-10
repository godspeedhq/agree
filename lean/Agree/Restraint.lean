/-
Agree.Restraint — stage 29: can restraint emerge from relationships?

Informal sources: 29.DEF2, 29.THM2–THM4.

Setting: an agent with an evaluation `u`, a capability set `cap` (what it can bring about), and a
relational constraint `K` (the outcomes acceptable to those it is committed to). Its *derived will* is:
the best it can do, by its own evaluation, among what it can do and its commitments allow. No
first-order will is given as a separate primitive here.
-/
import Mathlib.Order.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

namespace Agree

variable {X α : Type*} [Preorder α]

/-- 29.DEF2: the derived will. -/
def derivedWill (u : X → α) (cap K : Set X) : Set X :=
  {x | x ∈ cap ∩ K ∧ ∀ y ∈ cap ∩ K, u y ≤ u x}

/-- 29.THM2(a) (no commitment, no restraint): with no relational constraint, everything in the derived
will is best among all one can do. Nothing better is ever refused. -/
theorem no_restraint_without_commitment (u : X → α) (cap : Set X) {x : X}
    (hx : x ∈ derivedWill u cap Set.univ) : ∀ y ∈ cap, u y ≤ u x := by
  intro y hy
  exact hx.2 y ⟨hy, Set.mem_univ y⟩

/-- 29.THM2(b) (restraint from a commitment): if the uniquely best thing one can do is excluded by a
commitment to others, the derived will refuses it, and every outcome it accepts is strictly worse by
one's own evaluation. The restraint is costly, and its only source is the relational constraint. -/
theorem restraint_from_commitment (u : X → α) (cap K : Set X) {t : X}
    (htop : ∀ y ∈ cap, y ≠ t → u y < u t) (ht : t ∉ K) {x : X} (hx : x ∈ derivedWill u cap K) :
    x ≠ t ∧ u x < u t := by
  have hxt : x ≠ t := fun h => ht (h ▸ hx.1.2)
  exact ⟨hxt, htop x hx.1.1 hxt⟩

/-- 29.THM3 (Padoa pair): the commitment is not definable from evaluation, capability and the others'
wills. Same `u`, same `cap`, same acceptable set `K` of the others; the agent is committed to them in
one model and not in the other; the derived wills differ. -/
theorem commitment_not_definable :
    let u : Bool → ℕ := fun b => if b then 1 else 0
    let cap : Set Bool := Set.univ
    let K : Set Bool := {false}
    derivedWill u cap K ≠ derivedWill u cap Set.univ := by
  intro u cap K
  intro h
  have hmem : true ∈ derivedWill u cap Set.univ := by
    refine ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, fun y _ => ?_⟩
    cases y <;> simp [u]
  rw [← h] at hmem
  simp [derivedWill, K] at hmem

-- 29.THM4 ("the chosen act is available") is a structural law of the tree, not a theorem with
-- content: stating it in Lean would only restate the type of a choice. It is recorded in the notes.

end Agree
