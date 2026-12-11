/-
Agree.Primitives — stage 25: are the primitives irreducible?

Informal sources: 25.THM1–THM6; 20.THM1, 20.THM4.

Method: Padoa's method. If a notion N were definable from primitives A, then any two models that agree
on A would agree on N. So a pair of models agreeing on A and disagreeing on N shows that N is not
definable from A. `padoa` states this. Its content is elementary; what matters is the choice of pairs.
-/
import Mathlib.Order.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

namespace Agree

/-- Padoa's method, in function form: a notion `N` that factors through primitives `A` takes equal
values on models with equal primitives. Contrapositive: one separating pair refutes definability. -/
theorem padoa {M A N : Type*} (prim : M → A) (notion : M → N)
    (hdef : ∃ F : A → N, ∀ m, notion m = F (prim m)) :
    ∀ m m', prim m = prim m' → notion m = notion m' := by
  obtain ⟨F, hF⟩ := hdef
  intro m m' h
  rw [hF m, hF m', h]

theorem not_definable_of_pair {M A N : Type*} (prim : M → A) (notion : M → N) (m m' : M)
    (hA : prim m = prim m') (hN : notion m ≠ notion m') :
    ¬ ∃ F : A → N, ∀ m, notion m = F (prim m) :=
  fun hdef => hN (padoa prim notion hdef m m' hA)

/-! ### Will and evaluation: one material, two roles (20.THM1, 20.THM4) -/

variable {X α : Type*} [Preorder α]

/-- A will `L` is *upward closed* for evaluation `u` if whatever is valued at least as highly as an
accepted outcome is also accepted. 20.THM1: the threshold construction yields exactly such sets. -/
def UpwardFor (u : X → α) (L : Set X) : Prop := ∀ x y, x ∈ L → u x ≤ u y → y ∈ L

/-- Threshold wills are upward closed. -/
theorem threshold_upward (u : X → α) (t : α) : UpwardFor u {x | t ≤ u x} :=
  fun _ _ hx hxy => le_trans hx hxy

/-- 20.THM1 (costly restraint is inexpressible by thresholds). If `a` is accepted, `b` is valued at
least as highly, and `b` is refused, no threshold of `u` gives this will. -/
theorem restraint_not_threshold (u : X → α) (L : Set X) {a b : X}
    (ha : a ∈ L) (hb : b ∉ L) (hab : u a ≤ u b) : ¬ ∃ t, L = {x | t ≤ u x} := by
  rintro ⟨t, rfl⟩
  exact hb (threshold_upward u t a b ha hab)

/-- 20.THM4 (an evaluation is recovered from its chain of threshold sets). Whether `y` is valued at
least as highly as `x` is decided by the threshold sets alone: one material, sets of outcomes. -/
theorem le_iff_thresholds (u : X → α) (x y : X) :
    u x ≤ u y ↔ ∀ t, x ∈ {z | t ≤ u z} → y ∈ {z | t ≤ u z} := by
  constructor
  · intro h t hx
    exact le_trans hx h
  · intro h
    exact h (u x) le_rfl

/-! ### Neither role determines the other (Padoa pairs) -/

/-- The same evaluation is compatible with two different wills: the will is not definable from the
evaluation. (The witness uses a constant evaluation; upward closure is not imposed here; see 91, F5a.) -/
theorem will_not_from_evaluation :
    ¬ ∃ F : (Bool → ℕ) → Set Bool,
      ∀ m : (Bool → ℕ) × Set Bool, m.2 = F m.1 := by
  intro ⟨F, hF⟩
  have h1 := hF (fun _ => 0, Set.univ)
  have h2 := hF (fun _ => 0, ∅)
  have : (Set.univ : Set Bool) = ∅ := h1.trans h2.symm
  exact Set.univ_nonempty.ne_empty this

/-- The same will is compatible with two opposite evaluations: the evaluation is not definable from
the will. Both models below accept `{true, false}`; they rank the outcomes oppositely. -/
theorem evaluation_not_from_will :
    ¬ ∃ F : Set Bool → (Bool → ℕ),
      ∀ m : Set Bool × (Bool → ℕ), m.2 = F m.1 := by
  intro ⟨F, hF⟩
  have h1 := hF (Set.univ, fun b => if b then 1 else 0)
  have h2 := hF (Set.univ, fun b => if b then 0 else 1)
  have := congrFun (h1.trans h2.symm) true
  simp at this

/-! ### Knowledge is not will: factivity

Both are sets of histories (one material). What separates the roles is a *law*: knowledge is factive
(the actual history lies in every known set); will is not (a breach is an actual history outside the
will). Hence no role-preserving translation of wills into knowledge exists. -/

-- No theorem is stated here: "a will excluding the actual history is not factive" would only restate
-- its hypothesis. The separation is a matter of which laws each role obeys (25.THM3), recorded in
-- the notes rather than dressed up as a theorem.

end Agree
