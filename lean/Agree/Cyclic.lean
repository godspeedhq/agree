/-
Agree.Cyclic — stage 41: the two gadgets that settle 28.CONJ1.

28.CONJ1: for every cyclic (non-α-acyclic) pattern of groups, some locally consistent family of
group wills (BFMY pairwise consistency, 28.DEF1 LK) has no joint outcome. By BFMY's equivalence
"acyclic ⇔ conformal and chordal" (imported, 28.REF1), a cyclic pattern either has a chordless cycle
of length ≥ 4 in its primal graph, or a clique not contained in any group. This file builds the
family for each case, in the cylinder representation of `Agree.Gluing`:

* (A) clique gadget: parties `C` (k ≥ 3 of them), values `ZMod (k - 1)`; for each `v ∈ C` the
  group `C \ {v}` wills "the sum of our values is `b v`". Locally consistent; no joint outcome when
  `∑ b ≠ 0`. With k = 4 this is the case where 28's parity attempt failed (mod 2 does not work there;
  mod 3 does).
* (B) cycle gadget: parties `ZMod k` (k ≥ 3), consecutive pairs `{i, i+1}` will
  "`t (i+1) = t i + d i`" over any additive group; no joint outcome when `∑ d ≠ 0`.
-/
import Agree.Gluing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Agree
namespace Cyclic

open Finset

/-! ### (A) The clique gadget -/

section Clique

variable {N : Type*} [DecidableEq N] {m : ℕ}

/-- The will of the group `C \ {v}`: the sum of its values is `b v`. -/
def sumWill (C : Finset N) (b : N → ZMod m) (v : N) : Set (N → ZMod m) :=
  {t | ∑ u ∈ C.erase v, t u = b v}

theorem sumWill_cyl (C : Finset N) (b : N → ZMod m) (v : N) :
    Cyl (↑(C.erase v) : Set N) (sumWill C b v) := by
  intro t u h ht
  simp only [sumWill, Set.mem_ofPred_eq] at ht ⊢
  rw [← ht]
  exact (Finset.sum_congr rfl fun w hw => (h w hw).symm)

/-- If the set `S` misses some member `u` of the group, the will projects onto `S` as "anything". -/
theorem sumWill_proj_univ (C : Finset N) (b : N → ZMod m) (v : N) {S : Set N} {u : N}
    (hu : u ∈ C.erase v) (huS : u ∉ S) : proj S (sumWill C b v) = Set.univ := by
  ext t
  simp only [proj, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨t + Pi.single u (b v - ∑ w ∈ C.erase v, t w), ?_, fun n hn => ?_⟩
  · simp only [sumWill, Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_pi_single', hu, ite_true]
    ring
  · have hne : n ≠ u := fun h => huS (h ▸ hn)
    simp [hne]

/-- 41.THM1(a): the clique gadget is locally consistent. Any two of its group wills have the same
projection (everything) onto their common parties. -/
theorem clique_locally_consistent (C : Finset N) (b : N → ZMod m) {v w : N} (hv : v ∈ C)
    (hw : w ∈ C) (hvw : v ≠ w) :
    proj ((↑(C.erase v) : Set N) ∩ ↑(C.erase w)) (sumWill C b v) =
      proj ((↑(C.erase v) : Set N) ∩ ↑(C.erase w)) (sumWill C b w) := by
  rw [sumWill_proj_univ C b v (u := w) (Finset.mem_erase.mpr ⟨hvw.symm, hw⟩)
      (fun h => by simp at h),
    sumWill_proj_univ C b w (u := v) (Finset.mem_erase.mpr ⟨hvw, hv⟩)
      (fun h => by simp at h)]

/-- 41.THM1(b): with `k = |C|` and values mod `k - 1`, if the targets do not sum to zero, no joint
outcome satisfies every group's will. Summing all the equations gives `(k - 1) · S = ∑ b`. -/
theorem clique_no_joint (C : Finset N) (b : N → ZMod (C.card - 1)) (hb : ∑ v ∈ C, b v ≠ 0) :
    ¬ ∃ t : N → ZMod (C.card - 1), ∀ v ∈ C, t ∈ sumWill C b v := by
  rintro ⟨t, ht⟩
  apply hb
  have hC : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hb Finset.sum_empty
  have key : ∑ v ∈ C, b v = ∑ v ∈ C, ((∑ u ∈ C, t u) - t v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← ht v hv]
    exact Finset.sum_erase_eq_sub hv
  rw [key, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hk : ((C.card : ℕ) : ZMod (C.card - 1)) = 1 := by
    have h1 : 1 ≤ C.card := Finset.card_pos.mpr hC
    have e : ((C.card - 1 : ℕ) : ZMod (C.card - 1)) = (C.card : ZMod (C.card - 1)) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    have z := ZMod.natCast_self (C.card - 1)
    rw [e] at z
    exact sub_eq_zero.mp z
  rw [hk, one_mul, sub_self]

end Clique

/-! ### (B) The cycle gadget -/

section Cycle

variable {k : ℕ} [NeZero k] {G : Type*} [AddCommGroup G]

/-- The will of the pair `{i, i+1}`: `t (i+1) = t i + d i`. -/
def stepWill (d : ZMod k → G) (i : ZMod k) : Set (ZMod k → G) := {t | t (i + 1) = t i + d i}

omit [NeZero k] in
/-- 41.THM2(b): if the steps do not sum to zero, no joint outcome satisfies every pair's will.
Going once round the cycle, the differences telescope to zero. -/
theorem cycle_no_joint [Fintype (ZMod k)] (d : ZMod k → G) (hd : ∑ i, d i ≠ 0) :
    ¬ ∃ t : ZMod k → G, ∀ i, t ∈ stepWill d i := by
  rintro ⟨t, ht⟩
  apply hd
  have h1 : ∑ i, d i = ∑ i, (t (i + 1) - t i) :=
    Finset.sum_congr rfl fun i _ => by rw [ht i]; abel
  rw [h1, Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

omit [NeZero k] in
/-- If `S` misses `i + 1`, the pair's will projects onto `S` as everything. -/
theorem stepWill_proj_univ_succ (d : ZMod k → G) (i : ZMod k) (hk : (1 : ZMod k) ≠ 0)
    {S : Set (ZMod k)} (hS : i + 1 ∉ S) : proj S (stepWill d i) = Set.univ := by
  classical
  ext t
  simp only [proj, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨Function.update t (i + 1) (t i + d i), ?_, fun n hn => ?_⟩
  · have hne : i ≠ i + 1 := fun h => hk (by
      have := congrArg (· - i) h
      simp only [add_sub_cancel_left, sub_self] at this
      exact this.symm)
    simp [stepWill, Function.update_of_ne hne]
  · have hne : n ≠ i + 1 := fun h => hS (h ▸ hn)
    simp [Function.update_of_ne hne]

omit [NeZero k] in
/-- If `S` misses `i`, the pair's will projects onto `S` as everything. -/
theorem stepWill_proj_univ_self (d : ZMod k → G) (i : ZMod k) (hk : (1 : ZMod k) ≠ 0)
    {S : Set (ZMod k)} (hS : i ∉ S) : proj S (stepWill d i) = Set.univ := by
  classical
  ext t
  simp only [proj, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨Function.update t i (t (i + 1) - d i), ?_, fun n hn => ?_⟩
  · have hne : i + 1 ≠ i := fun h => hk (by
      have := congrArg (· - i) h
      simp only [add_sub_cancel_left, sub_self] at this
      exact this)
    simp [stepWill, Function.update_of_ne hne]
  · have hne : n ≠ i := fun h => hS (h ▸ hn)
    simp [Function.update_of_ne hne]

omit [NeZero k] in
/-- 41.THM2(a): on a cycle of length at least 3, two different pairs share at most one party, and
each pair's will projects onto that as everything: the family is locally consistent. -/
theorem cycle_locally_consistent (hk3 : 3 ≤ k) (d : ZMod k → G) {i j : ZMod k} (hij : i ≠ j) :
    proj ({i, i + 1} ∩ {j, j + 1}) (stepWill d i) = proj ({i, i + 1} ∩ {j, j + 1}) (stepWill d j) := by
  have h1 : (1 : ZMod k) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 k).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  have h2 : (2 : ZMod k) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 k).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  -- Some party of pair i is outside pair j, and vice versa.
  have hi : i ∉ ({j, j + 1} : Set (ZMod k)) ∨ i + 1 ∉ ({j, j + 1} : Set (ZMod k)) := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨hA, hB⟩ := hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with hA | hA
    · exact hij hA
    · rcases hB with hB | hB
      · exact h2 (by linear_combination hB - hA)
      · exact h1 (by linear_combination hB - hA)
  have hj : j ∉ ({i, i + 1} : Set (ZMod k)) ∨ j + 1 ∉ ({i, i + 1} : Set (ZMod k)) := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨hA, hB⟩ := hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with hA | hA
    · exact hij hA.symm
    · rcases hB with hB | hB
      · exact h2 (by linear_combination hB - hA)
      · exact h1 (by linear_combination hB - hA)
  have hL : proj ({i, i + 1} ∩ {j, j + 1}) (stepWill d i) = Set.univ := by
    rcases hi with hi | hi
    · exact stepWill_proj_univ_self d i h1 (fun h => hi h.2)
    · exact stepWill_proj_univ_succ d i h1 (fun h => hi h.2)
  have hR : proj ({i, i + 1} ∩ {j, j + 1}) (stepWill d j) = Set.univ := by
    rcases hj with hj | hj
    · exact stepWill_proj_univ_self d j h1 (fun h => hj h.1)
    · exact stepWill_proj_univ_succ d j h1 (fun h => hj h.1)
  rw [hL, hR]

end Cycle

/-- 41.COR1: the case where 28's parity attempt failed. Four parties, the four groups of three, values
mod 3, targets `(1, 0, 0, 0)`: locally consistent, no joint outcome. -/
theorem k43_no_joint :
    ¬ ∃ t : Fin 4 → ZMod 3, ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      t ∈ sumWill (m := 3) Finset.univ (fun v => if v = 0 then 1 else 0) v := by
  exact clique_no_joint (N := Fin 4) Finset.univ (fun v => if v = 0 then 1 else 0) (by decide)

end Cyclic
end Agree
