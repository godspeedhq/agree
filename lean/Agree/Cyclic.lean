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

/-! ### (A′) A binary clique gadget (stage 42): "exactly one of us says yes" -/

section Binary

variable {N : Type*} [DecidableEq N]

/-- The number of parties in `S` saying yes. -/
def yes (S : Finset N) (t : N → Bool) : ℕ := (S.filter (fun u => t u = true)).card

/-- The will of `C \ {v}`: exactly one of us says yes. -/
def oneWill (C : Finset N) (v : N) : Set (N → Bool) := {t | yes (C.erase v) t = 1}

omit [DecidableEq N] in
theorem yes_congr {S : Finset N} {t u : N → Bool} (h : ∀ w ∈ S, t w = u w) : yes S t = yes S u := by
  unfold yes
  congr 1
  exact Finset.filter_congr fun w hw => by rw [h w hw]

theorem yes_insert {S : Finset N} {a : N} (ha : a ∉ S) (t : N → Bool) :
    yes (insert a S) t = yes S t + (if t a = true then 1 else 0) := by
  unfold yes
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
  · simp

/-- 42.THM1(a): the projection of "exactly one of `C \ {v}`" onto a set `S` missing a member `u` of
`C \ {v}` is "at most one yes among `(C \ {v}) ∩ S`"; in particular it depends only on that count. -/
theorem oneWill_proj (C : Finset N) (v : N) {S : Set N} {u : N} (hu : u ∈ C.erase v) (huS : u ∉ S)
    [DecidablePred (· ∈ S)] (t : N → Bool) :
    t ∈ proj S (oneWill C v) ↔ yes ((C.erase v).filter (· ∈ S)) t ≤ 1 := by
  classical
  set D := C.erase v
  set A := D.filter (· ∈ S)
  set B := D.filter (· ∉ S)
  have hD : D = A ∪ B := (Finset.filter_union_filter_not_eq (· ∈ S) D).symm
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hyes : ∀ t', yes D t' = yes A t' + yes B t' := fun t' => by
    unfold yes; rw [hD, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hAB
  have huB : u ∈ B := Finset.mem_filter.mpr ⟨hu, huS⟩
  constructor
  · rintro ⟨w, hw, hag⟩
    have h1 : yes A t = yes A w := yes_congr fun x hx => hag x (Finset.mem_filter.mp hx).2
    have hw' : yes D w = 1 := hw
    have := hyes w
    omega
  · intro h
    -- set everyone outside S to "no", except `u`, who says yes iff nobody in A does
    let w : N → Bool := fun x => if x ∈ S then t x else (x = u && decide (yes A t = 0))
    refine ⟨w, ?_, fun x hx => by simp [w, hx]⟩
    have hA : yes A w = yes A t := yes_congr fun x hx => by simp [w, (Finset.mem_filter.mp hx).2]
    have hB : yes B w = if yes A t = 0 then 1 else 0 := by
      have hBe : B = insert u (B.erase u) := (Finset.insert_erase huB).symm
      rw [hBe, yes_insert (Finset.notMem_erase u B)]
      have h0 : yes (B.erase u) w = 0 := by
        unfold yes
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        have hxS : x ∉ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
        have hxu : x ≠ u := Finset.ne_of_mem_erase hx
        simp [w, hxS, hxu]
      have hwu : w u = decide (yes A t = 0) := by simp [w, huS]
      rw [h0, hwu]
      by_cases hz : yes A t = 0 <;> simp [hz]
    simp only [oneWill, Set.mem_ofPred_eq]
    rw [hyes, hA, hB]
    split_ifs <;> omega

/-- 42.THM1(a′): the binary clique gadget is locally consistent: two group wills project onto their
common parties as the same set ("at most one yes among `C \ {v, w}`"). -/
theorem oneWill_locally_consistent (C : Finset N) {v w : N} (hv : v ∈ C) (hw : w ∈ C)
    (hvw : v ≠ w) :
    proj ((↑(C.erase v) : Set N) ∩ ↑(C.erase w)) (oneWill C v) =
      proj ((↑(C.erase v) : Set N) ∩ ↑(C.erase w)) (oneWill C w) := by
  classical
  ext t
  rw [oneWill_proj C v (u := w) (Finset.mem_erase.mpr ⟨hvw.symm, hw⟩) (fun h => by simp at h),
    oneWill_proj C w (u := v) (Finset.mem_erase.mpr ⟨hvw, hv⟩) (fun h => by simp at h)]
  have : (C.erase v).filter (· ∈ (↑(C.erase v) : Set N) ∩ ↑(C.erase w)) =
      (C.erase w).filter (· ∈ (↑(C.erase v) : Set N) ∩ ↑(C.erase w)) := by
    ext x
    simp only [Finset.mem_filter, Set.mem_inter_iff, Finset.mem_coe]
    tauto
  rw [this]

/-- 42.THM1(b): with at least three parties, no joint outcome gives exactly one yes in every group of
all-but-one. -/
theorem oneWill_no_joint (C : Finset N) (hC : 3 ≤ C.card) :
    ¬ ∃ t : N → Bool, ∀ v ∈ C, t ∈ oneWill C v := by
  rintro ⟨t, ht⟩
  by_cases h0 : ∃ a ∈ C, t a = true
  · obtain ⟨a, ha, hta⟩ := h0
    -- the group without `a` has exactly one yes, `b`; then the group without some third party `c`
    -- contains both `a` and `b`
    have h1 := ht a ha
    simp only [oneWill, Set.mem_ofPred_eq, yes, Finset.card_eq_one] at h1
    obtain ⟨b, hb⟩ := h1
    have hbm : b ∈ (C.erase a).filter (fun u => t u = true) := hb ▸ Finset.mem_singleton_self b
    obtain ⟨hbC, htb⟩ := Finset.mem_filter.mp hbm
    have hba : b ≠ a := Finset.ne_of_mem_erase hbC
    have hbC' : b ∈ C := Finset.mem_of_mem_erase hbC
    obtain ⟨c, hcC, hca, hcb⟩ : ∃ c ∈ C, c ≠ a ∧ c ≠ b := by
      by_contra hn
      push Not at hn
      have : C ⊆ {a, b} := fun x hx => by
        by_cases hxa : x = a
        · simp [hxa]
        · simp [hn x hx hxa]
      have := Finset.card_le_card this
      have := Finset.card_le_two (a := a) (b := b)
      omega
    have h2 := ht c hcC
    simp only [oneWill, Set.mem_ofPred_eq, yes] at h2
    have hsub : ({a, b} : Finset N) ⊆ (C.erase c).filter (fun u => t u = true) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hca.symm, ha⟩, hta⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hcb.symm, hbC'⟩, htb⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hba.symm] at this
    omega
  · push Not at h0
    obtain ⟨v, hv⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := ht v hv
    simp only [oneWill, Set.mem_ofPred_eq, yes] at h1
    have : (C.erase v).filter (fun u => t u = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx => by simp [h0 x (Finset.mem_of_mem_erase hx)]
    rw [this] at h1
    simp at h1

end Binary

/-- 41.THM1, instance: the case where 28's parity attempt failed. Four parties, the four groups of three, values
mod 3, targets `(1, 0, 0, 0)`: locally consistent, no joint outcome. -/
theorem k43_no_joint :
    ¬ ∃ t : Fin 4 → ZMod 3, ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      t ∈ sumWill (m := 3) Finset.univ (fun v => if v = 0 then 1 else 0) v := by
  exact clique_no_joint (N := Fin 4) Finset.univ (fun v => if v = 0 then 1 else 0) (by decide)

/-- 42.COR1: the four-party case with two values: each group of three wills "exactly one of us says
yes". Locally consistent, no joint outcome. -/
theorem k43_binary_no_joint :
    ¬ ∃ t : Fin 4 → Bool, ∀ v ∈ (Finset.univ : Finset (Fin 4)), t ∈ oneWill Finset.univ v :=
  oneWill_no_joint _ (by decide)

end Cyclic
end Agree
