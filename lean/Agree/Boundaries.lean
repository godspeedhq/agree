/-
Agree.Boundaries — stage 31: boundary conditions found by adversarial review.

Informal sources: 31.REV1–REV3; 11.THM6; 09.DEF1.
-/
import Agree.Profiles
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Real.Archimedean

namespace Agree

/-! ### Vacuity: the agreement set of no parties -/

/-- With no parties, the agreement set is every outcome: "everything is agreed". The 09 notion of
agreement is vacuous here; the 23 notion (which requires distinct parties) excludes the case. -/
theorem agreementSet_no_parties {X : Type*} (P : Profile Empty X) : agreementSet P = Set.univ := by
  ext x
  simp [agreementSet]

/-- With one party, the agreement set is that party's will: "agreement" with oneself. -/
theorem agreementSet_one_party {X : Type*} (P : Profile Unit X) : agreementSet P = P () := by
  ext x
  simp only [agreementSet, Set.mem_iInter]
  exact ⟨fun h => h (), fun h i => by cases i; exact h⟩

/-! ### 11.THM6 (intervals on a line): finitely many closed intervals vs infinitely many open ones -/

/-- 11.THM6, finite closed case: finitely many closed intervals that meet two at a time all meet. -/
theorem closed_intervals_meet {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α]
    (a b : ι → α) (h : ∀ i j, (Set.Icc (a i) (b i) ∩ Set.Icc (a j) (b j)).Nonempty) :
    (⋂ i, Set.Icc (a i) (b i)).Nonempty := by
  -- the largest left end lies in every interval
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  refine ⟨a k, Set.mem_iInter.mpr fun i => ⟨hk i (Finset.mem_univ i), ?_⟩⟩
  obtain ⟨x, ⟨hk1, hk2⟩, ⟨hi1, hi2⟩⟩ := h k i
  exact le_trans hk1 hi2

/-- Boundary: infinitely many *open* intervals can meet two at a time and not all together.
`(0, 1/(n+1))` for every `n`. So 11.THM6 needs closedness or finiteness. -/
theorem open_intervals_fail :
    (∀ m n : ℕ, (Set.Ioo (0 : ℝ) (1 / (m + 1)) ∩ Set.Ioo 0 (1 / (n + 1))).Nonempty) ∧
    (⋂ n : ℕ, Set.Ioo (0 : ℝ) (1 / (n + 1))) = ∅ := by
  refine ⟨fun m n => ?_, ?_⟩
  · refine ⟨1 / (m + n + 2), ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    · apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  · ext x
    simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : 0 < x
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, fun h => absurd h.2 (not_lt.mpr hn.le)⟩
    · exact ⟨0, fun h => hx h.1⟩

/-- Boundary: closedness alone does not rescue the infinite case. The closed half-lines `[n, ∞)` meet
two at a time and have nothing in common. What the infinite case needs is boundedness (compactness). -/
theorem closed_halflines_fail :
    (∀ m n : ℕ, (Set.Ici (m : ℝ) ∩ Set.Ici (n : ℝ)).Nonempty) ∧
    (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
  refine ⟨fun m n => ⟨max (m : ℝ) n, Set.mem_Ici.mpr (le_max_left _ _), Set.mem_Ici.mpr (le_max_right _ _)⟩, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn⟩

end Agree
