import Mathlib

/-!
Stage 70: reputation (63.OPEN2). One committed party `i`, one relier `j`, rounds 0,1,2,…, discount δ.
Each round `j` relies or not. If relied on, `i` performs (stage value `r`) or breaches
(`r + g`). If not relied on, `i` gets 0. `j`'s rule is mechanical (63's belief): `j` relies
while `j` expects performance.
-/

namespace Agree.Reputation

open Finset

/-- Discounted value of `n` rounds of reliance starting next round: Σ_{s=1}^{n} δ^s r. -/
noncomputable def lost (r δ : ℝ) (n : ℕ) : ℝ := ∑ s ∈ range n, δ ^ (s + 1) * r

/-- Window comparison. A breach now, followed by `m` rounds without reliance, and then a
return to the same path, differs from performing throughout only on rounds 0..m:
performing gives `r + lost m`, breaching gives `r + g`. -/
theorem window_gain (r g δ : ℝ) (m : ℕ) :
    (r + g) - (r + lost r δ m) = g - lost r δ m := by ring

/-- Longer withdrawal deters more (for `δ ≥ 0`, `r ≥ 0`). -/
theorem lost_mono {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) {m n : ℕ} (h : m ≤ n) :
    lost r δ m ≤ lost r δ n := by
  unfold lost
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => mul_nonneg (pow_nonneg hδ _) hr)

/-- Grim case (63.COR1: `j` entertains only "perfect" and "unreliable"; one breach ends
reliance forever). Perform-forever value `r/(1-δ)`; first breach at round `T` gives
Σ_{t<T} δ^t r + δ^T (r+g). The difference is `δ^T · (δ r/(1-δ) - g)`. -/
noncomputable def breachAt (r g δ : ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ range T, δ ^ t * r) + δ ^ T * (r + g)

theorem geo (r δ : ℝ) (T : ℕ) :
    (∑ t ∈ range T, δ ^ t * r) * (1 - δ) = (1 - δ ^ T) * r := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

theorem perform_minus_breach {r g δ : ℝ} (hδ : δ < 1) (T : ℕ) :
    r / (1 - δ) - breachAt r g δ T = δ ^ T * (δ * (r / (1 - δ)) - g) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  set q := r / (1 - δ) with hqdef
  have hq : r = q * (1 - δ) := by rw [hqdef]; field_simp
  have hS : (∑ t ∈ range T, δ ^ t * r) = (1 - δ ^ T) * q := by
    apply mul_right_cancel₀ h1
    rw [geo, hq]; ring
  unfold breachAt
  rw [hS, hq]; ring

/-- THM (self-enforcement, grim). With `0 ≤ δ < 1`, performing forever is at least as good
as every "first breach at round T" plan iff `δ · r/(1-δ) ≥ g`: discounted value of `j`'s
continued reliance covers the one-time gain. -/
theorem self_enforcing_iff {r g δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    (∀ T, breachAt r g δ T ≤ r / (1 - δ)) ↔ g ≤ δ * (r / (1 - δ)) := by
  constructor
  · intro h
    have := perform_minus_breach (r := r) (g := g) hδ 0
    have h0 := h 0
    simp at this
    linarith
  · intro hg T
    have := perform_minus_breach (r := r) (g := g) hδ T
    have : 0 ≤ δ ^ T * (δ * (r / (1 - δ)) - g) :=
      mul_nonneg (pow_nonneg hδ0 _) (by linarith)
    linarith

/-- Finite horizon `N ≥ 1`, mechanical `j`: breaching in the last round beats performing
throughout whenever `g > 0` and `δ > 0`. Reputation cannot sustain the last round. -/
theorem endgame (r g δ : ℝ) (N : ℕ) (hg : 0 < g) (hδ : 0 < δ) :
    (∑ t ∈ range (N + 1), δ ^ t * r) <
      (∑ t ∈ range N, δ ^ t * r) + δ ^ N * (r + g) := by
  rw [Finset.sum_range_succ]
  nlinarith [pow_pos hδ N]

/-- Unobserved breach (60.THM2): if `j` cannot distinguish breach from performance, its
reliance, hence `i`'s continuation value `W`, is the same after either. Then breaching
gains exactly `g`: no reputational deterrence. -/
theorem unobserved (r g W : ℝ) (hg : 0 < g) : r + W < (r + g) + W := by linarith

/-- Public observation among `n` reliers, each worth `r` per round: grim deterrence scales
with `n` (condition `g ≤ δ n r/(1-δ)`); private observation keeps the pairwise condition. -/
theorem public_scales {r g δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (n : ℕ) :
    (∀ T, breachAt (n * r) g δ T ≤ (n * r) / (1 - δ)) ↔ g ≤ δ * (n * r / (1 - δ)) :=
  self_enforcing_iff hδ0 hδ

/-- Non-vacuous: δ = 1/2, r = 1 gives value of continued reliance 1; g = 1 is deterred,
g = 2 is not. -/
example : (∀ T, breachAt 1 1 (1/2) T ≤ 1 / (1 - 1/2)) ∧
    ¬ (∀ T, breachAt 1 2 (1/2) T ≤ 1 / (1 - 1/2)) := by
  constructor
  · exact (self_enforcing_iff (by norm_num) (by norm_num)).2 (by norm_num)
  · rw [self_enforcing_iff (by norm_num) (by norm_num)]; norm_num

end Agree.Reputation
