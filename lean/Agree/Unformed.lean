/-
Unformed relationships (59.OPEN3): deterministic dynamics on integer time, no first moment.
Stage 69 (59.OPEN3).
-/
import Mathlib.Tactic

namespace Agree.Unformed

variable {S : Type*}

/-- A history on integer time consistent with the one-step rule `f` ("each moment is the
response to the previous one"). No initial condition is imposed. -/
def Traj (f : S → S) (x : ℤ → S) : Prop := ∀ t, x (t + 1) = f (x t)

variable {f : S → S} {x y : ℤ → S}

theorem traj_iter (h : Traj f x) (t : ℤ) : ∀ n : ℕ, x (t + n) = f^[n] (x t)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← traj_iter h t n, ← h]
    push_cast; ring_nf

theorem traj_le (h : Traj f x) {s T : ℤ} (hs : s ≤ T) : x T = f^[(T - s).toNat] (x s) := by
  rw [← traj_iter h s]; congr 1; omega

/-- A repeated value gives a period from that time on. -/
theorem period_of_eq (h : Traj f x) {c d : ℤ} (_hcd : c ≤ d) (he : x c = x d) :
    ∀ u, c ≤ u → x (u + (d - c)) = x u := by
  intro u hu
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, u = c + n := ⟨(u - c).toNat, by omega⟩
  rw [show c + n + (d - c) = d + n by ring, traj_iter h d n, ← he, ← traj_iter h c n]

theorem periodic_shift_nat {a p : ℤ} (hp0 : 0 ≤ p) (hp : ∀ u, a ≤ u → x (u + p) = x u) :
    ∀ k : ℕ, ∀ u, a ≤ u → x (u + p * k) = x u := by
  intro k
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    have : a ≤ u + p * k := by have : (0:ℤ) ≤ p * k := by positivity
                               omega
    rw [show u + p * ((k + 1 : ℕ) : ℤ) = (u + p * k) + p by push_cast; ring, hp _ this, ih u hu]

theorem periodic_shift {a p : ℤ} (hp0 : 0 ≤ p) (hp : ∀ u, a ≤ u → x (u + p) = x u) :
    ∀ k : ℤ, 0 ≤ k → ∀ u, a ≤ u → x (u + p * k) = x u := by
  intro k hk u hu
  have := periodic_shift_nat hp0 hp k.toNat u hu
  rwa [Int.toNat_of_nonneg hk] at this

/-- Finite states: below any time `M` there is a window after which the history is periodic. -/
theorem window [Finite S] (h : Traj f x) (M : ℤ) :
    ∃ a p : ℤ, 0 < p ∧ a + p ≤ M ∧ ∀ u, a ≤ u → x (u + p) = x u := by
  obtain ⟨m1, m2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => x (M - m))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨M - m2, (M - m1) - (M - m2), by omega, by omega, ?_⟩
    exact period_of_eq h (by omega) heq.symm
  · refine ⟨M - m1, (M - m2) - (M - m1), by omega, by omega, ?_⟩
    exact period_of_eq h (by omega) heq

/-- THM U1 (recurrence into the past). Finite states, deterministic rule, integer time: whatever
state holds at `t` already held at some time at or before any given `N`. -/
theorem recur_past [Finite S] (h : Traj f x) (t N : ℤ) : ∃ s ≤ N, x s = x t := by
  obtain ⟨a, p, hp, hap, hper⟩ := window h (min t N)
  have hat : a ≤ t := by omega
  have hq : 0 ≤ (t - a) / p := Int.ediv_nonneg (by omega) hp.le
  have hdecomp := Int.emod_add_mul_ediv (t - a) p
  have hr0 := Int.emod_nonneg (t - a) hp.ne'
  have hr1 := Int.emod_lt_of_pos (t - a) hp
  refine ⟨a + (t - a) % p, by omega, ?_⟩
  have := periodic_shift hp.le hper ((t - a) / p) hq (a + (t - a) % p) (by omega)
  rw [← this]; congr 1; linarith

/-- THM U2 (no first moment for anything). No property of the state has a first moment. -/
theorem no_first_moment [Finite S] (h : Traj f x) (P : S → Prop) (t0 : ℤ) (ht : P (x t0)) :
    ∃ s < t0, P (x s) := by
  obtain ⟨s, hs, he⟩ := recur_past h t0 (t0 - 1)
  exact ⟨s, by omega, he ▸ ht⟩

/-- THM U3 (persistent implies fundamental). What holds from some time on holds at every time. -/
theorem persistent_fundamental [Finite S] (h : Traj f x) (P : S → Prop) (t0 : ℤ)
    (hP : ∀ s, t0 ≤ s → P (x s)) : ∀ t, P (x t) := by
  intro t
  obtain ⟨a, p, hp, hap, hper⟩ := window h t
  have k0 : (0 : ℤ) ≤ max 0 (t0 - t) := le_max_left _ _
  have := periodic_shift hp.le hper (max 0 (t0 - t)) k0 t (by omega)
  rw [← this]
  apply hP
  have : max 0 (t0 - t) ≤ p * max 0 (t0 - t) := by nlinarith
  have := le_max_right 0 (t0 - t)
  omega

/-- THM U4 (no anchor beyond any one moment). Two consistent histories that agree at one moment
agree at every moment, past included. -/
theorem backward_unique [Finite S] (hx : Traj f x) (hy : Traj f y) {t : ℤ} (he : x t = y t) :
    ∀ s, x s = y s := by
  intro s
  rcases le_total t s with hts | hst
  · rw [traj_le hx hts, traj_le hy hts, he]
  · obtain ⟨a, p, hp, hap, hper⟩ := window hx s
    obtain ⟨b, q, hq, hbq, hperq⟩ := window hy s
    set K := t - s
    have hK : 0 ≤ K := by omega
    have ex := periodic_shift hp.le hper (q * K) (by positivity) s (by omega)
    have ey := periodic_shift hq.le hperq (p * K) (by positivity) s (by omega)
    have hT : t ≤ s + p * (q * K) := by
      have hpq : 1 ≤ p * q := by nlinarith
      have : K ≤ p * (q * K) := by nlinarith [mul_le_mul_of_nonneg_right hpq hK]
      omega
    rw [← ex, ← ey, show s + q * (p * K) = s + p * (q * K) by ring,
      traj_le hx hT, traj_le hy hT, he]

/-! ### Examples: interdependent intentions on integer time -/

/-- Each intends now iff both intended a moment ago (joint conditioning). -/
def andCopy (p : Bool × Bool) : Bool × Bool := (p.1 && p.2, p.1 && p.2)

/-- THM U5. Under joint conditioning with no first moment the only consistent histories are
"always both intend" and "never anyone intends". The infinite past forces coincidence (mixed states
have no past) but not which of the two. -/
theorem andCopy_two {x : ℤ → Bool × Bool} (h : Traj andCopy x) :
    (∀ t, x t = (true, true)) ∨ (∀ t, x t = (false, false)) := by
  have idem : ∀ p, andCopy (andCopy p) = andCopy p := by
    intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  have fix : ∀ t, andCopy (x t) = x t := by
    intro t
    have h1 := h (t - 1); rw [sub_add_cancel] at h1
    rw [h1, idem]
  have step : ∀ t, x (t + 1) = x t := fun t => (h t).trans (fix t)
  have const : ∀ t, x t = x 0 := by
    intro t
    induction t using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step, ih]
    | pred n ih =>
      have := step (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  have h0 := fix 0
  rcases hx : x 0 with ⟨a, b⟩
  rw [hx] at h0
  cases a <;> cases b
  · exact Or.inr fun t => by rw [const t, hx]
  · simp [andCopy] at h0
  · simp [andCopy] at h0
  · exact Or.inl fun t => by rw [const t, hx]

/-- Non-vacuity: both histories are consistent. Selection is still needed. -/
theorem andCopy_both :
    Traj andCopy (fun _ => (true, true)) ∧ Traj andCopy (fun _ => (false, false)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Each intends now iff the other intended a moment ago (cross conditioning). -/
def cross (p : Bool × Bool) : Bool × Bool := (p.2, p.1)

def alternate (t : ℤ) : Bool × Bool := if Even t then (true, false) else (false, true)

/-- THM U6. Under cross conditioning a third history is consistent: each intends at alternate
moments, and they never intend together. Nothing is forced: every state has a past. -/
theorem cross_alternate :
    Traj cross alternate ∧ (∀ t, ¬ ((alternate t).1 = true ∧ (alternate t).2 = true)) ∧
      Traj cross (fun _ => (true, true)) ∧ Traj cross (fun _ => (false, false)) := by
  refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro t
    unfold alternate cross
    by_cases ht : Even t
    · have : ¬ Even (t + 1) := by rw [Int.even_add_one]; exact not_not.mpr ht
      simp [ht, this]
    · have : Even (t + 1) := by rw [Int.even_add_one]; exact ht
      simp [ht, this]
  · intro t
    unfold alternate
    split_ifs <;> simp

/-- Sharpness 1: with infinitely many states, a deterministic rule can establish a property at a
first moment (a clock). -/
theorem clock_establishes :
    Traj (fun n : ℤ => n + 1) id ∧ (0 ≤ id (0 : ℤ)) ∧ ∀ s < (0 : ℤ), ¬ (0 ≤ id s) :=
  ⟨fun _ => rfl, le_rfl, fun s hs => by simp; omega⟩

/-- Sharpness 2: with an exogenous event (a selecting input), joint conditioning can be established
at a first moment. -/
def withEvent (p : Bool × Bool) (e : Bool) : Bool × Bool := if e then (true, true) else andCopy p

theorem event_establishes :
    let e : ℤ → Bool := fun t => decide (t = -1)
    let x : ℤ → Bool × Bool := fun t => if 0 ≤ t then (true, true) else (false, false)
    (∀ t, x (t + 1) = withEvent (x t) (e t)) ∧ x 0 = (true, true) ∧
      ∀ s < 0, x s = (false, false) := by
  intro e x
  refine ⟨?_, by simp [x], fun s hs => by simp [x]; omega⟩
  intro t
  simp only [x, e, withEvent]
  by_cases h1 : t = -1
  · subst h1; simp
  · have : decide (t = -1) = false := by simp [h1]
    rw [this]
    by_cases h2 : 0 ≤ t
    · simp [h2, show 0 ≤ t + 1 by omega, andCopy]
    · simp [h2, show ¬ (0 ≤ t + 1) by omega, andCopy]

end Agree.Unformed
