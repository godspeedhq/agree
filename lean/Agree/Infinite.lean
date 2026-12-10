/-
Agree.Infinite — stage 50: two infinite cases settled by dependent choice.

(A) 28.OPEN2 for an infinite path of groups: parties `0, 1, 2, …`; group `{n, n+1}` has a will
`W n` (a set of pairs: what `n` and `n+1` do). If each group's options for its upper member are
available to the next group (one inclusion of 28.DEF1's LK), every option of the first group extends
to an outcome for all infinitely many parties that every group accepts.

(B) 14.OPEN1 / 32.OPEN3 for infinite histories: a branching structure given by moments, their
successors, each agent's cell of each successor, and the next moment. If independence of agents
(IA) holds at every moment, every strategy profile is realised by an infinite history from every
moment; conversely, if every profile is realised from a moment, IA holds there.
-/
import Mathlib.Tactic

namespace Agree
namespace Infinite

/-! ### (A) An infinite path of groups -/

section Path

variable {X : Type*} (W : ℕ → Set (X × X))

/-- 50.THM1: forward local consistency along an infinite path makes every option of the first group
part of a global outcome. -/
theorem path_glues (hLK : ∀ n p, p ∈ W n → ∃ z, (p.2, z) ∈ W (n + 1)) (p₀ : X × X)
    (hp₀ : p₀ ∈ W 0) : ∃ t : ℕ → X, (t 0, t 1) = p₀ ∧ ∀ n, (t n, t (n + 1)) ∈ W n := by
  classical
  let seq : ∀ n, {p // p ∈ W n} := fun n =>
    Nat.rec ⟨p₀, hp₀⟩
      (fun n q => ⟨(q.1.2, Classical.choose (hLK n q.1 q.2)), Classical.choose_spec (hLK n q.1 q.2)⟩) n
  have hstep : ∀ n, (seq (n + 1)).1.1 = (seq n).1.2 := fun n => rfl
  refine ⟨fun n => (seq n).1.1, rfl, fun n => ?_⟩
  have : ((seq n).1.1, (seq (n + 1)).1.1) = (seq n).1 := by rw [hstep]
  simp only
  rw [this]
  exact (seq n).2

end Path

/-! ### (B) Infinite histories -/

section Histories

variable {ι M : Type*} (Succ : M → Type*) (C : ι → M → Type*)
  (cell : ∀ i m, Succ m → C i m) (next : ∀ m, Succ m → M)

/-- IA at `m`: every combination of cells is jointly available. -/
def IA (m : M) : Prop := ∀ k : ∀ i, C i m, ∃ s : Succ m, ∀ i, cell i m s = k i

/-- A strategy for each agent picks a cell at every moment. A profile is realised from `m` by an
infinite history: a sequence of moments starting at `m`, with a successor at each, each moment the
next of the previous, every agent's cell the one its strategy picks. -/
def Realised (σ : ∀ i m, C i m) (m : M) : Prop :=
  ∃ (μ : ℕ → M) (s : ∀ n, Succ (μ n)), μ 0 = m ∧ (∀ n, μ (n + 1) = next (μ n) (s n)) ∧
    ∀ n i, cell i (μ n) (s n) = σ i (μ n)

/-- 50.THM2(a): IA at every moment ⇒ every profile is realised from every moment (dependent
choice). -/
theorem realised_of_ia (hIA : ∀ m, IA Succ C cell m) (σ : ∀ i m, C i m) (m : M) :
    Realised Succ C cell next σ m := by
  classical
  let pick : ∀ m, Succ m := fun m => Classical.choose (hIA m (fun i => σ i m))
  have hpick : ∀ m i, cell i m (pick m) = σ i m := fun m =>
    Classical.choose_spec (hIA m (fun i => σ i m))
  let μ : ℕ → M := fun n => Nat.rec m (fun _ m' => next m' (pick m')) n
  exact ⟨μ, fun n => pick (μ n), rfl, fun n => rfl, fun n i => hpick (μ n) i⟩

/-- 50.THM2(b): if every profile is realised from `m`, IA holds at `m`. -/
theorem ia_of_realised (m : M) (h : ∀ σ : ∀ i m, C i m, Realised Succ C cell next σ m)
    (hne : ∀ i m', Nonempty (C i m')) : IA Succ C cell m := by
  classical
  intro k
  let σ : ∀ i m', C i m' := fun i m' =>
    if hm : m' = m then hm ▸ k i else Classical.choice (hne i m')
  obtain ⟨μ, s, h0, -, hc⟩ := h σ
  subst h0
  refine ⟨s 0, fun i => ?_⟩
  rw [hc 0 i]
  simp [σ]

end Histories

end Infinite
end Agree
