/-
Stage 85: 63.OPEN1 (reconceiving) and 25.OPEN3 (hyperintensional content).
Self-contained; `Fits` repeats 63's definition (Trust.lean) so the file needs only Mathlib.
-/
import Mathlib

namespace Agree.Reconceive

/-! ## Part A. Reconceiving -/

section Menus

variable {Θ : Type*}

/-- Belief with an awareness filter: `θ` is aware, in the menu `F` (kinds fitting the record),
and rank-minimal among aware members of `F`. With `A = univ` this is 63's `Believed`. -/
def BelA {α : Type*} [Preorder α] (A : Set Θ) (r : Θ → α) (F : Set Θ) (θ : Θ) : Prop :=
  θ ∈ A ∧ θ ∈ F ∧ ∀ θ' ∈ A, θ' ∈ F → r θ ≤ r θ'

/-- Spohn-style belief with rank `⊤` = excluded: `θ` is in `F`, entertained, and minimal. -/
def BelK (κ : Θ → WithTop ℕ) (F : Set Θ) (θ : Θ) : Prop :=
  θ ∈ F ∧ κ θ ≠ ⊤ ∧ ∀ θ' ∈ F, κ θ ≤ κ θ'

/-- The rank that sends unaware kinds to `⊤`. -/
noncomputable def topOutside (A : Set Θ) (r : Θ → ℕ) (θ : Θ) : WithTop ℕ := by
  classical exact if θ ∈ A then (r θ : WithTop ℕ) else ⊤

/-- R1 (static: an awareness filter is rank `⊤`) [immediate]. -/
theorem filter_eq_top (A : Set Θ) (r : Θ → ℕ) (F : Set Θ) (θ : Θ) :
    BelA A r F θ ↔ BelK (topOutside A r) F θ := by
  classical
  unfold BelA BelK topOutside
  constructor
  · rintro ⟨hA, hF, hmin⟩
    refine ⟨hF, by simp [hA], fun θ' hθ' => ?_⟩
    by_cases h' : θ' ∈ A
    · simpa [hA, h'] using hmin θ' h' hθ'
    · simp [h']
  · rintro ⟨hF, hne, hmin⟩
    have hA : θ ∈ A := by
      by_contra h; simp [h] at hne
    refine ⟨hA, hF, fun θ' h' hθ' => ?_⟩
    have := hmin θ' hθ'
    simpa [hA, h'] using this

/-- R2 (rank-learning preserves a belief while it fits) [general]: with fixed awareness and fixed
rank, shrinking the menu keeps every believed kind that survives. -/
theorem believed_persists {α : Type*} [Preorder α] (A : Set Θ) (r : Θ → α) {F F' : Set Θ}
    (hsub : F' ⊆ F) {θ : Θ} (hb : BelA A r F θ) (hθ : θ ∈ F') : BelA A r F' θ :=
  ⟨hb.1, hθ, fun θ' hA hF' => hb.2.2 θ' hA (hsub hF')⟩

/-- R3 (path dependence is not learning) [general]: if one agent believes `x` and not `y` on one
menu, and `y` and not `x` on another, with both in both menus, no fixed awareness and rank (in any
preorder) produce its beliefs. -/
theorem reversal_not_learning {α : Type*} [Preorder α] (b : Set Θ → Θ → Prop)
    {F₁ F₂ : Set Θ} {x y : Θ} (hy₁ : y ∈ F₁) (hx₂ : x ∈ F₂)
    (h1 : b F₁ x) (h1' : ¬ b F₁ y) (h2 : b F₂ y) :
    ¬ ∃ (A : Set Θ) (r : Θ → α), ∀ F θ, b F θ ↔ BelA A r F θ := by
  rintro ⟨A, r, hr⟩
  have bx := (hr _ _).1 h1
  have byy := (hr _ _).1 h2
  apply h1'
  refine (hr _ _).2 ⟨byy.1, hy₁, fun θ' hA hF => ?_⟩
  exact le_trans (byy.2.2 x bx.1 hx₂) (bx.2.2 θ' hA hF)

/-- R4 (surprise-driven reconceiving is lexicographic learning) [general]. Kinds enter awareness in
a fixed queue (`stage`). If the aware level is `s`, some fitting kind has stage `≤ s` and no fitting
kind has stage `< s` (awareness grows only when every aware kind is refuted), then filtered belief
equals plain belief under the fixed lexicographic rank (stage, rank), i.e. Spohn rank ω·stage + r. -/
theorem surprise_driven_is_lex (stage r : Θ → ℕ) (F : Set Θ) (s : ℕ)
    (hlow : ∀ θ ∈ F, s ≤ stage θ) (hex : ∃ θ ∈ F, stage θ ≤ s) (θ : Θ) :
    BelA {θ | stage θ ≤ s} r F θ ↔
      BelA Set.univ (fun θ => toLex (stage θ, r θ)) F θ := by
  constructor
  · rintro ⟨hA, hF, hmin⟩
    have hs : stage θ = s := le_antisymm hA (hlow θ hF)
    refine ⟨trivial, hF, fun θ' _ hθ' => ?_⟩
    rcases (hlow θ' hθ').lt_or_eq with hlt | heq
    · rw [Prod.Lex.toLex_le_toLex]
      left
      simpa [hs] using hlt
    · rw [Prod.Lex.toLex_le_toLex]
      right
      exact ⟨by rw [hs, heq], hmin θ' (show stage θ' ≤ s by rw [heq]) hθ'⟩
  · rintro ⟨-, hF, hmin⟩
    obtain ⟨θ₀, h₀F, h₀s⟩ := hex
    have hle := hmin θ₀ trivial h₀F
    rw [Prod.Lex.toLex_le_toLex] at hle
    have hθs : stage θ ≤ s := by
      rcases hle with h | ⟨h, -⟩
      · exact (le_of_lt h).trans h₀s
      · exact h.le.trans h₀s
    have hs : stage θ = s := le_antisymm hθs (hlow θ hF)
    refine ⟨hθs, hF, fun θ' hA' hF' => ?_⟩
    have hs' : stage θ' = s := le_antisymm hA' (hlow θ' hF')
    have h := hmin θ' trivial hF'
    rw [Prod.Lex.toLex_le_toLex] at h
    rcases h with h | ⟨-, h⟩
    · simp only at h; omega
    · exact h

end Menus

section Records

/-- 63's fit: kind `θ` agrees with the record on rounds `< n`. -/
def Fits {Θ : Type*} (pred : Θ → ℕ → Bool) (rec : ℕ → Bool) (n : ℕ) : Set Θ :=
  {θ | ∀ t < n, pred θ t = rec t}

theorem fits_antitone {Θ : Type*} (pred : Θ → ℕ → Bool) (rec : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    Fits pred rec n ⊆ Fits pred rec m := fun _ hθ t ht => hθ t (lt_of_lt_of_le ht h)

/-- Expectation with awareness (63's `Expects`, filtered). -/
def ExpectsA {Θ : Type*} (pred : Θ → ℕ → Bool) (A : Set Θ) (r : Θ → ℕ) (rec : ℕ → Bool)
    (n : ℕ) : Prop :=
  (∃ θ, BelA A r (Fits pred rec n) θ) ∧ ∀ θ, BelA A r (Fits pred rec n) θ → pred θ n = true

/-- 63.THM1 survives with awareness [general]: restoration needs an aware fallible kind. -/
theorem restore_needs_aware_fallible {Θ : Type*} (pred : Θ → ℕ → Bool) (A : Set Θ) (r : Θ → ℕ)
    (rec : ℕ → Bool) {t n : ℕ} (ht : t < n) (hbreach : rec t = false)
    (he : ExpectsA pred A r rec n) : ∃ θ ∈ A, pred θ t = false ∧ pred θ n = true := by
  obtain ⟨⟨θ, hθ⟩, hall⟩ := he
  exact ⟨θ, hθ.1, (hθ.2.1 t ht).trans hbreach, hall θ hθ⟩

/-- R5 (unsurprised reconceiving is not learning) [general]: if an agent believes `θ` after `n`
rounds, `θ` still fits after `n+1`, and the agent no longer believes `θ`, then no fixed awareness
and rank over any space of kinds containing these produce its beliefs. -/
theorem unsurprised_switch_not_learning {Θ : Type*} (pred : Θ → ℕ → Bool)
    (b : (ℕ → Bool) → ℕ → Θ → Prop) (rec : ℕ → Bool) (n : ℕ) (θ : Θ)
    (hb : b rec n θ) (hfit : θ ∈ Fits pred rec (n + 1)) (hnb : ¬ b rec (n + 1) θ) :
    ¬ ∃ (A : Set Θ) (r : Θ → ℕ), ∀ rec n θ, b rec n θ ↔ BelA A r (Fits pred rec n) θ := by
  rintro ⟨A, r, hr⟩
  exact hnb ((hr _ _ _).2 (believed_persists A r (fits_antitone pred rec (Nat.le_succ n))
    ((hr _ _ _).1 hb) hfit))

/-! Witness model. Kinds: 0 perfect (always performs), 1 unreliable (never), 2 strategic
(performs in rounds 0, 1, then stops). Ranks: strategic 0, perfect 1, unreliable 2. Record: always
performs. The agent is unaware of "strategic" through round 1 and becomes aware at round 2, with
no new evidence against "perfect". -/

def kinds : Fin 3 → ℕ → Bool
  | 0, _ => true
  | 1, _ => false
  | 2, t => decide (t < 2)

def rk : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0

def small : Set (Fin 3) := {0, 1}

def allTrue : ℕ → Bool := fun _ => true

/-- The reconceiving agent: aware of `small` through round 1, of everything from round 2. -/
def agent (rec : ℕ → Bool) (n : ℕ) (θ : Fin 3) : Prop :=
  BelA (if n ≤ 1 then small else Set.univ) rk (Fits kinds rec n) θ

/-- R6 (model). Same record, same ranks: with the smaller awareness `j` expects performance in
round 2; with full awareness it does not (so expectation changes with no change in what was
observed, against the fixed-space reading of 60.THM7). The agent's sequence believes "perfect" at
round 1 and drops it at round 2 though it still fits, so it is learning under no fixed awareness
and rank. Not vacuous: "unreliable" is aware throughout and is refuted by the record. -/
theorem unsurprised_model :
    ExpectsA kinds small rk allTrue 2 ∧ ¬ ExpectsA kinds Set.univ rk allTrue 2 ∧
    agent allTrue 1 0 ∧ ¬ agent allTrue 2 0 ∧ 0 ∈ Fits kinds allTrue 2 ∧
    (1 : Fin 3) ∈ small ∧ (1 : Fin 3) ∉ Fits kinds allTrue 1 ∧
    ¬ ∃ (A : Set (Fin 3)) (r : Fin 3 → ℕ),
      ∀ rec n θ, agent rec n θ ↔ BelA A r (Fits kinds rec n) θ := by
  have fit0 : ∀ n, (0 : Fin 3) ∈ Fits kinds allTrue n := fun n t _ => rfl
  have fit2 : (2 : Fin 3) ∈ Fits kinds allTrue 2 := fun t ht => by
    simp [kinds, allTrue, ht]
  have nfit1 : ∀ n, 0 < n → (1 : Fin 3) ∉ Fits kinds allTrue n := fun n hn h => by
    have := h 0 hn; simp [kinds, allTrue] at this
  have b2 : BelA Set.univ rk (Fits kinds allTrue 2) 2 :=
    ⟨trivial, fit2, fun θ' _ _ => by simp [rk]⟩
  have nb0 : ¬ BelA Set.univ rk (Fits kinds allTrue 2) 0 := fun h => by
    have := h.2.2 2 trivial fit2; simp [rk] at this
  have b0s : ∀ n, 0 < n → BelA small rk (Fits kinds allTrue n) 0 := fun n hn =>
    ⟨by simp [small], fit0 n, fun θ' hA hF => by
      rcases hA with rfl | rfl
      · exact le_rfl
      · exact absurd hF (nfit1 n hn)⟩
  have a1 : agent allTrue 1 0 := by simpa [agent] using b0s 1 one_pos
  have na2 : ¬ agent allTrue 2 0 := by simpa [agent] using nb0
  refine ⟨⟨⟨0, b0s 2 two_pos⟩, fun θ hθ => ?_⟩, ?_, a1, na2, fit0 2, by simp [small],
    nfit1 1 one_pos, unsurprised_switch_not_learning kinds agent allTrue 1 0 a1 (fit0 2) na2⟩
  · rcases hθ.1 with rfl | rfl
    · rfl
    · exact absurd hθ.2.1 (nfit1 2 two_pos)
  · rintro ⟨-, hall⟩
    have := hall 2 b2
    simp [kinds] at this

/-- R7 (awareness vs exclusion: Padoa pair) [model; by construction of the growth law]. Two
agents over `Bool` with the same effective Spohn rank (`true ↦ 0`, `false ↦ ⊤`): U is unaware of
`false` (filed at finite rank 1), E is aware of it and excludes it (rank `⊤`). After both become
aware of everything, and the record refutes `true`, U believes `false` and E believes nothing. -/
noncomputable def effRank (A : Set Bool) (r : Bool → WithTop ℕ) (θ : Bool) : WithTop ℕ := by
  classical exact if θ ∈ A then r θ else ⊤

theorem aware_vs_excluded :
    let rU : Bool → WithTop ℕ := fun b => if b then 0 else 1
    let rE : Bool → WithTop ℕ := fun b => if b then 0 else ⊤
    effRank {true} rU = effRank Set.univ rE ∧
    BelK (effRank Set.univ rU) {false} false ∧ ¬ ∃ θ, BelK (effRank Set.univ rE) {false} θ := by
  intro rU rE
  refine ⟨funext fun b => by cases b <;> simp [effRank, rU, rE], ?_, ?_⟩
  · refine ⟨rfl, by simp [effRank, rU], fun θ' h => by simp at h; subst h; exact le_rfl⟩
  · rintro ⟨θ, hF, hne, -⟩
    simp at hF; subst hF; simp [effRank, rE] at hne

end Records

/-! ## Part B. Hyperintensional content -/

section Hyper

variable {Ω D ι : Type*}

/-- Intensional agreement-that: every party's belief set lies inside the intension of `d`. -/
def AgrThatI (int : D → Set Ω) (B : ι → Set Ω) (d : D) : Prop := ∀ i, B i ⊆ int d

/-- H1 [immediate]: intensional agreement-that cannot tell necessarily equivalent descriptions
apart. -/
theorem agrThat_intensional (int : D → Set Ω) (B : ι → Set Ω) {d₁ d₂ : D}
    (h : int d₁ = int d₂) : AgrThatI int B d₁ ↔ AgrThatI int B d₂ := by
  simp [AgrThatI, h]

/-- H2 [immediate]: agreement of wills (overlap, 09) given by descriptions depends only on their
intensions. Agreement on what to do is never hyperintensional. -/
theorem overlap_intensional (int : D → Set Ω) (w w' : ι → D)
    (h : ∀ i, int (w i) = int (w' i)) :
    (⋂ i, int (w i)).Nonempty ↔ (⋂ i, int (w' i)).Nonempty := by
  simp only [h]

/-- H3 (minimal Padoa pair) [model; by construction]: one world, two descriptions of it, two
parties. Same intensions and belief sets; under acceptance of descriptions, Ann and Ben agree that
`d₁` in one model and not in the other. So agreement-that on descriptions is not definable from
P5 plus beliefs. -/
theorem hyper_padoa :
    let int : Bool → Set Unit := fun _ => Set.univ
    let acc₁ : Bool → Bool → Prop := fun _ _ => True
    let acc₂ : Bool → Bool → Prop := fun i d => i = true ∨ d = true
    int true = int false ∧ (∀ i, acc₁ i false) ∧ ¬ (∀ i, acc₂ i false) ∧
      (∀ i, acc₂ i true) := by
  intro int acc₁ acc₂
  refine ⟨rfl, fun _ => trivial, fun h => ?_, fun _ => Or.inr rfl⟩
  rcases h false with h | h <;> simp at h

/-- H4 (impossible points represent any sound acceptance, trivially) [general; by construction].
If acceptance of descriptions is sound (accepting `d` implies believing its intension), add one
impossible point per party. Extended contents agree with intensions on possible points, and
acceptance becomes plain inclusion. The point space is built from the attitudes (cf. 82.CEX3). -/
theorem impossible_points_trivial (int : D → Set Ω) (B : ι → Set Ω) (acc : ι → D → Prop)
    (hsound : ∀ i d, acc i d → B i ⊆ int d) :
    ∃ (ext : D → Set (Ω ⊕ ι)) (B' : ι → Set (Ω ⊕ ι)),
      (∀ d, Sum.inl ⁻¹' ext d = int d) ∧ (∀ i, Sum.inl ⁻¹' B' i = B i) ∧
      ∀ i d, acc i d ↔ B' i ⊆ ext d := by
  refine ⟨fun d => Sum.inl '' int d ∪ Sum.inr '' {i | acc i d},
    fun i => Sum.inl '' B i ∪ {Sum.inr i}, fun d => ?_, fun i => ?_, fun i d => ?_⟩
  · ext x; simp
  · ext x; simp
  · constructor
    · intro h y hy
      rcases hy with ⟨x, hx, rfl⟩ | rfl
      · exact Or.inl ⟨x, hsound i d h hx, rfl⟩
      · exact Or.inr ⟨i, h, rfl⟩
    · intro h
      have := h (Or.inr rfl)
      simpa using this

/-- H5 (unconstrained impossible points make content syntactic) [general; immediate]: with every
set of descriptions as a point (Rantala-style valuations), distinct descriptions have incomparable
contents, so closure under content-inclusion imposes nothing. -/
theorem syntactic_points (d₁ d₂ : D) :
    {v : Set D | d₁ ∈ v} ⊆ {v | d₂ ∈ v} ↔ d₁ = d₂ := by
  constructor
  · intro h
    have : d₂ ∈ ({d₁} : Set D) := h (a := {d₁}) (Set.mem_singleton d₁)
    exact (Set.mem_singleton_iff.1 this).symm
  · rintro rfl; exact le_rfl

end Hyper

end Agree.Reconceive
