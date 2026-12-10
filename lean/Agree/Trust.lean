/-
Stage 63: trust from a history of interactions (60.OPEN1).

`j` is unsure what kind of party `i` is. A *kind* predicts, for each round, whether `i` performs.
Qualitative version: `j` ranks the kinds by plausibility and believes the most plausible kinds
consistent with the record (belief revision by conditioning on a plausibility order, 35).
Probabilistic version: two kinds performing with chances `a > b`; posterior odds after a record.
-/
import Mathlib

namespace Agree.Trust

section Qualitative

variable {Θ : Type*} (pred : Θ → ℕ → Bool) (rank : Θ → ℕ)

/-- Kind `θ` fits the record `rec` of the first `n` rounds. -/
def Fits (rec : ℕ → Bool) (n : ℕ) (θ : Θ) : Prop := ∀ t < n, pred θ t = rec t

/-- `θ` is among the most plausible kinds fitting the record. -/
def Believed (rec : ℕ → Bool) (n : ℕ) (θ : Θ) : Prop :=
  Fits pred rec n θ ∧ ∀ θ', Fits pred rec n θ' → rank θ ≤ rank θ'

/-- After `n` rounds, `j` expects `i` to perform in round `n`: some kind is believed, and every
believed kind predicts performance. -/
def Expects (rec : ℕ → Bool) (n : ℕ) : Prop :=
  (∃ θ, Believed pred rank rec n θ) ∧ ∀ θ, Believed pred rank rec n θ → pred θ n = true

/-- 63.THM1 (restoring expectation needs a fallible kind). If `i` failed in round `t < n` and `j`
nevertheless expects performance in round `n`, then `j` entertains a kind that fails at `t` and
performs at `n`. Conditioning cannot restore trust in a party modelled only as perfect. -/
theorem restore_needs_fallible_kind (rec : ℕ → Bool) {t n : ℕ} (ht : t < n)
    (hbreach : rec t = false) (he : Expects pred rank rec n) :
    ∃ θ, pred θ t = false ∧ pred θ n = true := by
  obtain ⟨⟨θ, hθ⟩, hall⟩ := he
  exact ⟨θ, (hθ.1 t ht).trans hbreach, hall θ hθ⟩

/-- 63.COR1. If every kind that predicts performance in round `n` predicts it in every round (only
"perfect keepers" are expected to keep), then after any breach `j` no longer expects performance. -/
theorem no_restoration_without_fallible (rec : ℕ → Bool) {t n : ℕ} (ht : t < n)
    (hbreach : rec t = false) (hperfect : ∀ θ, pred θ n = true → ∀ s, pred θ s = true) :
    ¬ Expects pred rank rec n := by
  intro he
  obtain ⟨θ, h0, h1⟩ := restore_needs_fallible_kind pred rank rec ht hbreach he
  simp [hperfect θ h1 t] at h0

end Qualitative

/-! A model: three kinds. `perfect` always performs; `fallible` fails once, in round 0, and otherwise
performs; `unreliable` never performs. Plausibility: perfect (0) < fallible (1) < unreliable (2). -/

/-- The kinds. -/
def kinds : Fin 3 → ℕ → Bool
  | 0, _ => true
  | 1, t => t ≠ 0
  | 2, _ => false

def rankK : Fin 3 → ℕ := fun k => k.val

/-- A breach in round 0, then performance. -/
def breachThenKeep : ℕ → Bool := fun t => t ≠ 0

/-- 63.CEX1: with the fallible kind entertained, `j` expects performance before the breach (round 0,
believing "perfect") and again after it (round 1, believing "fallible"). Without the fallible kind
(only perfect and unreliable, `kinds2`), `j` does not expect performance after the breach. -/
def kinds2 : Fin 2 → ℕ → Bool
  | 0, _ => true
  | 1, _ => false

theorem model_restoration :
    Expects kinds rankK breachThenKeep 0 ∧ Expects kinds rankK breachThenKeep 1 ∧
      ¬ Expects kinds2 (fun k => k.val) breachThenKeep 1 := by
  refine ⟨⟨⟨0, fun t ht => absurd ht (Nat.not_lt_zero _), fun θ' _ => Nat.zero_le _⟩, ?_⟩, ?_, ?_⟩
  · intro θ hθ
    have := hθ.2 0 (fun t ht => absurd ht (Nat.not_lt_zero _))
    fin_cases θ <;> simp_all [rankK, kinds]
  · refine ⟨⟨1, fun t ht => ?_, fun θ' hθ' => ?_⟩, fun θ hθ => ?_⟩
    · have : t = 0 := by omega
      subst this; rfl
    · fin_cases θ' <;> simp_all [rankK, Fits, kinds, breachThenKeep]
    · have h0 := hθ.1 0 (by norm_num)
      have hmin := hθ.2 1 (fun t ht => by
        have : t = 0 := by omega
        subst this; rfl)
      fin_cases θ <;> simp_all [kinds, breachThenKeep, rankK]
  · exact no_restoration_without_fallible kinds2 _ breachThenKeep (t := 0) (by norm_num) rfl
      (fun θ h s => by fin_cases θ <;> simp_all [kinds2])

/-! ### Probabilistic version -/

section Odds

open Filter Topology

/-- Posterior odds of the reliable kind (performs with chance `a`) against the unreliable kind
(chance `b`), relative to the prior odds, after `k` performances and one breach. -/
noncomputable def oddsAfter (a b : ℝ) (k : ℕ) : ℝ := (a / b) ^ k * ((1 - a) / (1 - b))

/-- 63.THM2 (perfection makes trust brittle). For any fixed record of `k` performances, as the
reliable kind is taken to be more nearly perfect (`a → 1`), one breach drives its odds to 0. -/
theorem breach_decisive_as_perfect (b : ℝ) (k : ℕ) :
    Tendsto (fun a => oddsAfter a b k) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun a : ℝ => oddsAfter a b k := by
    unfold oddsAfter; fun_prop
  have h1 : oddsAfter 1 b k = 0 := by simp [oddsAfter]
  have := hc.tendsto 1
  rw [h1] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- 63.THM3 (a long record outweighs a breach, if the reliable kind is fallible). If `b < a < 1`
and `0 < b`, the odds after `k` performances and one breach grow without bound in `k`. -/
theorem record_outweighs_breach {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) :
    Tendsto (fun k => oddsAfter a b k) atTop atTop := by
  have hr : 1 < a / b := (one_lt_div hb).2 hba
  have hpos : 0 < (1 - a) / (1 - b) := div_pos (by linarith) (by linarith)
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hpos

end Odds

end Agree.Trust
