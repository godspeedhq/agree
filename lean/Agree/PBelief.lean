/-
Agree.PBelief — stage 49: probabilistic conditioning over the lossy messenger channel
(33.OPEN2, 35.OPEN1; Monderer & Samet's p-belief, as reported in SEP "Common Knowledge").

States `n : ℕ`: Ann's message is sent and `n` messages arrive before one is lost; each messenger is
lost independently with probability `ε`, so state `n` has weight `(1 - ε)^n ε`.
Ann's cells: `{2k, 2k+1}` (she sees `n / 2` acknowledgements). Ben's cells: `{0}` and
`{2k-1, 2k}` (he sees `(n + 1) / 2` messages).
A party *p-believes* `E` at `n` if `E` has at least share `p` of the weight of its cell there.
An event is *p-evident* if wherever it holds, both parties p-believe it (Monderer & Samet).
-/
import Mathlib.Tactic

namespace Agree
namespace PBelief

open Classical

variable (ε : ℝ)

/-- Weight of state `n`. -/
noncomputable def w (n : ℕ) : ℝ := (1 - ε) ^ n * ε

/-- The lowest state in the party's cell at `n` (`true` = Ann). Ben's cell at `0` is the singleton
`{0}`, handled separately in `cell`. -/
def lo : Bool → ℕ → ℕ
  | true, n => 2 * (n / 2)
  | false, n => if n = 0 then 0 else 2 * ((n + 1) / 2) - 1

def cell (i : Bool) (n : ℕ) : Finset ℕ :=
  if i = false ∧ n = 0 then {0} else {lo i n, lo i n + 1}

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ m ∈ S, w ε m

/-- The weight of `E` within `S`. -/
noncomputable def massIn (E : Set ℕ) (S : Finset ℕ) : ℝ := ∑ m ∈ S, if m ∈ E then w ε m else 0

def PBel (p : ℝ) (i : Bool) (E : Set ℕ) (n : ℕ) : Prop :=
  massIn ε E (cell i n) ≥ p * mass ε (cell i n)

def PEvident (p : ℝ) (E : Set ℕ) : Prop := ∀ n ∈ E, ∀ i, PBel ε p i E n

/-- The critical share: the weight of the upper state in a two-state cell. -/
noncomputable def crit : ℝ := (1 - ε) / (2 - ε)

theorem mem_cell (i : Bool) (n : ℕ) : n ∈ cell i n := by
  unfold cell lo
  cases i <;> split_ifs <;> simp_all <;> omega

/-- The two-state cell `{m, m+1}`: its weight, and the upper state's weight. -/
theorem mass_pair (m : ℕ) : mass ε {m, m + 1} = (1 - ε) ^ m * ε * (2 - ε) := by
  unfold mass w
  rw [Finset.sum_pair (by omega), pow_succ]
  ring

section
variable {ε} (hε0 : 0 < ε) (hε1 : ε < 1)
include hε0 hε1

theorem w_pos (n : ℕ) : 0 < w ε n := by
  unfold w; exact mul_pos (pow_pos (by linarith) n) hε0

/-- 49.THM1(a): if `p ≤ crit`, "at least one message arrived" is p-evident. -/
theorem evident_of_le {p : ℝ} (hp : p ≤ crit ε) : PEvident ε p {n | 1 ≤ n} := by
  intro n hn i
  simp only [Set.mem_ofPred_eq] at hn
  unfold PBel
  have hcpos : 0 ≤ mass ε (cell i n) :=
    Finset.sum_nonneg fun m _ => (w_pos hε0 hε1 m).le
  have hp1 : p ≤ 1 := hp.trans (by unfold crit; rw [div_le_one (by linarith)]; linarith)
  by_cases hall : ∀ m ∈ cell i n, 1 ≤ m
  · have : massIn ε {n | 1 ≤ n} (cell i n) = mass ε (cell i n) :=
      Finset.sum_congr rfl fun m hm => if_pos (hall m hm)
    rw [this]
    nlinarith
  · push Not at hall
    obtain ⟨m, hm, hm0⟩ := hall
    have hm0 : m = 0 := by omega
    subst hm0
    have hi : i = true ∧ n = 1 := by
      cases i
      · simp only [cell, lo] at hm
        split_ifs at hm with h1 h2 <;> simp at hm <;> omega
      · simp only [cell, lo] at hm
        refine ⟨rfl, ?_⟩
        simp at hm
        omega
    obtain ⟨rfl, rfl⟩ := hi
    have hc : cell true 1 = {0, 0 + 1} := by decide
    rw [hc, mass_pair]
    unfold massIn w
    rw [Finset.sum_pair (by omega)]
    simp only [Set.mem_ofPred_eq]
    norm_num
    unfold crit at hp
    rw [le_div_iff₀ (by linarith)] at hp
    nlinarith

/-- 49.THM1(b): if `p > crit`, no non-empty p-evident event lies inside "at least one message
arrived". Take its least state `n ≥ 1`: the party whose cell is `{n - 1, n}` gives it only share
`crit`. -/
theorem no_evident_of_gt {p : ℝ} (hp : crit ε < p) (E : Set ℕ) (hE : E ⊆ {n | 1 ≤ n})
    (hev : PEvident ε p E) : E = ∅ := by
  by_contra hne
  obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let n := Nat.find (⟨n₀, hn₀⟩ : ∃ n, n ∈ E)
  have hnE : n ∈ E := Nat.find_spec (⟨n₀, hn₀⟩ : ∃ n, n ∈ E)
  have hmin : n - 1 ∉ E := fun h => by
    have := Nat.find_min' (⟨n₀, hn₀⟩ : ∃ n, n ∈ E) h
    have h1 : 1 ≤ n := hE hnE
    omega
  have h1 : 1 ≤ n := hE hnE
  -- the party whose cell at n is {n-1, n}
  obtain ⟨i, hi⟩ : ∃ i, cell i n = {n - 1, n - 1 + 1} := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨false, ?_⟩
      simp only [cell, lo]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 2 <;> omega
    · refine ⟨true, ?_⟩
      simp only [cell, lo]
      rw [if_neg (by simp)]
      congr 2 <;> omega
  have hb := hev n hnE i
  unfold PBel at hb
  rw [hi, mass_pair] at hb
  have hne : n - 1 ≠ n - 1 + 1 := by omega
  have hn' : n - 1 + 1 = n := by omega
  unfold massIn at hb
  rw [Finset.sum_pair hne, if_neg hmin, hn', if_pos hnE, zero_add] at hb
  unfold w at hb
  have hpow : (1 - ε) ^ n = (1 - ε) ^ (n - 1) * (1 - ε) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow] at hb
  have hpos : 0 < (1 - ε) ^ (n - 1) * ε := mul_pos (pow_pos (by linarith) _) hε0
  unfold crit at hp
  rw [div_lt_iff₀ (by linarith)] at hp
  nlinarith


/-- Interdependent p-conditioned intentions (33.DEF2 with p-belief for knowledge): each intends
exactly when disposed to and p-believing that the other intends. -/
def InterdependentP (p : ℝ) (I X : Bool → Set ℕ) : Prop :=
  ∀ i, X i = I i ∩ {n | PBel ε p i (X (!i)) n}

/-- 49.THM2(a): above the threshold, coinciding interdependent p-intentions formed only once Ann's
message has arrived are never formed. -/
theorem no_interdependentP {p : ℝ} (hp : crit ε < p) (I : Bool → Set ℕ) (J : Set ℕ)
    (h : InterdependentP (ε := ε) p I (fun _ => J)) (hJ : J ⊆ {n | 1 ≤ n}) : J = ∅ := by
  refine no_evident_of_gt hε0 hε1 hp J hJ fun n hn i => ?_
  have := h i
  simp only at this
  rw [this] at hn
  exact hn.2

/-- 49.THM2(b): at or below the threshold, if both are disposed whenever the message arrived, "intend
iff the message arrived" solves the equations. -/
theorem interdependentP_of_le {p : ℝ} (hp : p ≤ crit ε) :
    InterdependentP (ε := ε) p (fun _ => {n | 1 ≤ n}) (fun _ => {n | 1 ≤ n}) := by
  intro i
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun hn => ⟨hn, evident_of_le hε0 hε1 hp n hn i⟩, fun h => h.1⟩

omit hε0 hε1 in
/-- For `n ≥ 1`, one party's cell is `{n - 1, n}` and the other's is `{n, n + 1}`. -/
theorem cells_split (n : ℕ) (hn : 1 ≤ n) :
    ∃ i, cell i n = {n - 1, n - 1 + 1} ∧ cell (!i) n = {n, n + 1} := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨false, ?_, ?_⟩
    · simp only [cell, lo]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 2 <;> omega
    · simp only [cell, lo, Bool.not_false]
      rw [if_neg (by simp)]
      congr 2 <;> omega
  · refine ⟨true, ?_, ?_⟩
    · simp only [cell, lo]
      rw [if_neg (by simp)]
      congr 2 <;> omega
    · simp only [cell, lo, Bool.not_true]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 2 <;> omega

/-- Above the threshold, nobody p-believes an event that misses the lower state of a two-state
cell. -/
theorem not_pbel_of_low {p : ℝ} (hp : crit ε < p) {i : Bool} {n m : ℕ} {E : Set ℕ}
    (hc : cell i n = {m, m + 1}) (hm : m ∉ E) : ¬ PBel ε p i E n := by
  intro hb
  unfold PBel at hb
  rw [hc, mass_pair] at hb
  unfold massIn at hb
  rw [Finset.sum_pair (by omega), if_neg hm, zero_add] at hb
  have hle : (if m + 1 ∈ E then w ε (m + 1) else 0) ≤ w ε (m + 1) := by
    split_ifs
    · exact le_rfl
    · exact (w_pos hε0 hε1 _).le
  have hpos : 0 < (1 - ε) ^ m * ε := mul_pos (pow_pos (by linarith) _) hε0
  unfold w at hle hb
  unfold crit at hp
  rw [div_lt_iff₀ (by linarith)] at hp
  rw [pow_succ] at hle hb
  generalize (if m + 1 ∈ E then (1 - ε) ^ m * (1 - ε) * ε else 0) = t at hb hle
  nlinarith

/-- 49.THM3 (49.OPEN1): above the threshold, interdependent p-intentions formed only after the first
message arrived are empty for both parties, whether or not they coincide. Take the least state where
anyone intends; whichever party intends there p-believes the other's intention on a cell whose lower
state is outside it. -/
theorem no_interdependentP_general {p : ℝ} (hp : crit ε < p) (I X : Bool → Set ℕ)
    (h : InterdependentP (ε := ε) p I X) (hX : ∀ i, X i ⊆ {n | 1 ≤ n}) : ∀ i, X i = ∅ := by
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨n₀, hn₀⟩ := hi₀
  have hex : ∃ n, n ∈ X true ∨ n ∈ X false := ⟨n₀, by cases i₀ <;> simp_all⟩
  let n := Nat.find hex
  have hn : n ∈ X true ∨ n ∈ X false := Nat.find_spec hex
  have hmin : ∀ m < n, m ∉ X true ∧ m ∉ X false := fun m hm =>
    ⟨fun h' => Nat.find_min hex hm (Or.inl h'), fun h' => Nat.find_min hex hm (Or.inr h')⟩
  have hn1 : 1 ≤ n := by
    rcases hn with h' | h'
    · exact hX true h'
    · exact hX false h'
  have hbel : ∀ k, n ∈ X k → PBel ε p k (X (!k)) n := fun k hk => by
    rw [h k] at hk; exact hk.2
  obtain ⟨i, hlo, hhi⟩ := cells_split n hn1
  -- party i's cell is {n-1, n}; party !i's is {n, n+1}
  have hlow : ∀ k, n - 1 ∉ X k := fun k => by
    cases k
    · exact (hmin (n - 1) (by omega)).2
    · exact (hmin (n - 1) (by omega)).1
  have hi_not : n ∉ X i := fun hk => not_pbel_of_low hε0 hε1 hp hlo (hlow _) (hbel i hk)
  have hj_not : n ∉ X (!i) := fun hk => by
    have hb := hbel (!i) hk
    rw [Bool.not_not] at hb
    exact not_pbel_of_low hε0 hε1 hp hhi hi_not hb
  cases i <;> rcases hn with h' | h' <;> simp_all

end

end PBelief
end Agree
