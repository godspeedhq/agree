/-
Agree.Messenger — stage 46: a run-based messenger model (Halpern & Moses style), turning 33.ARG2 into
a theorem (36.OPEN2).

States: `none` — the fact `p` is false and no message is sent; `some n` — `p` is true, Ann sends a
message, and messengers alternate (Ann → Ben, Ben → Ann, …) until one is lost; `n` messages arrive.
Each run is identified with its final state (a run-based model with one observation time, after all
messengers have stopped).
Ann (`true`) sees whether `p` and how many acknowledgements reached her (`n / 2`).
Ben (`false`) sees how many messages reached him (`(n + 1) / 2`; `0` if `p` is false).
-/
import Agree.Common
import Mathlib.Tactic

namespace Agree
namespace Messenger

open Common

def obs : ∀ _ : Bool, Option ℕ → Option ℕ
  | true, none => none
  | true, some n => some (n / 2)
  | false, none => some 0
  | false, some n => some ((n + 1) / 2)

/-- 46.LEM1: every transparent event (each party knows it whenever it holds) that excludes the state
where `p` is false is empty. Each step down the chain of delivered messages is a state some party
cannot tell apart from the one above. -/
theorem transparent_empty (J : Set (Option ℕ)) (hJ : J ⊆ E (C := fun _ => Option ℕ) obs J)
    (hn : none ∉ J) : J = ∅ := by
  have key : ∀ n, some n ∉ J := by
    intro n
    induction n with
    | zero =>
      intro h
      exact hn (hJ h false none (by simp [obs]))
    | succ n ih =>
      intro h
      apply ih
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact hJ h true (some n) (by simp only [obs]; congr 1; omega)
      · exact hJ h false (some n) (by simp only [obs]; congr 1; omega)
  ext ω
  rcases ω with _ | n
  · simpa using hn
  · simpa using key n

/-- 46.THM1(a): no event that requires `p` ever becomes common knowledge. -/
theorem no_ck (φ : Set (Option ℕ)) (hφ : none ∉ φ) : CK (C := fun _ => Option ℕ) obs φ = ∅ :=
  transparent_empty _ (ck_public obs φ) (fun h => hφ (ck_subset obs φ h))

/-- 46.THM1(b) (33.ARG2 as a theorem): interdependent knowledge-conditioned intentions (33.DEF2) that
are formed only when `p` holds are never formed. -/
theorem no_interdependent (I X : Bool → Set (Option ℕ))
    (h : Interdependent (C := fun _ => Option ℕ) obs I X) (hp : ∀ i, none ∉ X i) (i : Bool) :
    X i = ∅ := by
  have hX : X = fun _ => X i := funext fun j => interdependent_coincide h j i
  rw [hX] at h
  have hn : ∀ i : Bool, ∃ j, j ≠ i := fun i => ⟨!i, by cases i <;> decide⟩
  obtain ⟨-, hE⟩ := (interdependent_iff_public hn obs I (X i)).mp h
  exact transparent_empty _ hE (hp i)

/-- 46.THM1(c) (coordinated attack): if each general's decision depends only on what it observes,
the decisions always coincide, and Ann never attacks when `p` is false, then nobody ever attacks. -/
theorem no_attack (attA attB : Option ℕ → Bool)
    (hco : ∀ ω, attA (obs true ω) = attB (obs false ω)) (hsafe : attA (obs true none) = false)
    (ω : Option ℕ) : attA (obs true ω) = false := by
  let J : Set (Option ℕ) := {ω | attA (obs true ω) = true}
  have hJ : J ⊆ E (C := fun _ => Option ℕ) obs J := by
    intro ω hω i ω' e
    cases i
    · show attA (obs true ω') = true
      rw [hco, e, ← hco]; exact hω
    · show attA (obs true ω') = true
      rw [e]; exact hω
  have h0 := transparent_empty J hJ (by simp [J, hsafe])
  by_contra hc
  have : ω ∈ J := by simpa [J] using hc
  rw [h0] at this
  exact this

/-- 46.THM2 (but each finite level is reachable): if `n` messages arrived, Ann and Ben each know `p`,
and the levels of mutual knowledge grow with `n`. Here: after two messages, both know that both
know `p`. -/
theorem two_levels : some 2 ∈ Eit (C := fun _ => Option ℕ) obs {ω | ω ≠ none} 1 := by
  intro i ω' e j ω'' e'
  cases i <;> cases j <;> rcases ω' with _ | m <;> rcases ω'' with _ | k <;>
    simp_all [obs] <;> omega

end Messenger
end Agree
