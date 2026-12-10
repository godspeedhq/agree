import Mathlib.Tactic

namespace Agree.Limits

section Order

variable {M : Type*} [PartialOrder M]

/-- Two histories (sets of moments) are undivided at `m` if they share a moment later than `m`. -/
def Undivided (h h' : Set M) (m : M) : Prop := ∃ m', m < m' ∧ m' ∈ h ∧ m' ∈ h'

/-- NC for a family of choice maps: `ch i m h` is the cell of `h` at `m` for agent `i`. -/
def NC {ι C : Type*} (ch : ι → M → Set M → C) : Prop :=
  ∀ i m h h', m ∈ h → m ∈ h' → Undivided h h' m → ch i m h = ch i m h'

/-- Limit split: the common part of `h` and `h'` has no maximum. -/
def NoMax (D : Set M) : Prop := ∀ m ∈ D, ∃ m' ∈ D, m < m'

/-- L.THM1: NC makes histories whose common part has no maximum inseparable by every agent at
every common moment. -/
theorem nc_inseparable {ι C : Type*} (ch : ι → M → Set M → C) (hNC : NC ch) (h h' : Set M)
    (hD : NoMax (h ∩ h')) : ∀ i, ∀ m ∈ h ∩ h', ch i m h = ch i m h' := by
  intro i m hm
  obtain ⟨m', hm', hlt⟩ := hD m hm
  exact hNC i m h h' hm.1 hm.2 ⟨m', hlt, hm'.1, hm'.2⟩

/-- Conversely, if the common part has a maximum `m`, the histories are not undivided at `m`,
so NC does not constrain their cells there. -/
theorem not_undivided_at_max (h h' : Set M) (m : M) (hmax : ∀ x ∈ h ∩ h', x ≤ m) :
    ¬ Undivided h h' m := by
  rintro ⟨m', hlt, h1, h2⟩
  exact (lt_irrefl m) (lt_of_lt_of_le hlt (hmax m' ⟨h1, h2⟩))

/-- L.THM2: if the common part `D` of two downward-closed chains has a least upper bound, and
each chain has a moment outside the other, then `D` has a maximum (so no limit split). -/
theorem no_limit_split_of_lub (h h' : Set M) (hc : IsChain (· ≤ ·) h) (hc' : IsChain (· ≤ ·) h')
    (hdc : ∀ x y, x ≤ y → y ∈ h → x ∈ h) (hdc' : ∀ x y, x ≤ y → y ∈ h' → x ∈ h')
    (a b : M) (ha : a ∈ h) (ha' : a ∉ h') (hb : b ∈ h') (hb' : b ∉ h)
    (ℓ : M) (hub : ∀ d ∈ h ∩ h', d ≤ ℓ) (hlub : ∀ u, (∀ d ∈ h ∩ h', d ≤ u) → ℓ ≤ u) :
    ℓ ∈ h ∩ h' ∧ ∀ d ∈ h ∩ h', d ≤ ℓ := by
  have ubA : ∀ d ∈ h ∩ h', d ≤ a := by
    intro d hd
    by_cases e : d = a
    · exact e.le
    rcases hc hd.1 ha e with hle | hle
    · exact hle
    · exact absurd (hdc' a d hle hd.2) ha'
  have ubB : ∀ d ∈ h ∩ h', d ≤ b := by
    intro d hd
    by_cases e : d = b
    · exact e.le
    rcases hc' hd.2 hb e with hle | hle
    · exact hle
    · exact absurd (hdc b d hle hd.1) hb'
  exact ⟨⟨hdc ℓ a (hlub a ubA) ha, hdc' ℓ b (hlub b ubB) hb⟩, hub⟩

end Order

/-- L.CEX2 (busy chooser): choices at times 2^-(n+1), each depending on all earlier ones (larger
indices). The strategy "choose 1 at stage n iff every earlier choice was 0" is followed by no
sequence. -/
theorem busy_chooser : ¬ ∃ x : ℕ → Bool, ∀ n, x n = true ↔ ∀ m, n < m → x m = false := by
  rintro ⟨x, hx⟩
  by_cases hinf : ∀ n, ∃ m, n < m ∧ x m = true
  · obtain ⟨m, -, hm⟩ := hinf 0
    obtain ⟨k, hk, hk'⟩ := hinf m
    have := (hx m).mp hm k hk
    simp_all
  · push Not at hinf
    obtain ⟨n, hn⟩ := hinf
    have h1 : x (n + 1) = true := (hx (n + 1)).mpr fun m hm => by
      have := hn m (by omega); simpa using this
    have := hn (n + 1) (by omega)
    simp_all

end Agree.Limits

