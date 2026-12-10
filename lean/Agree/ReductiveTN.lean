/-
Stage 75 (67.OPEN1): reductive T_N. An independent obligation defined from existing attitudes by a
fixed rule: a *standard* computed from the parties' wills (or evaluations). If the standard is to do
the anchoring work of 67.THM6 it must be determinate; then it cannot be neutral. A neutral standard is
trivial (everything or nothing) where all attitudes are indifferent. So a reductive standard that
anchors agreement must distinguish outcomes that no party's attitude distinguishes.
-/
import Agree.Profiles
import Agree.Roles
import Agree.Obligation

namespace Agree.ReductiveTN

variable {ι X : Type*}

/-- 75.THM1 (a determinate standard from wills is not neutral). Any rule assigning one outcome to
each will profile fails neutrality, whenever there are two outcomes (any number of parties). This is
17.THM1 / `no_neutral_resolute` read as a rule for a shared standard. -/
theorem determinate_standard_not_neutral [Nontrivial X] (std : Profile ι X → X) : ¬ Neutral std :=
  no_neutral_resolute std

/-- 75.THM2 (a neutral set-valued standard is trivial at indifference). If a standard returns a set
of permitted outcomes and is neutral, then at the profile where every party wills everything, it
permits everything or nothing. -/
theorem neutral_standard_trivial (F : Profile ι X → Set X) (hN : NeutralSet F) :
    F (fun _ => Set.univ) = ∅ ∨ F (fun _ => Set.univ) = Set.univ := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 h.2
  have hinv := hN (Equiv.swap x y) (fun _ => Set.univ)
  have hP : (fun _ : ι => (Equiv.swap x y) '' (Set.univ : Set X)) = fun _ => Set.univ := by
    funext _; exact Set.image_univ_of_surjective (Equiv.surjective _)
  rw [hP] at hinv
  apply hy
  rw [hinv]
  exact ⟨x, hx, Equiv.swap_apply_left x y⟩

/-- 75.COR1 (so a neutral standard does not force agreement at indifference). With two outcomes and
at least one party, if the neutral standard permits anything at the all-indifferent profile, two
parties can comply with it and still will disjoint sets (cf. 67.CEX1). -/
theorem neutral_standard_no_forcing (F : Profile ι X → Set X) (hN : NeutralSet F)
    {x y : X} (hxy : x ≠ y) (hne : (F (fun _ => Set.univ)).Nonempty) :
    ({x} : Set X) ⊆ F (fun _ => Set.univ) ∧ ({y} : Set X) ⊆ F (fun _ => Set.univ) ∧
      Disjoint ({x} : Set X) {y} := by
  rcases neutral_standard_trivial F hN with h | h
  · rw [h] at hne; exact absurd hne Set.not_nonempty_empty
  · rw [h]; exact ⟨Set.subset_univ _, Set.subset_univ _, Set.disjoint_singleton.2 hxy⟩

/-- Neutrality for a standard computed from evaluations (each party ranks outcomes by a number). -/
def NeutralEval (std : (ι → X → ℕ) → X) : Prop :=
  ∀ (σ : Equiv.Perm X) (v : ι → X → ℕ), std (fun i => v i ∘ σ.symm) = σ (std v)

/-- 75.THM3 (the same for evaluations). No determinate standard computed from the parties'
evaluations is neutral, when there are two outcomes: at the profile where everyone is indifferent,
neutrality would make the chosen outcome fixed by every permutation. -/
theorem determinate_eval_not_neutral [Nontrivial X] (std : (ι → X → ℕ) → X) :
    ¬ NeutralEval std := by
  intro hN
  classical
  let v : ι → X → ℕ := fun _ _ => 0
  obtain ⟨w, hw⟩ := exists_ne (std v)
  have h := hN (Equiv.swap (std v) w) v
  have hv : (fun i => v i ∘ (Equiv.swap (std v) w).symm) = v := rfl
  rw [hv, Equiv.swap_apply_left] at h
  exact hw h.symm

/-- 75.THM4 (what a determinate standard does, if it exists). Combining 67.THM6: if a determinate
standard `std` picks an outcome at the actual profile and every party's (non-empty) will complies
with it, all wills equal that outcome. Non-neutrality (THM1) is the price of this forcing. -/
theorem standard_forces {std : Profile ι X → X} (P : Profile ι X) (comply : ∀ i, P i ⊆ {std P})
    (ne : ∀ i, (P i).Nonempty) : ∀ i, P i = {std P} :=
  Obligation.determinate_standard_forces P (std P) comply ne

end Agree.ReductiveTN
