/-
Agree.Deference — stage 39: deference and difference-making (09.CEX1, 09.DEF3 re-examined).

09.CEX1 modelled a leader by deference: Ben adopts Ann's will (L_Ben := L_Ann). 09.DEF3 counts i as a
difference-maker if two profiles differing **only in i's will** give different results. Those two
choices do not fit: this file shows what each reading of the domain gives, and the repair (total
difference-making, varying a party's free will and letting deferring wills follow).
Parties: `true` = Ann, `false` = Ben. Outcomes: `Bool`. Rule: the agreement set.
-/
import Agree.Profiles

namespace Agree
namespace Deference

variable {ι X Y : Type*}

/-- Difference-making within a restricted domain of profiles. -/
def DifferenceMakerOn (D : Set (Profile ι X)) (f : Profile ι X → Y) (i : ι) : Prop :=
  ∃ P ∈ D, ∃ Q ∈ D, (∀ j, j ≠ i → P j = Q j) ∧ f P ≠ f Q

/-- 39.DEF1 (total difference-maker). Profiles are generated from the free parties' wills by `gen`
(deferring parties' wills are computed from those they defer to). A free party is a total
difference-maker if changing its free will alone, others' free wills fixed, changes the result. -/
def TotalDifferenceMaker {F : Type*} (gen : (F → Set X) → Profile ι X) (f : Profile ι X → Y)
    (i : F) : Prop :=
  ∃ w w' : F → Set X, (∀ j, j ≠ i → w j = w' j) ∧ f (gen w) ≠ f (gen w')

/-- 39.THM1(a): on the unrestricted domain, the deferring party Ben is a difference-maker for the
agreement set. So deference does not make Ann the *only* one (09.DEF3 as written). -/
theorem deferrer_is_differenceMaker :
    DifferenceMaker (agreementSet (ι := Bool) (X := Bool)) false := by
  refine ⟨fun i => if i then Set.univ else {true}, fun i => if i then Set.univ else {false},
    fun j hj => ?_, fun h => ?_⟩
  · cases j
    · exact absurd rfl hj
    · rfl
  · have := congrArg (fun S => false ∈ S) h
    simp [agreementSet, Set.mem_iInter, Bool.forall_bool] at this

/-- 39.THM1(b): on the domain where Ben defers (his will equals Ann's), **nobody** is a
difference-maker, Ann included: two profiles in it that differ in one coordinate are equal. -/
theorem nobody_on_deference_domain (f : Profile Bool X → Y) (i : Bool) :
    ¬ DifferenceMakerOn {P | P false = P true} f i := by
  rintro ⟨P, hP, Q, hQ, hPQ, hne⟩
  apply hne
  have hP' : P false = P true := hP
  have hQ' : Q false = Q true := hQ
  have : P = Q := by
    funext j
    cases i
    · have h1 : P true = Q true := hPQ true (by decide)
      cases j
      · rw [hP', hQ', h1]
      · exact h1
    · have h0 : P false = Q false := hPQ false (by decide)
      cases j
      · exact h0
      · rw [← hP', ← hQ', h0]
  rw [this]

/-- 39.THM1(c): with deference as dependence (Ann's will is free, Ben's is computed as Ann's), Ann is
a total difference-maker; Ben, having no free will, cannot be one. This is the notion 09.CEX1 needs. -/
theorem leader_by_total_effect :
    TotalDifferenceMaker (F := Unit) (fun w => fun (_ : Bool) => w ()) (agreementSet (X := Bool)) () := by
  refine ⟨fun _ => Set.univ, fun _ => {true}, fun j hj => absurd rfl hj, fun h => ?_⟩
  have := congrArg (fun S => false ∈ S) h
  simp [agreementSet] at this

/-- 40.THM1 (09.THM3 for total difference-making). Suppose the rule is anonymous and relabelling the
free parties by `σ` relabels the generated profile by some `τ` (the dependence structure is
symmetric under `σ`). If `i` is a total difference-maker, so is `σ⁻¹ i`. -/
theorem total_differenceMaker_symm {F : Type*} (gen : (F → Set X) → Profile ι X)
    (f : Profile ι X → Y) (hA : Anonymous f) (σ : Equiv.Perm F) (τ : Equiv.Perm ι)
    (hgen : ∀ w, gen (w ∘ σ) = gen w ∘ τ) {i : F} (hi : TotalDifferenceMaker gen f i) :
    TotalDifferenceMaker gen f (σ.symm i) := by
  obtain ⟨w, w', hww, hne⟩ := hi
  refine ⟨w ∘ σ, w' ∘ σ, fun j hj => hww (σ j) ?_, ?_⟩
  · intro h
    apply hj
    rw [← h, Equiv.symm_apply_apply]
  · rw [hgen, hgen, hA, hA]
    exact hne

/-- 40.COR1: if the symmetries reach every free party from every other, then with two or more free
parties there is no sole total difference-maker: no leader by deference. -/
theorem no_total_leader_of_symmetric {F : Type*} (gen : (F → Set X) → Profile ι X)
    (f : Profile ι X → Y) (hA : Anonymous f)
    (hsym : ∀ i k : F, ∃ (σ : Equiv.Perm F) (τ : Equiv.Perm ι),
      (∀ w, gen (w ∘ σ) = gen w ∘ τ) ∧ σ.symm i = k)
    {i k : F} (hik : i ≠ k) (hi : TotalDifferenceMaker gen f i) :
    ¬ ∀ j, TotalDifferenceMaker gen f j → j = i := by
  intro hsole
  obtain ⟨σ, τ, hg, hk⟩ := hsym i k
  have := total_differenceMaker_symm gen f hA σ τ hg hi
  rw [hk] at this
  exact hik (hsole k this).symm

section Quota

open Classical

/-- The quota rule: an outcome passes if at least three parties' wills contain it. Anonymous. -/
noncomputable def quota3 {X : Type*} (P : Profile (Fin 5) X) : Set X :=
  {x | 3 ≤ (Finset.univ.filter (fun j => x ∈ P j)).card}

theorem quota3_anonymous {X : Type*} : Anonymous (quota3 (X := X)) := by
  intro π P
  ext x
  simp only [quota3, Set.mem_ofPred_eq, Function.comp]
  have : (Finset.univ.filter (fun j => x ∈ P (π j))) =
      (Finset.univ.filter (fun j => x ∈ P j)).map π.symm.toEmbedding := by
    ext j; simp
  rw [this, Finset.card_map]

/-- Free parties `0, 1, 2`; parties `3` and `4` copy party `0`. -/
def gen3 {X : Type*} (w : Fin 3 → Set X) : Profile (Fin 5) X :=
  fun j => if j = 1 then w 1 else if j = 2 then w 2 else w 0

theorem quota3_gen {X : Type*} (w : Fin 3 → Set X) : quota3 (gen3 w) = w 0 := by
  ext x
  simp only [quota3, Set.mem_ofPred_eq, gen3]
  by_cases hx : x ∈ w 0
  · simp only [hx, iff_true]
    have : ({0, 3, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter
        (fun j : Fin 5 => x ∈ (if j = 1 then w 1 else if j = 2 then w 2 else w 0)) := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> simp [hx]
    exact le_trans (by decide) (Finset.card_le_card this)
  · simp only [hx, iff_false, not_le]
    have : Finset.univ.filter
        (fun j : Fin 5 => x ∈ (if j = 1 then w 1 else if j = 2 then w 2 else w 0)) ⊆ {1, 2} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases j <;> simp_all
    exact lt_of_le_of_lt (Finset.card_le_card this) (by decide)

/-- 55.THM1 (40.OPEN1): under the anonymous quota rule, with `0` followed by two parties, party `0`
is the sole total difference-maker, although swapping the free parties `1` and `2` is a symmetry
of the dependence structure. A leader by deference sits in a singleton orbit while another orbit
has two members. -/
theorem leader_in_singleton_orbit :
    TotalDifferenceMaker (gen3 (X := Bool)) quota3 0 ∧
    (∀ j : Fin 3, TotalDifferenceMaker (gen3 (X := Bool)) quota3 j → j = 0) ∧
    (∀ w : Fin 3 → Set Bool,
      gen3 (w ∘ Equiv.swap 1 2) = gen3 w ∘ Equiv.swap (1 : Fin 5) 2) := by
  refine ⟨⟨fun _ => ∅, fun j => if j = 0 then Set.univ else ∅, fun j hj => by simp [hj], ?_⟩,
    fun j ⟨w, w', hww, hne⟩ => ?_, fun w => ?_⟩
  · rw [quota3_gen, quota3_gen]
    intro h
    have := congrArg (fun S : Set Bool => true ∈ S) h
    simp at this
  · by_contra hj
    apply hne
    rw [quota3_gen, quota3_gen, hww 0 (Ne.symm hj)]
  · funext j
    fin_cases j <;> simp [gen3, Equiv.swap_apply_def]

end Quota

end Deference
end Agree
