/-
Agree.Profiles — stages 09, 10, 17: will profiles, agreement sets, rules, difference-makers.

Informal sources: 09.DEF1–3, 09.DEF5, 09.THM3, 10.THM2, 10.THM4, 10.THM8, 17.THM1.
Modelling choices made explicit here (each is a *definition*, not an axiom):
* a will is a `Set X` (bare set; hidden assumption 08 H10);
* a profile is a function `ι → Set X` (parties indexed by `ι`: identity by index, 01.ASM1);
* a rule is a function on *all* profiles (unrestricted domain), unless a hypothesis says otherwise.
-/
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

namespace Agree

/-- 09.DEF1. -/
abbrev Profile (ι X : Type*) := ι → Set X

variable {ι X Y : Type*}

/-- 09.DEF1: the agreement set `A(P) = ⋂ᵢ Lᵢ`. -/
def agreementSet (P : Profile ι X) : Set X := ⋂ i, P i

/-- 09.DEF5 (fitting): the chosen outcome lies in every will whenever that is possible. -/
def Fitting (f : Profile ι X → X) : Prop :=
  ∀ P, (agreementSet P).Nonempty → f P ∈ agreementSet P

/-- 09.DEF5 (anonymous): relabelling parties does not change the result. -/
def Anonymous (f : Profile ι X → Y) : Prop :=
  ∀ (π : Equiv.Perm ι) (P : Profile ι X), f (P ∘ π) = f P

/-- 09.DEF5 (neutral): relabelling outcomes relabels the result. -/
def Neutral (f : Profile ι X → X) : Prop :=
  ∀ (σ : Equiv.Perm X) (P : Profile ι X), f (fun i => σ '' P i) = σ (f P)

/-- 09.DEF3 (difference-maker). -/
def DifferenceMaker (f : Profile ι X → Y) (i : ι) : Prop :=
  ∃ P Q : Profile ι X, (∀ j, j ≠ i → P j = Q j) ∧ f P ≠ f Q

/-! ### 09.THM3 — anonymity excludes a leader -/

/-- 09.THM3: under anonymity, if one party is a difference-maker, every party is. -/
theorem anonymous_differenceMaker [DecidableEq ι] (f : Profile ι X → Y) (hA : Anonymous f)
    {i : ι} (hi : DifferenceMaker f i) (k : ι) : DifferenceMaker f k := by
  obtain ⟨P, Q, hPQ, hne⟩ := hi
  refine ⟨P ∘ Equiv.swap i k, Q ∘ Equiv.swap i k, ?_, ?_⟩
  · intro j hj
    simp only [Function.comp]
    apply hPQ
    intro h
    apply hj
    have := congrArg (Equiv.swap i k) h
    simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using this
  · rwa [hA, hA]

/-! ### Boundary: infinitely many parties (found while formalising)

Informally (09, 10.THM4) "i is the only difference-maker" was read as "the result depends only on
Lᵢ". That inference chains single-party changes. With infinitely many parties it fails: a rule can
depend on the profile while **no** party is a difference-maker. -/

/-- A "tail" rule on infinitely many parties: true iff, from some party on, everyone admits `true`. -/
def eventuallyTrue (P : Profile ℕ Bool) : Prop := ∃ N, ∀ n ≥ N, true ∈ P n

theorem eventuallyTrue_noDifferenceMaker (i : ℕ) : ¬ DifferenceMaker eventuallyTrue i := by
  rintro ⟨P, Q, hPQ, hne⟩
  apply hne
  have key : ∀ P Q : Profile ℕ Bool, (∀ j, j ≠ i → P j = Q j) →
      eventuallyTrue P → eventuallyTrue Q := by
    rintro P Q h ⟨N, hN⟩
    refine ⟨max N (i + 1), fun n hn => ?_⟩
    have hn1 : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : n ≠ i := by
      have : i + 1 ≤ n := le_trans (le_max_right _ _) hn
      omega
    rw [← h n hn2]
    exact hN n hn1
  exact propext ⟨key P Q hPQ, key Q P (fun j hj => (hPQ j hj).symm)⟩

theorem eventuallyTrue_nonconstant :
    eventuallyTrue (fun _ => Set.univ) ≠ eventuallyTrue (fun _ => ∅) := by
  intro h
  have h1 : eventuallyTrue (fun _ => Set.univ) := ⟨0, fun n _ => Set.mem_univ _⟩
  rw [h] at h1
  obtain ⟨N, hN⟩ := h1
  simpa using hN N le_rfl

/-- The finite side of the boundary: with finitely many parties, if no party other than `i` is a
difference-maker, the result depends only on `i`'s will. (Chains single-party changes.) -/
theorem depends_only_of_sole [Fintype ι] [DecidableEq ι] (f : Profile ι X → Y) (i : ι)
    (h : ∀ j, j ≠ i → ¬ DifferenceMaker f j) (P Q : Profile ι X) (hPQ : P i = Q i) :
    f P = f Q := by
  let R : Finset ι → Profile ι X := fun s k => if k ∈ s then Q k else P k
  have step : ∀ s, f (R s) = f P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [R]
    | @insert j s hj ih =>
      rw [← ih]
      by_cases hji : j = i
      · subst hji
        congr 1
        funext k
        by_cases hk : k = j
        · subst hk; simp [R, hj, hPQ]
        · simp [R, hk]
      · by_contra hne
        apply h j hji
        refine ⟨R (insert j s), R s, ?_, hne⟩
        intro k hk
        simp [R, hk]
  have hQ : R Finset.univ = Q := by funext k; simp [R]
  rw [← step Finset.univ, hQ]

/-! ### 10.THM2 — mutual authority -/

/-- 10.THM2: honoured mutual authority forces equal wills … -/
theorem mutual_authority_eq {L M : Set X} (h₁ : L ⊆ M) (h₂ : M ⊆ L) : L = M :=
  Set.Subset.antisymm h₁ h₂

/-- … and fixes nothing about their content: every common set satisfies both commitments. -/
theorem mutual_authority_any (L : Set X) : L ⊆ L ∧ L ⊆ L := ⟨le_rfl, le_rfl⟩

/-! ### 10.THM4 — leadership with delegation needs dependence

Hypothesis `hdep` is stated directly ("the result depends only on party `i`'s will"), because the
informal step from "sole difference-maker" to `hdep` needs finitely many parties (see above). -/

theorem leader_cannot_delegate [DecidableEq ι] (f : Profile ι X → X) (hfit : Fitting f)
    (i j : ι) (hij : j ≠ i) (hdep : ∀ P Q : Profile ι X, P i = Q i → f P = f Q)
    (P : Profile ι X) {a b : X} (ha : a ∈ P i) (hb : b ∈ P i) (hab : a ≠ b) : False := by
  classical
  set x := f P with hx
  let Q : Profile ι X := fun k => if k = i then P i else if k = j then P i \ {x} else Set.univ
  have hQi : Q i = P i := by simp [Q]
  have hfQ : f Q = x := hdep Q P hQi
  have hmem : ∀ z, z ∈ agreementSet Q ↔ z ∈ P i \ {x} := by
    intro z
    simp only [agreementSet, Set.mem_iInter]
    constructor
    · intro h
      have := h j
      simpa [Q, hij] using this
    · intro h k
      by_cases hk : k = i
      · subst hk
        simpa [Q] using h.1
      · by_cases hkj : k = j
        · subst hkj
          simpa [Q, hk] using h
        · simp [Q, hk, hkj]
  have hne : (agreementSet Q).Nonempty := by
    by_cases hax : a = x
    · refine ⟨b, (hmem b).2 ⟨hb, ?_⟩⟩
      intro hbx
      exact hab (hax.trans (Set.mem_singleton_iff.mp hbx).symm)
    · exact ⟨a, (hmem a).2 ⟨ha, by simpa using hax⟩⟩
  have hin := hfit Q hne
  rw [hfQ] at hin
  have := ((hmem x).1 hin).2
  simp at this

/-! ### 17.THM1 / 10.THM8 — tie-breaking

Finding while formalising: the informal 17.THM1 listed four hypotheses (anonymous, neutral,
fitting, resolute). Only **neutrality** and **resoluteness** (that `f` returns a single outcome)
are used, at the all-`X` profile. -/

/-- 17.THM1 (strengthened): no resolute rule on will profiles is neutral, when `X` has two
outcomes. Anonymity and fitting are not needed. Any number of parties, including zero. -/
theorem no_neutral_resolute [Nontrivial X] (f : Profile ι X → X) : ¬ Neutral f := by
  intro hN
  classical
  let P : Profile ι X := fun _ => Set.univ
  obtain ⟨w, hw⟩ := exists_ne (f P)
  have h := hN (Equiv.swap (f P) w) P
  have hP : (fun i => (Equiv.swap (f P) w) '' P i) = P := by
    funext i
    exact Set.image_univ_of_surjective (Equiv.surjective _)
  rw [hP, Equiv.swap_apply_left] at h
  exact hw h.symm

/-- 10.THM8, disagreement profile: two parties willing `{true}` and `{false}`. Here anonymity *is*
needed. This version survives if the domain excludes indifference profiles. -/
theorem no_anonymous_neutral_on_disagreement (f : Profile Bool Bool → Bool)
    (hA : Anonymous f) (hN : Neutral f) : False := by
  let P : Profile Bool Bool := fun b => {b}
  have h1 := hN (Equiv.swap true false) P
  have h2 := hA (Equiv.swap true false) P
  have hP : (fun i => (Equiv.swap true false) '' P i) = P ∘ Equiv.swap true false := by
    funext i
    cases i <;> simp [P, Set.image_singleton]
  rw [hP, h2] at h1
  cases hf : f P <;> rw [hf] at h1 <;> simp at h1

/-- Boundary (10.THM9): with one outcome there is nothing to break, and the trivial rule is
neutral. -/
theorem neutral_of_subsingleton [Subsingleton X] (x : X) :
    Neutral (fun _ : Profile ι X => x) := by
  intro σ P
  exact Subsingleton.elim _ _

end Agree
