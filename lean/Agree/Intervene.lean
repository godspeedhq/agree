/-
Stage 80 (12.OPEN4): interventions on necessarily linked wills.
Parties `true` = Ann, `false` = Ben where two parties are used.
-/
import Agree.Deference

namespace Agree
namespace Intervene

open Deference

variable {ι X Y : Type*}

/-- Necessary linkage: every admissible profile gives the members of `G` equal wills. -/
def LinkedOn (R : Set (Profile ι X)) (G : Set ι) : Prop :=
  ∀ P ∈ R, ∀ i ∈ G, ∀ j ∈ G, P i = P j

/-- The domain where all parties' wills are equal ("one will"). -/
def allEqual : Set (Profile ι X) := {P | ∀ i j, P i = P j}

theorem allEqual_linked : LinkedOn (allEqual (ι := ι) (X := X)) Set.univ :=
  fun _ hP i _ j _ => hP i j

/-! ## Reading (restricted): vacuity -/

/-- THM1 (vacuity). If `i` is linked to some `k ≠ i` on `R`, two admissible profiles that differ
only at `i` are equal. -/
theorem single_variation_trivial (R : Set (Profile ι X)) {i k : ι} (hik : k ≠ i)
    (hlink : ∀ P ∈ R, P i = P k) {P Q : Profile ι X} (hP : P ∈ R) (hQ : Q ∈ R)
    (hPQ : ∀ j, j ≠ i → P j = Q j) : P = Q := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [hlink P hP, hlink Q hQ, hPQ k hik]
  · exact hPQ j hj

/-- THM1. Under linkage of `i` with some other party, no rule has `i` as a difference-maker
within `R`. Generalises 39.THM1(b). Immediate. -/
theorem no_differenceMakerOn_of_linked (R : Set (Profile ι X)) (f : Profile ι X → Y)
    {i k : ι} (hik : k ≠ i) (hlink : ∀ P ∈ R, P i = P k) : ¬ DifferenceMakerOn R f i := by
  rintro ⟨P, hP, Q, hQ, hPQ, hne⟩
  exact hne (by rw [single_variation_trivial R hik hlink hP hQ hPQ])

/-- Non-vacuity witness: the linked domain is not trivial for the agreement set: the rule is
non-constant on it, so the absence of difference-makers is not because nothing varies. -/
theorem agreementSet_nonconstant_on_allEqual :
    ∃ P ∈ (allEqual : Set (Profile Bool Bool)), ∃ Q ∈ (allEqual : Set (Profile Bool Bool)),
      agreementSet P ≠ agreementSet Q := by
  refine ⟨fun _ => Set.univ, fun _ _ => rfl, fun _ => ∅, fun _ _ => rfl, fun h => ?_⟩
  have := congrArg (fun S : Set Bool => true ∈ S) h
  simp [agreementSet] at this

/-! ## Reading (ii): joint intervention -/

/-- Coalition `C` is a difference-maker within `R`: two admissible profiles agreeing off `C`
give different results. -/
def CoalitionDMOn (R : Set (Profile ι X)) (f : Profile ι X → Y) (C : Set ι) : Prop :=
  ∃ P ∈ R, ∃ Q ∈ R, (∀ j, j ∉ C → P j = Q j) ∧ f P ≠ f Q

/-- THM2. The grand coalition is a difference-maker within `R` iff `f` restricted to `R` is
non-constant. Immediate, and linkage plays no role. -/
theorem grand_coalition_iff (R : Set (Profile ι X)) (f : Profile ι X → Y) :
    CoalitionDMOn R f Set.univ ↔ ∃ P ∈ R, ∃ Q ∈ R, f P ≠ f Q := by
  constructor
  · rintro ⟨P, hP, Q, hQ, -, hne⟩
    exact ⟨P, hP, Q, hQ, hne⟩
  · rintro ⟨P, hP, Q, hQ, hne⟩
    exact ⟨P, hP, Q, hQ, fun j hj => absurd (Set.mem_univ j) hj, hne⟩

/-- CEX1. For a *proper* linked group the iff fails: three parties, `0` and `1` linked, the rule
reads party `2`. The rule is non-constant on `R`, but the linked group is not a difference-maker. -/
theorem proper_group_not_iff :
    let R : Set (Profile (Fin 3) Bool) := {P | P 0 = P 1}
    let f : Profile (Fin 3) Bool → Set Bool := fun P => P 2
    LinkedOn R {0, 1} ∧ (∃ P ∈ R, ∃ Q ∈ R, f P ≠ f Q) ∧ ¬ CoalitionDMOn R f {0, 1} := by
  intro R f
  refine ⟨?_, ⟨fun _ => ∅, rfl, fun _ => Set.univ, rfl, ?_⟩, ?_⟩
  · intro P hP i hi j hj
    have hP' : P 0 = P 1 := hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hP']
  · intro h
    have := congrArg (fun S : Set Bool => true ∈ S) h
    simp [f] at this
  · rintro ⟨P, -, Q, -, hoff, hne⟩
    exact hne (hoff 2 (by simp))

/-- THM3 (joint effect splits into single effects, finitely many parties). If two profiles that
agree off `C` give different results, some member of `C` is an unrestricted (09.DEF3)
difference-maker. So a joint difference-maker within any `R` contains a counterpossible one. -/
theorem joint_implies_member [Fintype ι] [DecidableEq ι] (f : Profile ι X → Y) (C : Set ι)
    {P Q : Profile ι X} (hoff : ∀ j, j ∉ C → P j = Q j) (hne : f P ≠ f Q) :
    ∃ j ∈ C, DifferenceMaker f j := by
  by_contra hcon
  push Not at hcon
  apply hne
  let S : Finset ι → Profile ι X := fun s k => if k ∈ s then Q k else P k
  have step : ∀ s, f (S s) = f P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert j s hj ih =>
      rw [← ih]
      by_cases hjC : j ∈ C
      · by_contra h
        apply hcon j hjC
        refine ⟨S (insert j s), S s, ?_, h⟩
        intro k hk
        simp [S, hk]
      · congr 1
        funext k
        by_cases hk : k = j
        · subst hk; simp [S, hj, hoff k hjC]
        · simp [S, hk]
  have hQ : S Finset.univ = Q := by funext k; simp [S]
  rw [← step Finset.univ, hQ]

/-- CEX2 (counterpossible without joint). Rule: what Ann admits and Ben does not. Under the
unrestricted reading Ann is a difference-maker; on the linked domain the rule is constant, so
not even the whole linked group makes a difference. -/
theorem counterpossible_without_joint :
    let f : Profile Bool Bool → Set Bool := fun P => P true \ P false
    DifferenceMaker f true ∧ ¬ CoalitionDMOn (allEqual : Set (Profile Bool Bool)) f Set.univ := by
  intro f
  refine ⟨⟨fun b => if b then Set.univ else ∅, fun _ => ∅, ?_, ?_⟩, ?_⟩
  · intro j hj
    cases j
    · rfl
    · exact absurd rfl hj
  · intro h
    have := congrArg (fun S : Set Bool => true ∈ S) h
    simp [f] at this
  · rintro ⟨P, hP, Q, hQ, -, hne⟩
    apply hne
    simp only [f, hP true false, hQ true false, Set.sdiff_self]

/-- CEX3 (joint without any counterpossible member: infinitely many parties). The tail rule of
`Profiles.lean`: on the all-equal domain the whole group makes a difference, yet no single party
is a difference-maker even counterpossibly. THM3 needs finiteness. -/
theorem joint_without_member_infinite :
    CoalitionDMOn (allEqual : Set (Profile ℕ Bool)) eventuallyTrue Set.univ ∧
      ∀ i, ¬ DifferenceMaker eventuallyTrue i :=
  ⟨⟨fun _ => Set.univ, fun _ _ => rfl, fun _ => ∅, fun _ _ => rfl,
    fun j hj => absurd (Set.mem_univ j) hj, eventuallyTrue_nonconstant⟩,
    eventuallyTrue_noDifferenceMaker⟩

/-! ## Reading (iii): structural surgery -/

/-- A mechanism: exogenous inputs `U`, a generator of profiles, and a surgery operation
`surg i v u` (set party `i`'s will to `v`, recompute the rest by the mechanism's equations).
Coherence: surgery sets `i` to `v`, and setting `i` to its actual value changes nothing. -/
structure Mech (ι X : Type*) where
  U : Type
  gen : U → Profile ι X
  surg : ι → Set X → U → Profile ι X
  surg_self : ∀ i v u, surg i v u i = v
  surg_actual : ∀ i u, surg i (gen u i) u = gen u

/-- Structural difference-maker: some surgery on `i`, at some background, changes the result. -/
def SurgDM (M : Mech ι X) (f : Profile ι X → Y) (i : ι) : Prop :=
  ∃ u v v', f (M.surg i v u) ≠ f (M.surg i v' u)

/-- THM4. If surgery on `i` leaves every other will at its generated value (no party's equation
reads `i`), a structural difference-maker is an unrestricted (09.DEF3) one. -/
theorem surgDM_le_counterpossible (M : Mech ι X) (f : Profile ι X → Y) (i : ι)
    (hloc : ∀ v u j, j ≠ i → M.surg i v u j = M.gen u j) (h : SurgDM M f i) :
    DifferenceMaker f i := by
  obtain ⟨u, v, v', hne⟩ := h
  exact ⟨M.surg i v u, M.surg i v' u, fun j hj => by rw [hloc v u j hj, hloc v' u j hj], hne⟩

/-- Common source: `W := u`, `L_Ann := W`, `L_Ben := W`. Surgery replaces one equation. -/
def commonSource (X : Type) : Mech Bool X where
  U := Set X
  gen := fun u _ => u
  surg := fun i v u j => if j = i then v else u
  surg_self := by intro i v u; simp
  surg_actual := by intro i u; funext j; by_cases h : j = i <;> simp [h]

/-- One-way: `L_Ann := u`, `L_Ben := L_Ann`. Surgery on Ann propagates to Ben; on Ben it does not. -/
def oneWay (X : Type) : Mech Bool X where
  U := Set X
  gen := fun u _ => u
  surg := fun i v u j => if i = true then v else (if j = false then v else u)
  surg_self := by intro i v u; cases i <;> simp
  surg_actual := by intro i u; funext j; cases i <;> cases j <;> simp

/-- CEX4 (Padoa pair). The two mechanisms have the **same generator** (so the same admissible
set `allEqual`), but for the rule "Ben's will" Ann is a structural difference-maker under the
one-way mechanism and not under the common source. Surgery verdicts are not fixed by `R`. -/
theorem padoa_mechanisms :
    (commonSource Bool).gen = (oneWay Bool).gen ∧
    Set.range (commonSource Bool).gen = (allEqual : Set (Profile Bool Bool)) ∧
    ¬ SurgDM (commonSource Bool) (fun P => P false) true ∧
    SurgDM (oneWay Bool) (fun P => P false) true := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · ext P
    constructor
    · rintro ⟨u, rfl⟩ i j; rfl
    · intro hP
      exact ⟨P true, funext fun j => (hP j true).symm⟩
  · rintro ⟨u, v, v', hne⟩
    exact hne rfl
  · refine ⟨(∅ : Set Bool), Set.univ, ∅, fun h => ?_⟩
    have := congrArg (fun S : Set Bool => true ∈ S) h
    simp [oneWay] at this

/-- THM5 (surgery on the common source = joint intervention). With one free source `W` copied to
every party, `W` is a total difference-maker (39.DEF1) iff the rule is non-constant on the
all-equal domain, i.e. iff the grand coalition is a difference-maker within it (THM2). -/
theorem source_total_iff [Nonempty ι] (f : Profile ι X → Y) :
    TotalDifferenceMaker (F := Unit) (fun w => fun (_ : ι) => w ()) f () ↔
      CoalitionDMOn (allEqual : Set (Profile ι X)) f Set.univ := by
  rw [grand_coalition_iff]
  obtain ⟨i0⟩ := ‹Nonempty ι›
  constructor
  · rintro ⟨w, w', -, hne⟩
    exact ⟨_, fun _ _ => rfl, _, fun _ _ => rfl, hne⟩
  · rintro ⟨P, hP, Q, hQ, hne⟩
    refine ⟨fun _ => P i0, fun _ => Q i0, fun j hj => absurd rfl hj, ?_⟩
    have eP : (fun (_ : ι) => P i0) = P := funext fun j => hP i0 j
    have eQ : (fun (_ : ι) => Q i0) = Q := funext fun j => hQ i0 j
    simpa [eP, eQ] using hne

end Intervene
end Agree
