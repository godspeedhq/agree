/-
Stage 105. Readings: three readings of a fine will at a coarser grain, claims that name their
frame, incomparability relative to admissible readings, and grain adequacy relative to a purpose.
Integration layer over stage 100 (`OutcomeSpace`) and stage 98 (`AgreementLayers`).

Plan.
* §1  Three readings at a grain q : X → Y, kept as separately named constructions:
      lenient (`push`, image), strict (`inner`), grain-respecting (`respecting`, defined only when
      every will is saturated for q). Relations, verdict ordering, coincidence, divergence.
* §2  A claim names space, grain, will and reading (`Claim`); the verdict is a function of the
      whole record and of no record with the reading or the grain dropped.
* §3  Incomparability relative to a stated set of admissible readings: under one reading, under
      every admissible reading, and comparability not known (epistemic, reusing 100's
      `KnowsComparable`, `Hk`, `Hg`, `Hm`).
* §4  Grain relative to a stated purpose p : X → Z. A grain is adequate when it merges nothing the
      purpose distinguishes. Adequate grains preserve the verdict on purpose-measurable wills;
      manufactured concord merges a distinction some will draws; verdict change and inadequacy are
      independent.

Free parameters: parties ι, fine type X, coarse type Y, grain q, the reading, profiles, the set of
admissible readings, observer partitions, the purpose p.
Derived: readings of profiles, verdicts, claim verdicts, adequacy, knowledge of comparability.
-/
import Agree.OutcomeSpace
import Mathlib.Tactic

namespace Agree.Readings

open Agree Set Agree.AgreementLayers Agree.OutcomeSpace

open Classical

/-! ## §1. Three readings -/

section ThreeReadings

variable {ι X Y : Type}

/-- The three readings of a fine will at a coarser grain. -/
inductive Reading
  | lenient
  | strict
  | respecting
  deriving DecidableEq

/-- Every will is a union of cells of the grain. -/
def RespectsGrain (q : X → Y) (P : Profile ι X) : Prop := ∀ i, Saturated q (P i)

/-- The grain-respecting reading: the image, defined only where every will respects the grain. -/
noncomputable def respecting (q : X → Y) (P : Profile ι X) : Option (Profile ι Y) :=
  if RespectsGrain q P then some (push q P) else none

/-- The reading of a fine profile at a grain under each reading; `none` means "no reading". -/
noncomputable def readAt : Reading → (X → Y) → Profile ι X → Option (Profile ι Y)
  | .lenient, q, P => some (push q P)
  | .strict, q, P => some (inner q P)
  | .respecting, q, P => respecting q P

/-- A read (or unread) coarse profile as a heterogeneous profile for 100's `verdict`. -/
def toH : Option (Profile ι Y) → HProfile ι Y
  | some Q => ofProfile Q
  | none => ⟨fun _ => Y, fun _ => ∅, fun _ => none⟩

/-- The verdict of a fine profile at a grain under a reading. -/
noncomputable def rverdict (r : Reading) (q : X → Y) (P : Profile ι X) : Verdict :=
  verdict (toH (readAt r q P))

theorem comparable_toH_some (Q : Profile ι Y) : Comparable (toH (some Q)) :=
  ⟨fun _ => id, fun _ => rfl⟩

theorem not_comparable_toH_none [Nonempty ι] : ¬ Comparable (toH (none : Option (Profile ι Y))) := by
  rintro ⟨r, hr⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := hr i
  simp [toH] at this

/-- A homogeneous profile read by the identity has the two-valued verdict. [one unfolding] -/
theorem verdict_ofProfile (Q : Profile ι Y) :
    verdict (ofProfile Q) = if JointConsistent Q then Verdict.agree else Verdict.disagree := by
  split_ifs with h
  · exact (verdict_agree_iff _).2 ((agreeOn_ofProfile Q).2 h)
  · rcases (trichotomy (ofProfile Q)).1 with h1 | h1 | h1
    · exact absurd ((agreeOn_ofProfile Q).1 h1) h
    · exact (verdict_disagree_iff _).2 h1
    · exact absurd ⟨fun _ => id, fun _ => rfl⟩ h1

theorem verdict_toH_none [Nonempty ι] :
    verdict (toH (none : Option (Profile ι Y))) = .incomparable :=
  (verdict_incomparable_iff _).2 not_comparable_toH_none

/-- [immediate] -/
theorem rverdict_lenient (q : X → Y) (P : Profile ι X) :
    rverdict .lenient q P = if JointConsistent (push q P) then .agree else .disagree :=
  verdict_ofProfile _

/-- The lenient reading is 100's framed claim `frameH`. -/
theorem rverdict_lenient_frame (q : X → Y) (P : Profile ι X) :
    rverdict .lenient q P = verdict (frameH q P) := by
  rw [rverdict_lenient, verdict_frame]

/-- [immediate] -/
theorem rverdict_strict (q : X → Y) (P : Profile ι X) :
    rverdict .strict q P = if JointConsistent (inner q P) then .agree else .disagree :=
  verdict_ofProfile _

theorem rverdict_respecting_of {q : X → Y} {P : Profile ι X} (h : RespectsGrain q P) :
    rverdict .respecting q P = if JointConsistent (push q P) then .agree else .disagree := by
  simp only [rverdict, readAt, respecting, h, ↓reduceIte]
  exact verdict_ofProfile _

theorem rverdict_respecting_of_not [Nonempty ι] {q : X → Y} {P : Profile ι X}
    (h : ¬ RespectsGrain q P) : rverdict .respecting q P = .incomparable := by
  simp only [rverdict, readAt, respecting, h, ↓reduceIte]
  exact verdict_toH_none

theorem rverdict_lenient_agree_iff (q : X → Y) (P : Profile ι X) :
    rverdict .lenient q P = .agree ↔ JointConsistent (push q P) := by
  rw [rverdict_lenient]; split_ifs with h <;> simp [h]

theorem rverdict_strict_agree_iff (q : X → Y) (P : Profile ι X) :
    rverdict .strict q P = .agree ↔ JointConsistent (inner q P) := by
  rw [rverdict_strict]; split_ifs with h <;> simp [h]

theorem rverdict_respecting_agree_iff [Nonempty ι] (q : X → Y) (P : Profile ι X) :
    rverdict .respecting q P = .agree ↔ RespectsGrain q P ∧ JointConsistent (push q P) := by
  by_cases h : RespectsGrain q P
  · rw [rverdict_respecting_of h]; split_ifs with hj <;> simp [h, hj]
  · rw [rverdict_respecting_of_not h]; simp [h]

/-- Lenient and strict readings are never incomparable (as with every
homogeneous reading). [immediate] -/
theorem rverdict_ne_incomparable (q : X → Y) (P : Profile ι X) :
    rverdict .lenient q P ≠ .incomparable ∧ rverdict .strict q P ≠ .incomparable := by
  rw [rverdict_lenient, rverdict_strict]
  constructor <;> split_ifs <;> simp

/-! ### Relations between the readings -/

/-- One direction needs no hypothesis: where the strict and lenient readings of a will coincide,
the will is saturated. -/
theorem saturated_of_inner_eq_push {q : X → Y} {P : Profile ι X} {i : ι}
    (hE : inner q P i = push q P i) : Saturated q (P i) := by
  rw [saturated_iff]
  intro x x' he hx
  have h1 : q x ∈ inner q P i := by rw [hE]; exact ⟨x, hx, rfl⟩
  exact h1 x' he.symm

/-- Per party: a will is saturated exactly when its strict and lenient readings coincide
(surjective grain). -/
theorem saturated_iff_inner_eq_push {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X)
    (i : ι) : Saturated q (P i) ↔ inner q P i = push q P i := by
  refine ⟨fun hs => ?_, saturated_of_inner_eq_push⟩
  refine Set.Subset.antisymm (inner_subset_push hq P i) ?_
  rintro y ⟨x, hx, rfl⟩ x' hx'
  exact (saturated_iff q _).1 hs x x' hx'.symm hx

theorem respects_iff_inner_eq_push {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X) :
    RespectsGrain q P ↔ inner q P = push q P :=
  ⟨fun h => funext fun i => (saturated_iff_inner_eq_push hq P i).1 (h i),
    fun h i => (saturated_iff_inner_eq_push hq P i).2 (congrFun h i)⟩

/-- The grain-respecting reading is defined exactly when the strict and lenient readings coincide
(surjective grain). -/
theorem respecting_isSome_iff {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X) :
    (respecting q P).isSome = true ↔ inner q P = push q P := by
  unfold respecting
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]; exact (respects_iff_inner_eq_push hq P).1 h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun e => h ((respects_iff_inner_eq_push hq P).2 e)

/-- CEX: without surjectivity the grain-respecting reading can be defined while the strict and
lenient readings differ (reuses 100's `saturated_needs_surjective`). -/
theorem defined_needs_surjective :
    (respecting (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit))).isSome = true ∧
      inner (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit)) ≠
        push (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit)) := by
  obtain ⟨hs, hne⟩ := saturated_needs_surjective
  refine ⟨?_, fun e => hne (congrFun e true)⟩
  have hR : RespectsGrain (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit)) := fun _ => hs
  simp only [respecting, hR, ↓reduceIte, Option.isSome_some]

/-! ### Verdict ordering -/

/-- strict agree ⇒ lenient agree (surjective grain). -/
theorem strict_agree_imp_lenient {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X)
    (h : rverdict .strict q P = .agree) : rverdict .lenient q P = .agree := by
  rw [rverdict_strict_agree_iff] at h
  rw [rverdict_lenient_agree_iff]
  exact jc_push q P (jc_of_jc_inner hq P h)

/-- grain-respecting agree ⇒ lenient agree. [immediate] -/
theorem respecting_agree_imp_lenient [Nonempty ι] (q : X → Y) (P : Profile ι X)
    (h : rverdict .respecting q P = .agree) : rverdict .lenient q P = .agree :=
  (rverdict_lenient_agree_iff q P).2 ((rverdict_respecting_agree_iff q P).1 h).2

/-- Where the grain-respecting reading is defined, strict agree ⇒ grain-respecting agree
(surjective grain). -/
theorem strict_agree_imp_respecting [Nonempty ι] {q : X → Y} (hq : Function.Surjective q)
    {P : Profile ι X} (hR : RespectsGrain q P) (h : rverdict .strict q P = .agree) :
    rverdict .respecting q P = .agree := by
  rw [rverdict_strict_agree_iff, (respects_iff_inner_eq_push hq P).1 hR] at h
  exact (rverdict_respecting_agree_iff q P).2 ⟨hR, h⟩

/-- ...and conversely: where defined, grain-respecting agree ⇒ strict agree (surjective grain). -/
theorem respecting_agree_imp_strict [Nonempty ι] {q : X → Y} (hq : Function.Surjective q)
    (P : Profile ι X) (h : rverdict .respecting q P = .agree) : rverdict .strict q P = .agree := by
  obtain ⟨hR, hj⟩ := (rverdict_respecting_agree_iff q P).1 h
  rw [rverdict_strict_agree_iff, (respects_iff_inner_eq_push hq P).1 hR]
  exact hj

/-- The grain-respecting verdict is the fine verdict where defined (no surjectivity needed). -/
theorem respecting_agree_iff_fine [Nonempty ι] (q : X → Y) (P : Profile ι X) :
    rverdict .respecting q P = .agree ↔ RespectsGrain q P ∧ JointConsistent P := by
  rw [rverdict_respecting_agree_iff]
  constructor
  · rintro ⟨h, hj⟩; exact ⟨h, (jc_push_iff_of_saturated q P h).1 hj⟩
  · rintro ⟨h, hj⟩; exact ⟨h, (jc_push_iff_of_saturated q P h).2 hj⟩

/-- The grain-respecting reading never manufactures a verdict: it is the fine verdict or no verdict
(incomparable). -/
theorem respecting_fine_or_incomparable [Nonempty ι] (q : X → Y) (P : Profile ι X) :
    rverdict .respecting q P = verdict (ofProfile P) ∨ rverdict .respecting q P = .incomparable := by
  by_cases h : RespectsGrain q P
  · left; rw [rverdict_respecting_of h, verdict_ofProfile, jc_push_iff_of_saturated q P h]
  · right; exact rverdict_respecting_of_not h

/-- Strict agree gives fine agreement (surjective grain; 100's `jc_of_jc_inner`). -/
theorem strict_agree_imp_fine {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X)
    (h : rverdict .strict q P = .agree) : JointConsistent P :=
  jc_of_jc_inner hq P ((rverdict_strict_agree_iff q P).1 h)

/-- The empty wills under the non-surjective grain `Unit → Bool`. -/
def emptyWills : Profile Bool Unit := fun _ => ∅

/-- CEX: `strict_agree_imp_respecting` needs surjectivity. The reading is defined, strict agrees
(vacuously, on the unrealised coarse outcome), grain-respecting disagrees. -/
theorem strict_respecting_needs_surjective :
    RespectsGrain (fun _ : Unit => true) emptyWills ∧
      rverdict .strict (fun _ : Unit => true) emptyWills = .agree ∧
      rverdict .respecting (fun _ : Unit => true) emptyWills = .disagree := by
  have hR : RespectsGrain (fun _ : Unit => true) emptyWills :=
    fun _ => saturated_needs_surjective.1
  refine ⟨hR, ?_, ?_⟩
  · rw [rverdict_strict_agree_iff]
    exact (jc_iff_exists _).2 ⟨false, fun i x hx => by simp at hx⟩
  · rw [rverdict_respecting_of hR,
      ite_eq_right_of_eq_false _ _ (eq_false (not_jc_of_empty _ true (by simp [push, emptyWills])))]

/-! ### Coincidence and divergence -/

/-- On wills that respect the grain all three readings give the fine verdict (surjective grain,
at least one party). -/
theorem readings_coincide_of_respects [Nonempty ι] {q : X → Y} (hq : Function.Surjective q)
    {P : Profile ι X} (h : RespectsGrain q P) (r : Reading) :
    rverdict r q P = verdict (ofProfile P) := by
  rw [verdict_ofProfile, ← jc_push_iff_of_saturated q P h]
  cases r
  · exact rverdict_lenient q P
  · rw [rverdict_strict, (respects_iff_inner_eq_push hq P).1 h]
  · exact rverdict_respecting_of h

/-- All three verdicts coincide exactly when every will respects the grain (surjective grain, at
least one party). -/
theorem readings_coincide_iff [Nonempty ι] {q : X → Y} (hq : Function.Surjective q)
    (P : Profile ι X) : (∀ r r', rverdict r q P = rverdict r' q P) ↔ RespectsGrain q P := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h r r' => by
    rw [readings_coincide_of_respects hq h, readings_coincide_of_respects hq h]⟩
  have e := h .lenient .respecting
  rw [rverdict_respecting_of_not hn] at e
  exact (rverdict_ne_incomparable q P).1 e

/-- Under an injective grain every will respects the grain. -/
theorem respects_of_injective {q : X → Y} (hq : Function.Injective q) (P : Profile ι X) :
    RespectsGrain q P := fun i => by
  rw [saturated_iff]; intro x x' e hx; rwa [← hq e]

/-- Under a bijective grain all three readings give the fine verdict. -/
theorem readings_coincide_of_bijective [Nonempty ι] {q : X → Y} (hq : Function.Bijective q)
    (P : Profile ι X) (r : Reading) : rverdict r q P = verdict (ofProfile P) :=
  readings_coincide_of_respects hq.2 (respects_of_injective hq.1 P) r

/-- CEX: the three readings can give three different verdicts on one frame. Noon vs one, judged by
whether they meet: lenient agree, strict disagree, grain-respecting incomparable. -/
theorem three_readings_diverge :
    rverdict .lenient meetGrain noonOne = .agree ∧ rverdict .strict meetGrain noonOne = .disagree ∧
      rverdict .respecting meetGrain noonOne = .incomparable := by
  refine ⟨(rverdict_lenient_agree_iff _ _).2 coarsening_creates_concord.2.2.2.1.1, ?_, ?_⟩
  · rw [rverdict_strict, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    intro h
    obtain ⟨y, hy⟩ := (jc_iff_exists _).1 h
    have := hy true
    cases y
    · have h2 := this 2 (by decide); simp [noonOne] at h2
    · have h1 := this 1 (by decide); simp [noonOne] at h1
  · refine rverdict_respecting_of_not fun h => ?_
    have := (saturated_iff meetGrain _).1 (h true) 0 1 (by decide) (by simp [noonOne])
    simp [noonOne] at this

theorem meetGrain_surjective : Function.Surjective meetGrain := by
  intro b; cases b
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩

end ThreeReadings

/-! ## §2. A claim names space, grain, will and reading -/

section Claims

/-- An agreement claim: fine space, coarse space, grain, will profile, reading. -/
structure Claim (ι : Type) where
  X : Type
  Y : Type
  grain : X → Y
  will : Profile ι X
  reading : Reading

/-- The verdict of a claim. It is a function of the whole record [by construction]. -/
noncomputable def claimVerdict {ι : Type} (c : Claim ι) : Verdict :=
  rverdict c.reading c.grain c.will

/-- The reading cannot be dropped: for any two different readings there is a frame (same space,
grain and wills) on which they give different verdicts. -/
theorem reading_not_droppable (r r' : Reading) (hne : r ≠ r') :
    ∃ (X Y : Type) (q : X → Y) (P : Profile Bool X),
      claimVerdict ⟨X, Y, q, P, r⟩ ≠ claimVerdict ⟨X, Y, q, P, r'⟩ := by
  refine ⟨Fin 3, Bool, meetGrain, noonOne, ?_⟩
  show rverdict r meetGrain noonOne ≠ rverdict r' meetGrain noonOne
  obtain ⟨h1, h2, h3⟩ := three_readings_diverge
  cases r <;> cases r' <;> simp [h1, h2, h3] at hne ⊢

/-- The grain cannot be dropped, under any reading: same space, wills and reading, two grains,
different verdicts. -/
theorem grain_not_droppable (r : Reading) :
    ∃ (X Y Y' : Type) (q : X → Y) (q' : X → Y') (P : Profile Bool X),
      claimVerdict ⟨X, Y, q, P, r⟩ ≠ claimVerdict ⟨X, Y', q', P, r⟩ := by
  have hn : ¬ JointConsistent noonOne := coarsening_creates_concord.1
  have fine_n : rverdict r (id : Fin 3 → Fin 3) noonOne = .disagree := by
    rw [readings_coincide_of_bijective Function.bijective_id, verdict_ofProfile, ite_eq_right_of_eq_false _ _ (eq_false hn)]
  obtain ⟨h1, -, h3⟩ := three_readings_diverge
  cases r
  · exact ⟨Fin 3, Fin 3, Bool, id, meetGrain, noonOne, by
      show rverdict _ _ _ ≠ rverdict _ _ _; rw [fine_n, h1]; decide⟩
  · obtain ⟨hj, hi⟩ := inner_destroys_jc
    refine ⟨Fin 3, Fin 3, Bool, id, meetGrain, fun _ => {0}, ?_⟩
    show rverdict _ _ _ ≠ rverdict _ _ _
    rw [readings_coincide_of_bijective Function.bijective_id, verdict_ofProfile, ite_eq_left_of_eq_true _ _ (eq_true hj),
      rverdict_strict, ite_eq_right_of_eq_false _ _ (eq_false hi)]
    decide
  · exact ⟨Fin 3, Fin 3, Bool, id, meetGrain, noonOne, by
      show rverdict _ _ _ ≠ rverdict _ _ _; rw [fine_n, h3]; decide⟩

end Claims

/-! ## §3. Incomparability relative to admissible readings -/

section Relative

variable {R ι M : Type}

/-- (a) Incomparable under a particular reading. -/
def IncomparableUnder (ρ : R → HProfile ι M) (a : R) : Prop := ¬ Comparable (ρ a)

/-- (b) Incomparable under every admissible reading. -/
def IncomparableAll (ρ : R → HProfile ι M) (A : Set R) : Prop := ∀ a ∈ A, IncomparableUnder ρ a

/-- Comparable relative to the admissible readings: some admissible reading compares. -/
def ComparableRel (ρ : R → HProfile ι M) (A : Set R) : Prop := ∃ a ∈ A, Comparable (ρ a)

/-- [immediate] -/
theorem incomparableAll_iff_not_comparableRel (ρ : R → HProfile ι M) (A : Set R) :
    IncomparableAll ρ A ↔ ¬ ComparableRel ρ A := by
  simp [IncomparableAll, IncomparableUnder, ComparableRel]

/-- (b) ⇒ (a) for a nonempty admissible set. [immediate] -/
theorem under_of_all {ρ : R → HProfile ι M} {A : Set R} (hA : A.Nonempty)
    (h : IncomparableAll ρ A) : ∃ a ∈ A, IncomparableUnder ρ a := by
  obtain ⟨a, ha⟩ := hA; exact ⟨a, ha, h a ha⟩

/-- With no admissible readings everything is incomparable under all of them, vacuously: the
nonemptiness hypothesis is needed. [immediate] -/
theorem all_of_empty (ρ : R → HProfile ι M) : IncomparableAll ρ ∅ := fun _ h => h.elim

/-- If an admissible reading is homogeneous (lenient or strict), nothing is incomparable under every
admissible reading. So "incomparable" has content only relative to a stated set that excludes such
readings (cf. 100's `comparable_unit`). [immediate] -/
theorem not_all_of_homogeneous {ρ : R → HProfile ι M} {A : Set R} {a : R} (ha : a ∈ A)
    {Q : Profile ι M} (h : ρ a = toH (some Q)) : ¬ IncomparableAll ρ A :=
  fun hall => hall a ha (h ▸ comparable_toH_some Q)

/-- The three readings of noon/one at the meeting grain. -/
noncomputable def rhoNoon (r : Reading) : HProfile Bool Bool := toH (readAt r meetGrain noonOne)

/-- CEX: (a) does not give (b). Incomparable under the grain-respecting reading, comparable under
the lenient one; all three readings admissible. -/
theorem under_not_all :
    IncomparableUnder rhoNoon .respecting ∧ ¬ IncomparableAll rhoNoon univ := by
  refine ⟨fun h => ?_, not_all_of_homogeneous (mem_univ .lenient) rfl⟩
  have := three_readings_diverge.2.2
  exact (verdict_incomparable_iff _).1 this h

/-- Whether noon is meant. -/
def noonGrain : Fin 3 → Bool := fun x => decide (x = 0)

/-- Grain-respecting readings of noon/one at two grains (meet or not; noon or not). -/
noncomputable def rhoTwoGrains (b : Bool) : HProfile Bool Bool :=
  toH (respecting (if b then meetGrain else noonGrain) noonOne)

/-- (b) with two distinct admissible readings: noon/one is incomparable under the grain-respecting
reading at both the meeting grain and the noon grain. -/
theorem all_two_grains : IncomparableAll rhoTwoGrains univ := by
  intro b _
  unfold IncomparableUnder rhoTwoGrains respecting
  rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
  · exact not_comparable_toH_none
  · intro h
    cases b
    · have := (saturated_iff noonGrain _).1 (h false) 1 2 (by decide) (by simp [noonOne])
      simp [noonOne] at this
    · have := (saturated_iff meetGrain _).1 (h true) 0 1 (by decide) (by simp [noonOne])
      simp [noonOne] at this

/-! ### (c) Comparability not known -/

variable {Ω C : Type}

def KnowsComparableRel (π : Ω → C) (ρ : Ω → R → HProfile ι M) (A : Set R) (ω : Ω) : Prop :=
  ∀ ω', π ω' = π ω → ComparableRel (ρ ω') A

def KnowsIncomparableRel (π : Ω → C) (ρ : Ω → R → HProfile ι M) (A : Set R) (ω : Ω) : Prop :=
  ∀ ω', π ω' = π ω → IncomparableAll (ρ ω') A

/-- (c) The observer cannot determine comparability relative to the admissible readings. -/
def ComparabilityUndetermined (π : Ω → C) (ρ : Ω → R → HProfile ι M) (A : Set R) (ω : Ω) :
    Prop :=
  ¬ KnowsComparableRel π ρ A ω ∧ ¬ KnowsIncomparableRel π ρ A ω

/-- With one admissible reading, relative knowledge of comparability is 100's `KnowsComparable`.
[immediate] -/
theorem knowsComparableRel_unit (π : Ω → C) (H : Ω → HProfile ι M) (ω : Ω) :
    KnowsComparableRel π (fun ω (_ : Unit) => H ω) univ ω ↔ KnowsComparable π H ω := by
  simp [KnowsComparableRel, ComparableRel, KnowsComparable]

/-- (c) is independent of (a) and (b): all four combinations occur, with 100's `Hm`, `Hg`, `Hk`
(one admissible reading, trivial observer partition). -/
theorem undetermined_independent (ω : Bool) :
    (ComparabilityUndetermined (fun _ : Bool => ()) (fun ω (_ : Unit) => Hm ω) univ ω) ∧
      IncomparableAll (fun _ : Unit => Hm false) univ ∧
      ¬ IncomparableUnder (fun _ : Unit => Hm true) () ∧
      (¬ ComparabilityUndetermined (fun _ : Bool => ()) (fun ω (_ : Unit) => Hg ω) univ ω ∧
        IncomparableAll (fun _ : Unit => Hg ω) univ) ∧
      (¬ ComparabilityUndetermined (fun _ : Bool => ()) (fun ω (_ : Unit) => Hk ω) univ ω ∧
        ¬ IncomparableUnder (fun _ : Unit => Hk ω) ()) := by
  have hk : ∀ ω', Comparable (Hk ω') := (insufficient_knowledge ω).1
  refine ⟨⟨fun h => (unknown_comparability ω).1 ((knowsComparableRel_unit _ _ ω).1 h),
    fun h => h true rfl () trivial (hk true)⟩, fun _ _ => Hg_incomparable false,
    fun h => h (hk true), ⟨fun h => h.2 fun ω' _ _ _ => Hg_incomparable ω',
    fun _ _ => Hg_incomparable ω⟩, ⟨fun h => h.1 fun ω' _ => ⟨(), trivial, hk ω'⟩,
    fun h => h (hk ω)⟩⟩

/-- Wills that do not separate noon from one. -/
def meetWills : Profile Bool (Fin 3) := fun _ => {x | x ≠ 2}

theorem meetWills_respects : RespectsGrain meetGrain meetWills := fun _ => by
  rw [saturated_iff]
  intro x x' e hx
  simp only [meetWills, mem_ofPred_eq] at hx ⊢
  revert e hx
  fin_cases x <;> fin_cases x' <;> decide

/-- (c) from not knowing the wills: the observer does not know whether the parties named exact times
(noon/one) or only "meet", so does not know whether the grain-respecting reading at the meeting
grain is defined. -/
theorem undetermined_by_wills (ω : Bool) :
    ComparabilityUndetermined (fun _ : Bool => ())
      (fun ω (_ : Unit) => toH (respecting meetGrain (if ω then noonOne else meetWills))) univ ω := by
  have hnot : ¬ RespectsGrain meetGrain noonOne := fun h => by
    have := (saturated_iff meetGrain _).1 (h true) 0 1 (by decide) (by simp [noonOne])
    simp [noonOne] at this
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, hc⟩ := h true rfl
    simp only [↓reduceIte, respecting, hnot] at hc
    exact not_comparable_toH_none hc
  · apply h false rfl () trivial
    simp only [Bool.false_eq_true, ↓reduceIte, respecting, meetWills_respects]
    exact comparable_toH_some _

end Relative

/-! ## §4. Grain relative to a stated purpose -/

section Purpose

variable {ι X Y Z : Type}

/-- A grain is adequate for a purpose p when it merges no outcomes the purpose distinguishes
(ker q ⊆ ker p). The purpose is stated data. -/
def Adequate (q : X → Y) (p : X → Z) : Prop := ∀ x x', q x = q x' → p x = p x'

theorem adequate_of_factor {q : X → Y} {p : X → Z} (f : Y → Z) (h : p = f ∘ q) : Adequate q p :=
  fun x x' e => by rw [h]; simp [e]

/-- Adequacy is factoring of the purpose through the grain. -/
theorem factor_of_adequate [Nonempty Z] {q : X → Y} {p : X → Z} (h : Adequate q p) :
    ∃ f : Y → Z, p = f ∘ q := by
  classical
  refine ⟨fun y => if hy : ∃ x, q x = y then p hy.choose else Classical.arbitrary Z,
    funext fun x => ?_⟩
  have hy : ∃ x', q x' = q x := ⟨x, rfl⟩
  show p x = (if hy : ∃ x', q x' = q x then p hy.choose else Classical.arbitrary Z)
  rw [dite_eq_left_of_eq_true (eq_true hy)]
  exact (h _ _ hy.choose_spec).symm

/-- With the purpose "see every outcome", adequacy is injectivity. [immediate] -/
theorem adequate_id_iff_injective (q : X → Y) : Adequate q (id : X → X) ↔ Function.Injective q :=
  Iff.rfl

theorem saturated_of_adequate {q : X → Y} {p : X → Z} (h : Adequate q p) {L : Set X}
    (hs : Saturated p L) : Saturated q L := by
  rw [saturated_iff] at hs ⊢
  exact fun x x' e hx => hs x x' (h x x' e) hx

/-- Adequate coarsening preserves the verdict, under every reading, for wills that draw only
distinctions the purpose requires (surjective grain, at least one party). -/
theorem adequate_preserves_verdict [Nonempty ι] {q : X → Y} {p : X → Z}
    (hq : Function.Surjective q) (h : Adequate q p) {P : Profile ι X}
    (hs : ∀ i, Saturated p (P i)) (r : Reading) : rverdict r q P = verdict (ofProfile P) :=
  readings_coincide_of_respects hq (fun i => saturated_of_adequate h (hs i)) r

/-- Concord is preserved by a coarsening the wills respect (surjective grain, at least one
party). -/
theorem concord_push_iff_of_respects [Nonempty ι] {q : X → Y} (hq : Function.Surjective q)
    {P : Profile ι X} (h : RespectsGrain q P) : Concord (push q P) ↔ Concord P := by
  unfold Concord
  rw [jc_push_iff_of_saturated q P h]
  refine and_congr_right fun _ => ⟨shared_of_shared_push hq P, ?_⟩
  rintro ⟨x, hx⟩
  exact ⟨q x, fun i ⟨x', hx', e⟩ => hx i ((saturated_iff q _).1 (h i) x' x e hx')⟩

theorem adequate_preserves_concord [Nonempty ι] {q : X → Y} {p : X → Z}
    (hq : Function.Surjective q) (h : Adequate q p) {P : Profile ι X}
    (hs : ∀ i, Saturated p (P i)) : Concord (push q P) ↔ Concord P :=
  concord_push_iff_of_respects hq fun i => saturated_of_adequate h (hs i)

/-- Manufactured joint consistency merges a distinction some will draws. -/
theorem manufacture_requires_merge [Nonempty ι] {q : X → Y} {P : Profile ι X}
    (h : JointConsistent (push q P)) (hn : ¬ JointConsistent P) :
    ∃ i x x', q x = q x' ∧ x ∈ P i ∧ x' ∉ P i := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  exact hn ((jc_push_iff_of_saturated q P fun i => (saturated_iff q _).2 (hc i)).1 h)

/-- If every will draws only purpose-required distinctions, manufactured joint consistency merges
a distinction the purpose requires; so the grain is inadequate. -/
theorem manufacture_merges_required [Nonempty ι] {q : X → Y} {p : X → Z} {P : Profile ι X}
    (hs : ∀ i, Saturated p (P i)) (h : JointConsistent (push q P)) (hn : ¬ JointConsistent P) :
    (∃ x x', q x = q x' ∧ p x ≠ p x') ∧ ¬ Adequate q p := by
  obtain ⟨i, x, x', e, hx, hx'⟩ := manufacture_requires_merge h hn
  have hne : p x ≠ p x' := fun hp => hx' ((saturated_iff p _).1 (hs i) x x' hp hx)
  exact ⟨⟨x, x', e, hne⟩, fun ha => hne (ha x x' e)⟩

/-- An adequate grain never reports lenient agreement that the purpose's own grain denies. -/
theorem jc_push_of_adequate [Nonempty ι] {q : X → Y} {p : X → Z} (h : Adequate q p)
    (P : Profile ι X) (hj : JointConsistent (push q P)) : JointConsistent (push p P) := by
  obtain ⟨y, hy⟩ := (jc_iff_exists _).1 hj
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨x0, -, e0⟩ := hy i0
  refine (jc_iff_exists _).2 ⟨p x0, fun i => ?_⟩
  obtain ⟨x, hx, e⟩ := hy i
  exact ⟨x, hx, h x x0 (e.trans e0.symm)⟩

/-- Characterisation: a grain is adequate for a purpose exactly when, for every two-party profile,
lenient agreement at the grain implies lenient agreement at the purpose. Generalises 100's
`push_reflects_iff_injective` (purpose = id). -/
theorem adequate_iff_no_false_agree (q : X → Y) (p : X → Z) :
    Adequate q p ↔
      ∀ P : Profile Bool X, JointConsistent (push q P) → JointConsistent (push p P) := by
  refine ⟨fun h P => jc_push_of_adequate h P, fun h x x' e => by_contra fun hne => ?_⟩
  have hjc : JointConsistent (push q (fun i : Bool => if i then ({x} : Set X) else {x'})) :=
    (jc_iff_exists _).2 ⟨q x, fun i => by cases i <;> simp [push, e]⟩
  obtain ⟨z, hz⟩ := (jc_iff_exists _).1 (h _ hjc)
  have h1 := hz true; have h2 := hz false
  simp [push] at h1 h2
  exact hne (h1.symm.trans h2)

/-- CEX: inadequate without changing the verdict. The purpose needs the exact time (p = id); the
meeting grain merges noon and one; but the wills do not separate them, so every reading gives the
fine verdict (agree). -/
theorem inadequate_verdict_unchanged :
    ¬ Adequate meetGrain (id : Fin 3 → Fin 3) ∧
      (∀ r, rverdict r meetGrain meetWills = verdict (ofProfile meetWills)) ∧
      verdict (ofProfile meetWills) = .agree := by
  refine ⟨fun h => absurd (h 0 1 (by decide)) (by decide),
    readings_coincide_of_respects meetGrain_surjective meetWills_respects, ?_⟩
  rw [verdict_ofProfile,
    ite_eq_left_of_eq_true _ _ (eq_true ((jc_iff_exists _).2 ⟨0, fun _ => by simp [meetWills]⟩))]

/-- CEX: the verdict changes under an adequate grain. The purpose needs only whether they meet
(p = meetGrain); the grain is the purpose's own; noon vs one disagree finely, agree leniently at
the grain, and are incomparable under the grain-respecting reading. -/
theorem adequate_verdict_changes :
    Adequate meetGrain meetGrain ∧ verdict (ofProfile noonOne) = .disagree ∧
      rverdict .lenient meetGrain noonOne = .agree ∧
      rverdict .respecting meetGrain noonOne = .incomparable := by
  obtain ⟨h1, -, h3⟩ := three_readings_diverge
  refine ⟨fun _ _ e => e, ?_, h1, h3⟩
  rw [verdict_ofProfile, ite_eq_right_of_eq_false _ _ (eq_false coarsening_creates_concord.1)]

end Purpose

end Agree.Readings
