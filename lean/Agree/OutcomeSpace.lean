/-
Stage 100. OutcomeSpace: the outcome set and its grain as explicit parameters of every agreement claim
(94.F1, 00.DEF1). Imports the stage-98 layer.

Plan.
* §0  Explicit frames. A claim is evaluated on (X, grain q : X → Y, wills, reading mode).
      Three-valued verdict over `HProfile` (98.THM5) as a function.
* §1  Refinement and coarsening: pullback, outer push (image), inner push (all refinements),
      saturation; what each preserves, weakens or loses.
* §2  The grain lattice: monotonicity of joint consistency; robust verdicts over candidate grains.
* §3  Different spaces per party (case 6): common refinement vs common coarsening.
* §4  About vs within: independence of meta-level and object-level joint consistency.
* §5  Regress: when establishing a space by prior agreement is vicious, and where it bottoms out.
* §6  Genuine incomparability vs insufficient knowledge of the identification.
* §7  Origin of the space: idle for the verdict; power over the verdict through the grain.

Free parameters: party type ι, fine outcome type X, coarse type Y, grain q, profiles, reading
maps, candidate grains, observer partitions, origins, legitimacy predicates.
Derived: images, preimages, saturations, verdicts, knowledge of verdicts.
-/
import Agree.AgreementLayers
import Mathlib.Tactic

namespace Agree.OutcomeSpace

open Agree Set Agree.AgreementLayers

/-! ## §0. Explicit frames and the three-valued verdict -/

section Verdict

inductive Verdict
  | agree
  | disagree
  | incomparable
  deriving DecidableEq

variable {ι M : Type}

open Classical in
/-- The three-valued verdict of 00.DEF1 as a function of the heterogeneous profile. -/
noncomputable def verdict (H : HProfile ι M) : Verdict :=
  if AgreementLayers.AgreeOn H then .agree else if DisagreeOn H then .disagree else .incomparable

theorem verdict_agree_iff (H : HProfile ι M) : verdict H = .agree ↔ AgreementLayers.AgreeOn H := by
  unfold verdict
  split_ifs with h1 h2 <;> simp_all

theorem verdict_disagree_iff (H : HProfile ι M) : verdict H = .disagree ↔ DisagreeOn H := by
  unfold verdict
  have t := (trichotomy H).2.1
  split_ifs with h1 h2
  · simp only [false_iff]; exact fun h => t ⟨h1, h⟩
  · simp [h2]
  · simp [h2]

theorem verdict_incomparable_iff (H : HProfile ι M) :
    verdict H = .incomparable ↔ ¬ Comparable H := by
  obtain ⟨h0, -, h2, h3⟩ := trichotomy H
  unfold verdict
  split_ifs with h1 h4
  · simp only [false_iff, not_not]; exact (by_contra fun hc => h2 ⟨h1, hc⟩)
  · simp only [false_iff, not_not]; exact (by_contra fun hc => h3 ⟨h4, hc⟩)
  · simp only [true_iff]
    rcases h0 with h | h | h
    · exact absurd h h1
    · exact absurd h h4
    · exact h

variable {X Y : Type}

/-- An explicit frame: the fine outcome type `X` and a grain `q : X → Y`. The claim is evaluated on
`Y`. Grain = the partition of `X` into fibres of `q`. -/
def frameH (q : X → Y) (P : Profile ι X) : HProfile ι Y := ⟨fun _ => X, P, fun _ => some q⟩

/-- Outer reading of a fine will at the grain: a coarse outcome is acceptable if some refinement is. -/
def push (q : X → Y) (P : Profile ι X) : Profile ι Y := fun i => q '' P i

/-- Pullback of coarse wills to the fine space. -/
def pull (q : X → Y) (Q : Profile ι Y) : Profile ι X := fun i => q ⁻¹' Q i

/-- Inner reading: a coarse outcome is acceptable if every refinement is. -/
def inner (q : X → Y) (P : Profile ι X) : Profile ι Y := fun i => {y | ∀ x, q x = y → x ∈ P i}

/-- A fine will is measurable at the grain (a union of fibres). -/
def Saturated (q : X → Y) (L : Set X) : Prop := q ⁻¹' (q '' L) = L

/-- A homogeneous frame is always comparable: the third value needs heterogeneity. [immediate] -/
theorem frame_comparable (q : X → Y) (P : Profile ι X) : Comparable (frameH q P) :=
  ⟨fun _ => q, fun _ => rfl⟩

/-- The framed claim is the outer reading's joint consistency. [one unfolding] -/
theorem agreeOn_frame_iff (q : X → Y) (P : Profile ι X) :
    AgreementLayers.AgreeOn (frameH q P) ↔ JointConsistent (push q P) := by
  constructor
  · rintro ⟨r, hr, hj⟩
    have : r = fun _ => q := read_unique hr (fun _ => rfl)
    subst this; exact hj
  · intro h; exact ⟨fun _ => q, fun _ => rfl, h⟩

open Classical in
theorem verdict_frame (q : X → Y) (P : Profile ι X) :
    verdict (frameH q P) =
      if JointConsistent (push q P) then Verdict.agree else Verdict.disagree := by
  split_ifs with h
  · exact (verdict_agree_iff _).2 ((agreeOn_frame_iff q P).2 h)
  · have hc := frame_comparable q P
    rcases (trichotomy (frameH q P)).1 with h1 | h1 | h1
    · exact absurd ((agreeOn_frame_iff q P).1 h1) h
    · exact (verdict_disagree_iff _).2 h1
    · exact absurd hc h1

end Verdict

/-! ## §1. Refinement and coarsening -/

section Grain

variable {ι X Y : Type}

theorem jc_of_jc_pull (q : X → Y) (Q : Profile ι Y) (h : JointConsistent (pull q Q)) :
    JointConsistent Q := by
  obtain ⟨x, hx⟩ := (jc_iff_exists _).1 h
  exact (jc_iff_exists _).2 ⟨q x, hx⟩

/-- Pullback along a surjective grain preserves and reflects joint consistency. -/
theorem jc_pull_iff {q : X → Y} (hq : Function.Surjective q) (Q : Profile ι Y) :
    JointConsistent (pull q Q) ↔ JointConsistent Q := by
  refine ⟨jc_of_jc_pull q Q, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (jc_iff_exists _).1 h
  obtain ⟨x, rfl⟩ := hq y
  exact (jc_iff_exists _).2 ⟨x, hy⟩

/-- Without surjectivity, pullback can lose joint consistency (the agreed coarse outcome has no
fine realisation). -/
theorem jc_pull_not_surj :
    JointConsistent (fun _ : Bool => ({false} : Set Bool)) ∧
      ¬ JointConsistent (pull (fun _ : Unit => true) (fun _ : Bool => ({false} : Set Bool))) := by
  refine ⟨(jc_iff_exists _).2 ⟨false, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := (jc_iff_exists _).1 h
  have := hx true
  simp [pull] at this

/-- The converse of `jc_pull_iff` (102 audit A7): with at least one party, pullback along q
preserves joint consistency for every profile exactly when q is surjective. -/
theorem jc_pull_preserves_iff_surjective [Nonempty ι] (q : X → Y) :
    (∀ Q : Profile ι Y, JointConsistent Q → JointConsistent (pull q Q)) ↔
      Function.Surjective q := by
  refine ⟨fun h y => ?_, fun hq Q hQ => (jc_pull_iff hq Q).2 hQ⟩
  have hQ : JointConsistent (fun _ : ι => ({y} : Set Y)) :=
    (jc_iff_exists _).2 ⟨y, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := (jc_iff_exists _).1 (h _ hQ)
  exact ⟨x, hx (Classical.arbitrary ι)⟩

theorem shared_pull_iff {q : X → Y} (hq : Function.Surjective q) (Q : Profile ι Y) :
    SharedStance (pull q Q) ↔ SharedStance Q := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨q x, hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨x, hy⟩

theorem meaningful_pull_iff {q : X → Y} (hq : Function.Surjective q) (L : Set Y) :
    Meaningful (q ⁻¹' L) ↔ Meaningful L := by
  unfold Meaningful Coherent TakesStance
  have h1 : (q ⁻¹' L).Nonempty ↔ L.Nonempty :=
    ⟨fun ⟨x, hx⟩ => ⟨q x, hx⟩, fun ⟨y, hy⟩ => by obtain ⟨x, rfl⟩ := hq y; exact ⟨x, hy⟩⟩
  have h2 : q ⁻¹' L = univ ↔ L = univ := by
    rw [← Set.preimage_univ (f := q)]; exact (Set.preimage_injective.2 hq).eq_iff
  rw [h1, Ne, Ne, h2]

theorem concord_pull_iff {q : X → Y} (hq : Function.Surjective q) (Q : Profile ι Y) :
    Concord (pull q Q) ↔ Concord Q := by
  unfold Concord; rw [jc_pull_iff hq, shared_pull_iff hq]

/-- Fit is pointwise: a fine outcome fits pulled-back wills iff its coarse image fits. [immediate] -/
theorem realised_pull_iff (q : X → Y) (Q : Profile ι Y) (x : X) :
    Realised (pull q Q) x ↔ Realised Q (q x) := by
  simp [Realised, agreementSet, pull]

/-- Outer coarsening preserves joint consistency. -/
theorem jc_push (q : X → Y) (P : Profile ι X) (h : JointConsistent P) :
    JointConsistent (push q P) := by
  obtain ⟨x, hx⟩ := (jc_iff_exists _).1 h
  exact (jc_iff_exists _).2 ⟨q x, fun i => ⟨x, hx i, rfl⟩⟩

/-- The noon / one-o'clock example. Fine outcomes: 0 = meet at noon, 1 = meet at one, 2 = no
meeting. Grain: meet or not. -/
def meetGrain : Fin 3 → Bool := fun x => decide (x ≠ 2)

def noonOne : Profile Bool (Fin 3) := fun i => if i then {0} else {1}

theorem push_noonOne (i : Bool) : push meetGrain noonOne i = {true} := by
  cases i <;> ext y <;> simp [push, noonOne, meetGrain]

/-- CEX: coarsening creates joint consistency, indeed concord with meaningful stances on both
levels, from fine wills that are jointly inconsistent. The fine profile has a shared stance
(both exclude "no meeting"), so the fine disagreement is not a disagreement about everything. -/
theorem coarsening_creates_concord :
    ¬ JointConsistent noonOne ∧ AllMeaningful noonOne ∧ SharedStance noonOne ∧
      Concord (push meetGrain noonOne) ∧ AllMeaningful (push meetGrain noonOne) := by
  have hp : push meetGrain noonOne = fun _ => ({true} : Set Bool) := funext push_noonOne
  refine ⟨fun h => ?_, fun i => ?_, ⟨2, fun i => ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (jc_iff_exists _).1 h
    have h1 := hx true; have h2 := hx false
    simp [noonOne] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  · cases i
    · refine ⟨⟨1, by simp [noonOne]⟩, fun h => ?_⟩
      have : (0 : Fin 3) ∈ noonOne false := h ▸ mem_univ _
      simp [noonOne] at this
    · refine ⟨⟨0, by simp [noonOne]⟩, fun h => ?_⟩
      have : (1 : Fin 3) ∈ noonOne true := h ▸ mem_univ _
      simp [noonOne] at this
  · cases i <;> simp [noonOne]
  · rw [hp]
    exact ⟨(jc_iff_exists _).2 ⟨true, fun _ => rfl⟩, ⟨false, fun _ => by simp⟩⟩
  · rw [hp]
    intro i
    refine ⟨⟨true, rfl⟩, fun h => ?_⟩
    have h' : ({true} : Set Bool) = univ := h
    have : false ∈ ({true} : Set Bool) := h' ▸ mem_univ _
    simp at this

/-- Outer coarsening reflects joint inconsistency for every two-party profile iff the grain is
injective, i.e. iff it is no coarsening at all. -/
theorem push_reflects_iff_injective (q : X → Y) :
    (∀ P : Profile Bool X, JointConsistent (push q P) → JointConsistent P) ↔
      Function.Injective q := by
  constructor
  · intro h a b hab
    by_contra hne
    have hjc : JointConsistent (push q (fun i : Bool => if i then ({a} : Set X) else {b})) :=
      (jc_iff_exists _).2 ⟨q a, fun i => by cases i <;> simp [push, hab]⟩
    obtain ⟨x, hx⟩ := (jc_iff_exists _).1 (h _ hjc)
    have h1 := hx true; have h2 := hx false
    simp at h1 h2
    exact hne (h1.symm.trans h2)
  · intro hq P h
    obtain ⟨y, hy⟩ := (jc_iff_exists _).1 h
    obtain ⟨x, hx, rfl⟩ := hy true
    refine (jc_iff_exists _).2 ⟨x, fun i => ?_⟩
    obtain ⟨x', hx', he⟩ := hy i
    rw [← hq he]; exact hx'

/-- A coarse shared stance gives a fine one (surjective grain). -/
theorem shared_of_shared_push {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X)
    (h : SharedStance (push q P)) : SharedStance P := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, rfl⟩ := hq y
  exact ⟨x, fun i hx => hy i ⟨x, hx, rfl⟩⟩

/-- CEX: coarsening loses shared stance and meaningfulness (the trivial grain). -/
theorem coarsening_loses_stance :
    SharedStance noonOne ∧ AllMeaningful noonOne ∧
      ¬ SharedStance (push (fun _ : Fin 3 => ()) noonOne) ∧
      ¬ TakesStance (push (fun _ : Fin 3 => ()) noonOne true) := by
  obtain ⟨-, hm, hs, -, -⟩ := coarsening_creates_concord
  refine ⟨hs, hm, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact hu true ⟨0, by simp [noonOne], rfl⟩
  · intro h
    apply h
    ext u; simp only [mem_univ, iff_true]
    exact ⟨0, by simp [noonOne], rfl⟩

/-- Coherence is exactly preserved by any coarsening. [immediate] -/
theorem coherent_push_iff (q : X → Y) (L : Set X) : Coherent (q '' L) ↔ Coherent L :=
  Set.image_nonempty

/-- A coarse stance gives a fine stance (surjective grain); the converse fails
(`coarsening_loses_stance`). -/
theorem takes_of_takes_push {q : X → Y} (hq : Function.Surjective q) (L : Set X)
    (h : TakesStance (q '' L)) : TakesStance L := by
  intro hL; apply h; rw [hL, Set.image_univ_of_surjective hq]

/-- Meaningfulness cannot be created by coarsening, only lost (surjective grain). -/
theorem meaningful_of_meaningful_push {q : X → Y} (hq : Function.Surjective q) (L : Set X)
    (h : Meaningful (q '' L)) : Meaningful L :=
  ⟨(coherent_push_iff q L).1 h.1, takes_of_takes_push hq L h.2⟩

theorem realised_push (q : X → Y) (P : Profile ι X) (x : X) (h : Realised P x) :
    Realised (push q P) (q x) := by
  simp only [Realised, agreementSet, mem_iInter] at h ⊢
  exact fun i => ⟨x, h i, rfl⟩

/-- CEX: coarse fit without fine fit (they meet, at a time neither willed alone). -/
theorem coarse_fit_not_fine :
    Realised (push meetGrain noonOne) (meetGrain 0) ∧ ¬ Realised noonOne 0 := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [Realised, agreementSet, mem_iInter]
    intro i; rw [push_noonOne]; rfl
  · simp only [Realised, agreementSet, mem_iInter] at h
    have := h false; simp [noonOne] at this

theorem saturated_iff (q : X → Y) (L : Set X) :
    Saturated q L ↔ ∀ x x', q x = q x' → x ∈ L → x' ∈ L := by
  constructor
  · intro h x x' he hx
    rw [← h]; exact ⟨x, hx, he⟩
  · intro h
    ext x; constructor
    · rintro ⟨x', hx', he⟩; exact h x' x he hx'
    · intro hx; exact ⟨x, hx, rfl⟩

/-- Pullbacks are saturated. [immediate] -/
theorem saturated_pull (q : X → Y) (L : Set Y) : Saturated q (q ⁻¹' L) := by
  rw [saturated_iff]; intro x x' he hx; simp only [mem_preimage] at hx ⊢; rwa [← he]

/-- On saturated wills coarsening is lossless for joint consistency. -/
theorem jc_push_iff_of_saturated [Nonempty ι] (q : X → Y) (P : Profile ι X)
    (hs : ∀ i, Saturated q (P i)) :
    JointConsistent (push q P) ↔ JointConsistent P := by
  refine ⟨fun h => ?_, jc_push q P⟩
  obtain ⟨y, hy⟩ := (jc_iff_exists _).1 h
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨x, -, rfl⟩ := hy i0
  exact (jc_iff_exists _).2 ⟨x, fun i => by rw [← hs i]; exact hy i⟩

end Grain

/-! ### Inner reading, adjunctions, responsiveness -/

section Inner

variable {ι X Y : Type}

/-- Galois connection, left half: outer coarsening ⊣ pullback. [immediate, Mathlib] -/
theorem push_subset_iff (q : X → Y) (L : Set X) (K : Set Y) : q '' L ⊆ K ↔ L ⊆ q ⁻¹' K :=
  Set.image_subset_iff

/-- Galois connection, right half: pullback ⊣ inner coarsening. So outer and inner readings are
the two canonical adjoints of pullback, not ad hoc choices. -/
theorem pull_subset_iff_inner (q : X → Y) (P : Profile ι X) (i : ι) (K : Set Y) :
    q ⁻¹' K ⊆ P i ↔ K ⊆ inner q P i := by
  constructor
  · intro h y hy x hx; exact h (show q x ∈ K from hx ▸ hy)
  · intro h x hx; exact h hx x rfl

theorem inner_subset_push {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X) (i : ι) :
    inner q P i ⊆ push q P i := by
  intro y hy
  obtain ⟨x, rfl⟩ := hq y
  exact ⟨x, hy x rfl, rfl⟩

/-- Coarse joint consistency under the inner reading gives fine joint consistency. -/
theorem jc_of_jc_inner {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X)
    (h : JointConsistent (inner q P)) : JointConsistent P := by
  obtain ⟨y, hy⟩ := (jc_iff_exists _).1 h
  obtain ⟨x, rfl⟩ := hq y
  exact (jc_iff_exists _).2 ⟨x, fun i => hy i x rfl⟩

/-- CEX: the inner reading can destroy fine joint consistency (both will "meet at noon"; neither
accepts every way of meeting, nor every way of not meeting). -/
theorem inner_destroys_jc :
    JointConsistent (fun _ : Bool => ({0} : Set (Fin 3))) ∧
      ¬ JointConsistent (inner meetGrain (fun _ : Bool => ({0} : Set (Fin 3)))) := by
  refine ⟨(jc_iff_exists _).2 ⟨0, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (jc_iff_exists _).1 h
  have := hy true
  cases y
  · have h2 := this 2 (by decide); simp at h2
  · have h1 := this 1 (by decide); simp at h1

theorem inner_eq_push_of_saturated {q : X → Y} (hq : Function.Surjective q) (P : Profile ι X)
    (hs : ∀ i, Saturated q (P i)) (i : ι) : inner q P i = push q P i := by
  refine Set.Subset.antisymm (inner_subset_push hq P i) ?_
  rintro y ⟨x, hx, rfl⟩ x' hx'
  exact (saturated_iff q _).1 (hs i) x x' hx'.symm hx

/-- CEX (102 audit A8): `inner_eq_push_of_saturated` needs surjectivity. Under the non-surjective
grain `Unit → Bool` the empty will is saturated, but its inner and outer readings differ. -/
theorem saturated_needs_surjective :
    Saturated (fun _ : Unit => true) (∅ : Set Unit) ∧
      inner (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit)) true ≠
        push (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit)) true := by
  refine ⟨by ext x; simp, ?_⟩
  intro h
  have hf : false ∈ inner (fun _ : Unit => true) (fun _ : Bool => (∅ : Set Unit)) true := by
    intro x hx; simp at hx
  rw [h] at hf
  simp [push] at hf

variable {A : Type}

/-- Responsiveness at the coarse grain lifts to the fine grain (surjective grain). -/
theorem responds_lift {q : X → Y} (hq : Function.Surjective q) (g : Profile ι Y → ι → A)
    {i j : ι} (h : Responds g i j) : Responds (fun P => g (push q P)) i j := by
  obtain ⟨P, Q, hPQ, hne⟩ := h
  refine ⟨pull q P, pull q Q, fun k hk => by simp only [pull, hPQ k hk], ?_⟩
  have e : ∀ R : Profile ι Y, push q (pull q R) = R :=
    fun R => funext fun k => Set.image_preimage_eq _ hq
  simpa only [e] using hne

/-- Responsiveness of the induced coarse response gives fine responsiveness. -/
theorem responds_of_pull (q : X → Y) (g : Profile ι X → ι → A) {i j : ι}
    (h : Responds (fun Q => g (pull q Q)) i j) : Responds g i j := by
  obtain ⟨P, Q, hPQ, hne⟩ := h
  exact ⟨pull q P, pull q Q, fun k hk => by simp only [pull, hPQ k hk], hne⟩

/-- A response that sees only a fine distinction. -/
def gFine : Profile Bool Bool → Bool → Prop := fun P i => (true ∈ P (!i) ↔ false ∈ P (!i))

/-- CEX: cross-responsiveness to fine distinctions is lost at the trivial grain. -/
theorem responsiveness_lost :
    CrossResponsive gFine ∧ ¬ CrossResponsive (fun Q => gFine (pull (fun _ : Bool => ()) Q)) := by
  refine ⟨fun i => ⟨!i, by cases i <;> decide, ?_⟩, fun h => ?_⟩
  · refine ⟨fun _ => univ, fun k => if k = !i then {true} else univ, fun k hk => by simp [hk], ?_⟩
    simp [gFine]
  · obtain ⟨j, -, P, Q, -, hne⟩ := h true
    apply hne
    simp [gFine, pull]

end Inner

/-! ## §2. The grain lattice -/

section Lattice

variable {ι X Y Z : Type}

theorem push_comp (f : Y → Z) (q : X → Y) (P : Profile ι X) :
    push (f ∘ q) P = push f (push q P) := funext fun i => Set.image_comp f q (P i)

/-- Joint consistency (outer reading) is upward closed in the grain order: agreement at a grain
gives agreement at every coarser grain; disagreement at a grain gives disagreement at every finer. -/
theorem jc_coarser (f : Y → Z) (q : X → Y) (P : Profile ι X) (h : JointConsistent (push q P)) :
    JointConsistent (push (f ∘ q) P) := by
  rw [push_comp]; exact jc_push f _ h

/-- Robust agreement over a family of candidate grains with a finest member is agreement at the
finest. -/
theorem robust_agree_iff_finest {κ : Type} {Yk : κ → Type} (g : ∀ k, X → Yk k) (k0 : κ)
    (hfin : ∀ k, ∃ f : Yk k0 → Yk k, g k = f ∘ g k0) (P : Profile ι X) :
    (∀ k, JointConsistent (push (g k) P)) ↔ JointConsistent (push (g k0) P) := by
  refine ⟨fun h => h k0, fun h k => ?_⟩
  obtain ⟨f, hf⟩ := hfin k
  rw [hf]; exact jc_coarser f _ P h

/-- Robust disagreement over candidate grains with a coarsest member is disagreement there. -/
theorem robust_disagree_iff_coarsest {κ : Type} {Yk : κ → Type} (g : ∀ k, X → Yk k) (k1 : κ)
    (hco : ∀ k, ∃ f : Yk k → Yk k1, g k1 = f ∘ g k) (P : Profile ι X) :
    (∀ k, ¬ JointConsistent (push (g k) P)) ↔ ¬ JointConsistent (push (g k1) P) := by
  refine ⟨fun h => h k1, fun h k hk => h ?_⟩
  obtain ⟨f, hf⟩ := hco k
  rw [hf]; exact jc_coarser f _ P hk

/-- The verdict depends on the grain: same fine wills, two grains, opposite verdicts. -/
theorem grain_matters :
    verdict (frameH id noonOne) = .disagree ∧ verdict (frameH meetGrain noonOne) = .agree := by
  obtain ⟨hn, -, -, ⟨hc, -⟩, -⟩ := coarsening_creates_concord
  have e : push (id : Fin 3 → Fin 3) noonOne = noonOne := funext fun i => Set.image_id _
  rw [verdict_frame, verdict_frame, e]
  simp [hn, hc]

/-- The trivial grain: joint consistency reduces to each party's coherence. -/
theorem jc_trivial_grain_iff (P : Profile ι X) :
    JointConsistent (push (fun _ : X => ()) P) ↔ ∀ i, Coherent (P i) := by
  rw [jc_iff_exists]
  constructor
  · rintro ⟨u, hu⟩ i
    obtain ⟨x, hx, -⟩ := hu i; exact ⟨x, hx⟩
  · intro h; exact ⟨(), fun i => by obtain ⟨x, hx⟩ := h i; exact ⟨x, hx, rfl⟩⟩

/-- At the trivial grain no coherent will takes a stance. -/
theorem trivial_grain_no_stance (L : Set X) (h : Coherent L) :
    ¬ TakesStance ((fun _ : X => ()) '' L) := by
  intro hs; apply hs
  ext u; simp only [mem_univ, iff_true]
  obtain ⟨x, hx⟩ := h; exact ⟨x, hx, rfl⟩

open Classical in
/-- Grain choice can manufacture concord: every profile of coherent wills with a shared stance
(jointly consistent or not) is in concord, with meaningful stances, at some surjective binary grain. -/
theorem grain_manufactures_concord [Nonempty ι] (P : Profile ι X) (hc : ∀ i, Coherent (P i))
    (hs : SharedStance P) :
    ∃ q : X → Bool, Function.Surjective q ∧ Concord (push q P) ∧ AllMeaningful (push q P) := by
  let q : X → Bool := fun x => decide (∃ i, x ∈ P i)
  have hp : ∀ i, push q P i = {true} := by
    intro i; ext b; constructor
    · rintro ⟨x, hx, rfl⟩; simp only [q, mem_singleton_iff, decide_eq_true_eq]; exact ⟨i, hx⟩
    · rintro rfl; obtain ⟨x, hx⟩ := hc i
      exact ⟨x, hx, by simp only [q, decide_eq_true_eq]; exact ⟨i, hx⟩⟩
  obtain ⟨x0, hx0⟩ := hs
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨q, ?_, ⟨(jc_iff_exists _).2 ⟨true, fun i => by rw [hp]; rfl⟩, ⟨false, fun i => by
    rw [hp]; simp⟩⟩, fun i => ?_⟩
  · intro b; cases b
    · exact ⟨x0, by simp only [q, decide_eq_false_iff_not, not_exists]; exact hx0⟩
    · obtain ⟨x, hx⟩ := hc i0
      exact ⟨x, by simp only [q, decide_eq_true_eq]; exact ⟨i0, hx⟩⟩
  · rw [hp]
    refine ⟨⟨true, rfl⟩, fun h => ?_⟩
    have h' : ({true} : Set Bool) = univ := h
    have : false ∈ ({true} : Set Bool) := h' ▸ mem_univ _
    simp at this

end Lattice

/-! ## §3. Different spaces per party (case 6) -/

section PerParty

variable {ι Ω M : Type} {Xi : ι → Type}

/-- Each party i has its own space `Xi i`, a surjection from a common refinement `Ω`, and a map to a
common coarsening `M`, the square commuting. Joint consistency on the refinement gives agreement on
the coarsening. The converse fails (`coarsening_creates_concord`, with p = id, r = meetGrain). -/
theorem refinement_imp_coarsening (p : ∀ i, Ω → Xi i) (r : ∀ i, Xi i → M) (c : Ω → M)
    (hc : ∀ i, r i ∘ p i = c) (L : ∀ i, Set (Xi i))
    (h : JointConsistent (fun i => p i ⁻¹' L i)) :
    AgreementLayers.AgreeOn (⟨Xi, L, fun i => some (r i)⟩ : HProfile ι M) := by
  obtain ⟨ω, hω⟩ := (jc_iff_exists _).1 h
  refine ⟨r, fun _ => rfl, (jc_iff_exists _).2 ⟨c ω, fun i => ⟨p i ω, hω i, ?_⟩⟩⟩
  rw [← hc i]; rfl

/-- Independent aspects (time vs place): coherent wills on independent coordinates are always
jointly consistent on the common refinement. -/
theorem independent_aspects_jc {X1 X2 : Type} (L1 : Set X1) (L2 : Set X2) (h1 : L1.Nonempty)
    (h2 : L2.Nonempty) :
    JointConsistent (fun i : Bool => if i then Prod.fst ⁻¹' L1 else (Prod.snd ⁻¹' L2 : Set (X1 × X2))) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact (jc_iff_exists _).2 ⟨(a, b), fun i => by cases i <;> simpa⟩

/-- ...and their only common coarsening is trivial: every map from either aspect is constant. -/
theorem join_of_independent_trivial {X1 X2 : Type} [Nonempty X1] [Nonempty X2] (r1 : X1 → M)
    (r2 : X2 → M) (h : ∀ a b, r1 a = r2 b) : ∃ m, (∀ a, r1 a = m) ∧ ∀ b, r2 b = m := by
  obtain ⟨a0⟩ := ‹Nonempty X1›; obtain ⟨b0⟩ := ‹Nonempty X2›
  exact ⟨r2 b0, fun a => h a b0, fun b => (h a0 b).symm.trans (h a0 b0)⟩

/-- Hence at any common coarsening of independent aspects every coherent will reads as the same
singleton: comparable, "agreeing", and no one takes a stance relative to the others. -/
theorem independent_aspects_talk_past {X1 X2 : Type} [Nonempty X1] [Nonempty X2] (r1 : X1 → M)
    (r2 : X2 → M) (h : ∀ a b, r1 a = r2 b) (L1 : Set X1) (L2 : Set X2) (h1 : L1.Nonempty)
    (h2 : L2.Nonempty) : r1 '' L1 = r2 '' L2 := by
  obtain ⟨m, hm1, hm2⟩ := join_of_independent_trivial r1 r2 h
  have e1 : r1 '' L1 = {m} := by
    ext y; constructor
    · rintro ⟨a, -, rfl⟩; exact hm1 a
    · rintro rfl; obtain ⟨a, ha⟩ := h1; exact ⟨a, ha, hm1 a⟩
  have e2 : r2 '' L2 = {m} := by
    ext y; constructor
    · rintro ⟨b, -, rfl⟩; exact hm2 b
    · rintro rfl; obtain ⟨b, hb⟩ := h2; exact ⟨b, hb, hm2 b⟩
  rw [e1, e2]

/-- Existence of a common space is trivial: any family of wills on any spaces is comparable via
`Unit`, where agreement reduces to each party's coherence. So "incomparable" can only mean: no
*admissible* reading, for a fixed common matter and a fixed class of maps. -/
theorem comparable_unit (L : ∀ i, Set (Xi i)) :
    let H : HProfile ι Unit := ⟨Xi, L, fun _ => some (fun _ => ())⟩
    Comparable H ∧ (AgreementLayers.AgreeOn H ↔ ∀ i, (L i).Nonempty) := by
  intro H
  refine ⟨⟨fun _ _ => (), fun _ => rfl⟩, ⟨?_, fun h => ⟨fun _ _ => (), fun _ => rfl, ?_⟩⟩⟩
  · rintro ⟨r, -, hj⟩ i
    obtain ⟨u, hu⟩ := (jc_iff_exists _).1 hj
    obtain ⟨x, hx, -⟩ := hu i; exact ⟨x, hx⟩
  · exact (jc_iff_exists _).2 ⟨(), fun i => by obtain ⟨x, hx⟩ := h i; exact ⟨x, hx, rfl⟩⟩

end PerParty

/-! ## §4. About the matter vs within it -/

section AboutWithin

/-- Meta-wills over two candidate grains (true = by the time, false = by whether we meet). -/
def metaP (a : Bool) : Profile Bool Bool := fun i => if a then {true} else {i}

/-- Within-wills on the fine space. -/
def withinP (b : Bool) : Profile Bool (Fin 3) := if b then fun _ => {0} else noonOne

theorem meaningful_singleton_bool (x : Bool) : Meaningful ({x} : Set Bool) :=
  ⟨⟨x, rfl⟩, fun h => by
    have : (!x) ∈ ({x} : Set Bool) := h ▸ mem_univ _
    cases x <;> simp at this⟩

theorem meaningful_singleton_fin3 (x : Fin 3) : Meaningful ({x} : Set (Fin 3)) :=
  ⟨⟨x, rfl⟩, fun h => by
    have h1 : (x + 1) ∈ ({x} : Set (Fin 3)) := h ▸ mem_univ _
    simp only [mem_singleton_iff] at h1
    fin_cases x <;> revert h1 <;> decide⟩

/-- Agreement about the matter (meta joint consistency over candidate grains) and agreement within
it (joint consistency on the fine space) are independent: all four combinations occur, with
meaningful stances at both levels. -/
theorem about_within_independent (a b : Bool) :
    (JointConsistent (metaP a) ↔ a = true) ∧ (JointConsistent (withinP b) ↔ b = true) ∧
      AllMeaningful (metaP a) ∧ AllMeaningful (withinP b) := by
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
  · cases a
    · simp only [Bool.false_eq_true, iff_false]
      exact not_jc_singletons
    · simp only [iff_true]
      exact (jc_iff_exists _).2 ⟨true, fun _ => rfl⟩
  · cases b
    · simp only [withinP, Bool.false_eq_true, ↓reduceIte, iff_false]
      exact coarsening_creates_concord.1
    · simp only [withinP, ↓reduceIte, iff_true]
      exact (jc_iff_exists _).2 ⟨0, fun _ => rfl⟩
  · cases a
    · exact meaningful_singleton_bool i
    · exact meaningful_singleton_bool true
  · cases b
    · cases i
      · exact meaningful_singleton_fin3 1
      · exact meaningful_singleton_fin3 0
    · exact meaningful_singleton_fin3 0

/-- Even unanimous agreement about the matter does not fix the within-verdict: which grain is
agreed decides it. Both parties will the time-grain: they disagree within; both will the
meeting-grain: they agree within. Same fine wills (noon vs one). -/
theorem agreed_grain_decides :
    JointConsistent (fun _ : Bool => ({true} : Set Bool)) ∧
      JointConsistent (fun _ : Bool => ({false} : Set Bool)) ∧
      ¬ JointConsistent (push id noonOne) ∧ JointConsistent (push meetGrain noonOne) := by
  obtain ⟨hn, -, -, ⟨hc, -⟩, -⟩ := coarsening_creates_concord
  refine ⟨(jc_iff_exists _).2 ⟨true, fun _ => rfl⟩, (jc_iff_exists _).2 ⟨false, fun _ => rfl⟩,
    ?_, hc⟩
  have e : push (id : Fin 3 → Fin 3) noonOne = noonOne := funext fun i => Set.image_id _
  rw [e]; exact hn

end AboutWithin

/-! ## §5. The regress -/

section Regress

/-- No infinite chain of strictly earlier establishments in discrete time. -/
theorem no_infinite_descent (t : ℕ → ℕ) : ¬ ∀ n, t (n + 1) < t n := by
  intro h
  have key : ∀ n, t n + n ≤ t 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => have := h n; omega
  have := key (t 0 + 1); omega

/-- Level n's space is established either by an agreement at level n+1 (`est n = true`) that is
strictly prior, or otherwise (given, discovered, mapped). Then above every level there is a level
not established by agreement: the tower bottoms out. -/
theorem grounded_of_prior (est : ℕ → Bool) (t : ℕ → ℕ)
    (h : ∀ n, est n = true → t (n + 1) < t n) (n : ℕ) : ∃ m, n ≤ m ∧ est m = false := by
  by_contra hc
  have hall : ∀ k, est (n + k) = true := fun k => by
    cases e : est (n + k)
    · exact absurd ⟨n + k, by omega, e⟩ hc
    · rfl
  exact no_infinite_descent (fun k => t (n + k)) (fun k => by
    have := h (n + k) (hall k); simpa [Nat.add_assoc] using this)

/-- Without the priority requirement the tower is not vicious: requiring agreement at every level
simultaneously is satisfiable (by neutral meta-wills). [immediate] -/
theorem tower_satisfiable {ι : Type} {C : ℕ → Type} [∀ n, Nonempty (C n)] :
    ∃ T : ∀ n, Profile ι (C n), ∀ n, JointConsistent (T n) :=
  ⟨fun _ _ => univ, fun _ => jc_univ⟩

/-- Over a single candidate, meta-agreement is mere coherence... -/
theorem singleton_meta_jc {ι : Type} (P : Profile ι Unit) :
    JointConsistent P ↔ ∀ i, Coherent (P i) := by
  rw [jc_iff_exists]
  constructor
  · rintro ⟨u, hu⟩ i; exact ⟨u, hu i⟩
  · intro h; exact ⟨(), fun i => by obtain ⟨u, hu⟩ := h i; cases u; exact hu⟩

/-- ...and no coherent meta-will takes a stance: the regress bottoms out in a level where there is
nothing to agree about. -/
theorem singleton_meta_no_stance (L : Set Unit) (h : Coherent L) : ¬ TakesStance L := by
  intro hs; apply hs; ext u; cases u
  obtain ⟨v, hv⟩ := h; cases v; simpa using hv

end Regress

/-! ## §6. Genuine incomparability vs insufficient knowledge -/

section Knowledge

variable {Ω C ι M : Type}

/-- The observer, with information partition π over candidate identifications, knows the verdict. -/
def KnowsVerdict (π : Ω → C) (H : Ω → HProfile ι M) (ω : Ω) (v : Verdict) : Prop :=
  ∀ ω', π ω' = π ω → verdict (H ω') = v

def KnowsComparable (π : Ω → C) (H : Ω → HProfile ι M) (ω : Ω) : Prop :=
  ∀ ω', π ω' = π ω → Comparable (H ω')

/-- Full information settles the verdict (no fourth value). [immediate] -/
theorem knows_of_injective {π : Ω → C} (hπ : Function.Injective π) (H : Ω → HProfile ι M)
    (ω : Ω) : KnowsVerdict π H ω (verdict (H ω)) := fun ω' h => by rw [hπ h]

/-- Candidate identifications (87.CEX1): party `false` reads its outcomes by `id` or by `not`. -/
def Hk (ω : Bool) : HProfile Bool Bool :=
  ⟨fun _ => Bool, fun _ => {true}, fun i => some (if i || ω then id else not)⟩

/-- No reading for party `false`. -/
def Hg (_ω : Bool) : HProfile Bool Bool :=
  ⟨fun _ => Bool, fun _ => {true}, fun i => if i then some id else none⟩

theorem Hk_true : verdict (Hk true) = .agree := by
  rw [verdict_agree_iff]
  refine ⟨fun _ => id, fun i => by simp [Hk], (jc_iff_exists _).2 ⟨true, fun i => ?_⟩⟩
  simp [Hk]

theorem Hk_false : verdict (Hk false) = .disagree := by
  rw [verdict_disagree_iff]
  refine ⟨fun i => if i then id else not, fun i => by cases i <;> simp [Hk], fun h => ?_⟩
  obtain ⟨x, hx⟩ := (jc_iff_exists _).1 h
  have h1 := hx true; have h2 := hx false
  simp [Hk] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)

theorem Hg_incomparable (ω : Bool) : ¬ Comparable (Hg ω) := fun ⟨r, hr⟩ => by
  have := hr false; simp [Hg] at this

/-- Insufficient knowledge: a common matter exists and the observer knows it (comparable in every
candidate), the true verdict is agree or disagree, yet the observer knows no verdict. -/
theorem insufficient_knowledge (ω : Bool) :
    (∀ ω', Comparable (Hk ω')) ∧ KnowsComparable (fun _ : Bool => ()) Hk ω ∧
      (∀ v, ¬ KnowsVerdict (fun _ : Bool => ()) Hk ω v) ∧
      (∀ ω', verdict (Hk ω') ≠ .incomparable) := by
  have hc : ∀ ω', Comparable (Hk ω') :=
    fun ω' => ⟨fun i => if i || ω' then id else not, fun i => rfl⟩
  refine ⟨hc, fun ω' _ => hc ω', fun v hv => ?_, fun ω' h => (verdict_incomparable_iff _).1 h (hc ω')⟩
  have a := hv true rfl; have b := hv false rfl
  rw [Hk_true] at a; rw [Hk_false] at b; rw [← a] at b; exact absurd b (by decide)

/-- Genuine incomparability: the observer knows the verdict "incomparable" (under any partition). -/
theorem genuine_incomparability (π : Bool → C) (ω : Bool) :
    KnowsVerdict π Hg ω .incomparable :=
  fun ω' _ => (verdict_incomparable_iff _).2 (Hg_incomparable ω')

/-- The two cases have the same wills; they differ only in which identifications are candidates. -/
theorem same_wills (ω ω' : Bool) : (Hk ω).will = (Hg ω').will := rfl

/-- Mixed: the observer does not even know whether the stances are comparable. -/
def Hm (ω : Bool) : HProfile Bool Bool := if ω then Hk true else Hg ω

theorem unknown_comparability (ω : Bool) :
    ¬ KnowsComparable (fun _ : Bool => ()) Hm ω ∧
      ∀ v, ¬ KnowsVerdict (fun _ : Bool => ()) Hm ω v := by
  have ht : verdict (Hm true) = .agree := Hk_true
  have hf : verdict (Hm false) = .incomparable :=
    (verdict_incomparable_iff _).2 (Hg_incomparable false)
  refine ⟨fun h => Hg_incomparable false (h false rfl), fun v hv => ?_⟩
  have a := hv true rfl; have b := hv false rfl
  rw [ht] at a; rw [hf] at b; rw [← a] at b; exact absurd b (by decide)

end Knowledge

/-! ## §7. The origin of the space -/

section Origin

inductive Origin (ι : Type)
  | external
  | discovered
  | joint
  | imposed (i : ι)
  | authorised
  | mapped

structure Scenario (ι M : Type) where
  origin : Origin ι
  H : HProfile ι M

variable {ι M : Type}

noncomputable def scenarioVerdict (s : Scenario ι M) : Verdict := verdict s.H

/-- Origin is idle for the verdict. [by construction] -/
theorem origin_idle (s t : Scenario ι M) (h : s.H = t.H) :
    scenarioVerdict s = scenarioVerdict t := by
  unfold scenarioVerdict; rw [h]

/-- A legitimacy-qualified claim: a separate conjunct with a free predicate on origins. -/
def LegitClaim (legit : Origin ι → Prop) (s : Scenario ι M) : Prop :=
  AgreementLayers.AgreeOn s.H ∧ legit s.origin

/-- Padoa pair: same profile, same verdict (agree), different origins, different legitimacy-qualified
claim. [by construction] -/
theorem legitimacy_padoa :
    let s : Scenario Bool Bool := ⟨.external, Hk true⟩
    let t : Scenario Bool Bool := ⟨.imposed false, Hk true⟩
    let legit : Origin Bool → Prop := fun o => ∀ i, o ≠ .imposed i
    s.H = t.H ∧ scenarioVerdict s = .agree ∧ scenarioVerdict t = .agree ∧
      LegitClaim legit s ∧ ¬ LegitClaim legit t := by
  intro s t legit
  have ha : AgreementLayers.AgreeOn (Hk true) := (verdict_agree_iff _).1 Hk_true
  refine ⟨rfl, Hk_true, Hk_true, ⟨ha, fun i h => by cases h⟩, fun h => h.2 false rfl⟩

end Origin


end Agree.OutcomeSpace
