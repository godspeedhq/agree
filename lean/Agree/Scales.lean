/-
Stage 99. Scales (consolidation of 95). Graded wills without a universally shared scale.
(1) which graded notions survive per-party re-scaling; (2) will vs evaluation from the act law;
(3) binary wills as the top cut of graded wills; invariance table.
-/
import Agree.WillOrders
import Agree.AgreementLayers

namespace Agree.Scales

open Agree Agree.WillShape Agree.WillOrders Agree.AgreementLayers

/-! ## 0. Re-scaling and ordinal content -/

section Rescale

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- Per-party re-scaling: party `i` applies its own map `φ i` to its degrees. -/
def rescale (φ : ι → D → D') (P : ι → X → D) : ι → X → D' := fun i x => φ i (P i x)

/-- Ordinal content of a graded profile: each party's weak order on outcomes. -/
def OrdOf (P : ι → X → D) : ι → X → X → Prop := fun i x y => P i x ≤ P i y

/-- Per-party strictly monotone re-scaling keeps every party's ordering. -/
theorem ordOf_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (P : ι → X → D) :
    OrdOf (rescale φ P) = OrdOf P := by
  funext i x y
  exact propext (hφ i).le_iff_le

/-- Converse: two profiles with the same orderings are related by a per-party map that is strictly
monotone on the range of the party's degrees. So "same ordinal content" is exactly "related by
per-party order-preserving re-scaling" (on the degrees actually used). -/
theorem rescale_of_same_ord [Nonempty D'] (P : ι → X → D) (Q : ι → X → D')
    (h : OrdOf P = OrdOf Q) :
    ∃ f : ι → D → D', (∀ i, StrictMonoOn (f i) (Set.range (P i))) ∧ Q = rescale f P := by
  classical
  have hle : ∀ i x y, P i x ≤ P i y ↔ Q i x ≤ Q i y := fun i x y => by
    have := congrFun (congrFun (congrFun h i) x) y
    simp only [OrdOf] at this
    rw [this]
  let f : ι → D → D' := fun i d =>
    if hd : ∃ x, P i x = d then Q i hd.choose else Classical.arbitrary D'
  have hf : ∀ i x, f i (P i x) = Q i x := by
    intro i x
    have hd : ∃ y, P i y = P i x := ⟨x, rfl⟩
    simp only [f, hd]
    have hc := hd.choose_spec
    exact le_antisymm ((hle i _ _).1 hc.le) ((hle i _ _).1 hc.ge)
  refine ⟨f, ?_, ?_⟩
  · rintro i _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hf, hf]
    exact lt_of_not_ge fun hyx => (not_le.2 hxy) ((hle i y x).2 hyx)
  · funext i x
    exact (hf i x).symm

end Rescale

/-! ## 1(i). Acceptable outcomes: per-party thresholds and anchors -/

section Acceptable

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- Cuts move with the scale: the cut of a re-scaled will at the image threshold is the old cut. -/
theorem cut_rescale (φ : D → D') (hφ : StrictMono φ) (g : X → D) (t : D) :
    cut (fun x => φ (g x)) (φ t) = cut g t := by
  ext x
  exact hφ.le_iff_le

/-- Agreement on acceptable outcomes with each party's own threshold: joint consistency of the
per-party "acceptable to me" sets. -/
def ThrAgree (t : ι → D) (P : ι → X → D) : Prop := JointConsistent (fun i => cut (P i) (t i))

/-- Per-party threshold agreement survives per-party re-scaling, provided each threshold is carried
along with its party's scale. [by construction: the threshold is transported] -/
theorem thrAgree_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (t : ι → D)
    (P : ι → X → D) : ThrAgree (fun i => φ i (t i)) (rescale φ P) ↔ ThrAgree t P := by
  unfold ThrAgree rescale
  simp only [cut_rescale _ (hφ _)]

/-- With one threshold for all, threshold agreement is agreement to a degree (95). Immediate. -/
theorem thrAgree_const (d : D) (P : ι → X → D) : ThrAgree (fun _ => d) P ↔ AgreeDeg d P := by
  rw [agreeDeg_iff]
  exact jc_iff_exists _

/-- A common scale, relative to each party's own scale, is exactly a level-indexed system of
per-party thresholds: agreement to common degree `d'` is threshold agreement at `φᵢ⁻¹ d'`. -/
theorem agreeDeg_common_scale_iff (φ : ι → D ≃o D') (P : ι → X → D) (d' : D') :
    AgreeDeg d' (rescale (fun i => φ i) P) ↔ ThrAgree (fun i => (φ i).symm d') P := by
  rw [agreeDeg_iff, ThrAgree, jc_iff_exists]
  refine exists_congr fun x => forall_congr' fun i => ?_
  show d' ≤ φ i (P i x) ↔ (φ i).symm d' ≤ P i x
  rw [← (φ i).le_iff_le, OrderIso.apply_symm_apply]

/-- Conversely every per-party threshold pattern is agreement to one common degree on some
per-party translated scale. So at a single level a common scale carries no more information
than a choice of per-party thresholds. -/
theorem thresholds_as_common_degree (t : ι → ℤ) (d : ℤ) (P : ι → X → ℤ) :
    (∀ i, StrictMono (fun v : ℤ => v - t i + d)) ∧
    (AgreeDeg d (rescale (fun i v => v - t i + d) P) ↔ ThrAgree t P) := by
  refine ⟨fun i a b h => by simp only; omega, ?_⟩
  rw [agreeDeg_iff, ThrAgree, jc_iff_exists]
  refine exists_congr fun x => forall_congr' fun i => ?_
  simp only [rescale, cut, Set.mem_ofPred_eq]
  omega

/-- Acceptable to party `i`: at least as good, by `i`'s own lights, as `i`'s anchor outcome. -/
def AnchorAgree (a : ι → X) (P : ι → X → D) : Prop :=
  JointConsistent (fun i => {x | P i (a i) ≤ P i x})

/-- Anchored agreement is ordinal: no threshold needs transporting. -/
theorem anchorAgree_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (a : ι → X)
    (P : ι → X → D) : AnchorAgree a (rescale φ P) ↔ AnchorAgree a P := by
  unfold AnchorAgree rescale
  simp only [(hφ _).le_iff_le]

/-- (f) check: with one public anchor and the weak reading, anchored agreement is trivial (the
anchor itself qualifies). It has content only with per-party anchors or the strict reading. -/
theorem anchorAgree_const_trivial (a₀ : X) (P : ι → X → D) : AnchorAgree (fun _ => a₀) P :=
  ⟨a₀, Set.mem_iInter.2 fun _ => le_refl _⟩

/-- Strict reading with one public anchor (a status quo): some outcome every party finds
strictly better than the anchor. -/
def ImproveAgree (a : X) (P : ι → X → D) : Prop := ∃ x, ∀ i, P i a < P i x

theorem improveAgree_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (a : X)
    (P : ι → X → D) : ImproveAgree a (rescale φ P) ↔ ImproveAgree a P := by
  unfold ImproveAgree rescale
  simp only [(hφ _).lt_iff_lt]

/-- An anchor graded the same by every party is a calibration point: anchored agreement is then
strict agreement to that common degree. -/
theorem improve_calibrated (a : X) (d : D) (P : ι → X → D) (h : ∀ i, P i a = d) :
    ImproveAgree a P ↔ ∃ x, ∀ i, d < P i x := by
  unfold ImproveAgree
  simp only [h]

/-- Non-injective (merely monotone) re-scaling can destroy anchored agreement. -/
theorem improve_not_weakMono :
    ImproveAgree false (fun (_ : Unit) (x : Bool) => if x then (1 : ℕ) else 0) ∧
    Monotone (fun _ : ℕ => (0 : ℕ)) ∧
    ¬ ImproveAgree false (rescale (fun _ _ => (0 : ℕ))
        (fun (_ : Unit) (x : Bool) => if x then (1 : ℕ) else 0)) := by
  refine ⟨⟨true, fun _ => by simp⟩, monotone_const, ?_⟩
  rintro ⟨x, hx⟩
  exact lt_irrefl _ (hx ())

/-- The single-common-degree notion is not invariant under per-party translations (95.CEX2 on
an affine scale). -/
def T0 : Bool → Bool → ℤ := fun _ x => if x then 2 else 1

theorem agreeDeg_not_translation_invariant :
    (∀ i : Bool, StrictMono (fun v : ℤ => if i then v else v - 1)) ∧
    AgreeDeg 2 T0 ∧ ¬ AgreeDeg 2 (rescale (fun i (v : ℤ) => if i then v else v - 1) T0) := by
  refine ⟨fun i a b h => by cases i <;> simp <;> omega, (agreeDeg_iff _ _).2
    ⟨true, fun i => by simp [T0]⟩, ?_⟩
  rw [agreeDeg_iff]
  rintro ⟨x, hx⟩
  have := hx false
  cases x <;> simp [rescale, T0] at this

/-- Under a common strictly monotone map (threshold carried along) the common degree survives. -/
theorem agreeDeg_common_rescale (ψ : D → D') (hψ : StrictMono ψ) (d : D) (P : ι → X → D) :
    AgreeDeg (ψ d) (rescale (fun _ => ψ) P) ↔ AgreeDeg d P := by
  rw [← thrAgree_const, ← thrAgree_const]
  exact thrAgree_rescale (fun _ => ψ) (fun _ => hψ) (fun _ => d) P

/-- The common graded set (95's graph-wise intersection) is not a function of the parties'
orderings: it presupposes interpersonal identification of degrees. -/
theorem common_graded_not_ordinal :
    ¬ ∃ F : (Bool → Bool → Bool → Prop) → Set (ℕ × Bool),
      ∀ P : Bool → GradedWill Bool ℕ, agreementSet (fun i => hyp (P i)) = F (OrdOf P) := by
  rintro ⟨F, hF⟩
  obtain ⟨hord, h1, h2⟩ := degree_needs_common_scale
  have hsame : OrdOf S1 = OrdOf S2 := by
    funext i x y; exact propext (hord i x y)
  have e : agreementSet (fun i => hyp (S1 i)) = agreementSet (fun i => hyp (S2 i)) := by
    rw [hF S1, hF S2, hsame]
  exact h2 ((agreeDeg_of_common S1 S2 e 2).1 h1)

end Acceptable

/-! ## 1(ii). Relative ordering -/

section Ordering

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- All parties order every pair of outcomes alike. -/
def SameOrder (P : ι → X → D) : Prop := ∀ i j x y, P i x ≤ P i y ↔ P j x ≤ P j y

/-- Parties `i` and `j` rank `x, y` oppositely (a Kendall discordance). -/
def Discordant (P : ι → X → D) (i j : ι) (x y : X) : Prop := P i x < P i y ∧ P j y < P j x

theorem sameOrder_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (P : ι → X → D) :
    SameOrder (rescale φ P) ↔ SameOrder P := by
  unfold SameOrder rescale
  simp only [(hφ _).le_iff_le]

theorem discordant_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (P : ι → X → D)
    (i j : ι) (x y : X) : Discordant (rescale φ P) i j x y ↔ Discordant P i j x y := by
  unfold Discordant rescale
  simp only [(hφ _).lt_iff_lt]

open Classical in
/-- Kendall distance between two parties: the number of discordant ordered pairs. -/
noncomputable def kendall [Fintype X] (P : ι → X → D) (i j : ι) : ℕ :=
  (Finset.univ.filter fun p : X × X => Discordant P i j p.1 p.2).card

theorem kendall_rescale [Fintype X] (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i))
    (P : ι → X → D) (i j : ι) : kendall (rescale φ P) i j = kendall P i j := by
  unfold kendall
  congr 1
  ext p
  simp only [Finset.mem_filter, discordant_rescale φ hφ]

/-- Same orderings means zero Kendall distance between every pair of parties. -/
theorem kendall_zero_of_sameOrder [Fintype X] {P : ι → X → D} (h : SameOrder P) (i j : ι) :
    kendall P i j = 0 := by
  unfold kendall
  rw [Finset.card_eq_zero]
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨hxy, hyx⟩
  exact (not_le.2 hyx) ((h i j x y).1 hxy.le)

/-- A merely monotone map can create ties and so manufacture same-ordering. -/
theorem sameOrder_not_weakMono :
    ¬ SameOrder (fun (i x : Bool) => if i = x then (1 : ℕ) else 0) ∧
    SameOrder (rescale (fun _ _ => (0 : ℕ)) (fun (i x : Bool) => if i = x then (1 : ℕ) else 0)) := by
  refine ⟨fun h => ?_, fun _ _ _ _ => by simp [rescale]⟩
  have := (h true false true false).2 (by simp)
  simp at this

end Ordering

/-! ## 1(iii). Preferred outcome -/

section Top

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

def IsTop (P : ι → X → D) (i : ι) (x : X) : Prop := ∀ y, P i y ≤ P i x

/-- A common most-preferred outcome. -/
def CommonTop (P : ι → X → D) : Prop := ∃ x, ∀ i, IsTop P i x

/-- Common top is joint consistency of the per-party top sets. Immediate. -/
theorem commonTop_iff_jc (P : ι → X → D) :
    CommonTop P ↔ JointConsistent (fun i => {x | IsTop P i x}) := by
  rw [jc_iff_exists]; rfl

theorem commonTop_rescale (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (P : ι → X → D) :
    CommonTop (rescale φ P) ↔ CommonTop P := by
  unfold CommonTop IsTop rescale
  simp only [(hφ _).le_iff_le]

/-- Merely monotone maps preserve a common top (forward only). -/
theorem commonTop_monotone (φ : ι → D → D') (hφ : ∀ i, Monotone (φ i)) (P : ι → X → D)
    (h : CommonTop P) : CommonTop (rescale φ P) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun i y => hφ i (hx i y)⟩

/-- ... but do not reflect it: collapsing creates a common top where there was none. -/
theorem commonTop_not_reflected :
    ¬ CommonTop (fun (i x : Bool) => if i = x then (1 : ℕ) else 0) ∧
    CommonTop (rescale (fun _ _ => (0 : ℕ)) (fun (i x : Bool) => if i = x then (1 : ℕ) else 0)) := by
  refine ⟨?_, ⟨true, fun _ _ => le_refl _⟩⟩
  rintro ⟨x, hx⟩
  cases x
  · have := hx true true; simp at this
  · have := hx false false; simp at this

end Top

/-! ## 1(iv). Comparisons across parties: levels and intensities -/

section Levels

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- Maximin-best ("most agreed"): the worst-off party's degree at `x` is at least that at any `y`.
For finitely many parties `∀ j, ∃ i, P i y ≤ P j x` is `min_i P i y ≤ min_j P j x`. -/
def MaximinBest (P : ι → X → D) (x : X) : Prop := ∀ y j, ∃ i, P i y ≤ P j x

/-- Level comparison survives a common strictly monotone map. -/
theorem maximinBest_common (ψ : D → D') (hψ : StrictMono ψ) (P : ι → X → D) (x : X) :
    MaximinBest (rescale (fun _ => ψ) P) x ↔ MaximinBest P x := by
  unfold MaximinBest rescale
  simp only [hψ.le_iff_le]

def M0 : Bool → Bool → ℤ := fun i x => if i then (if x then 1 else 0) else (if x then 1 else 2)

/-- ... but not a per-party translation. -/
theorem maximinBest_not_translation :
    MaximinBest M0 true ∧
    ¬ MaximinBest (rescale (fun i (v : ℤ) => if i then v else v - 2) M0) true := by
  refine ⟨?_, ?_⟩
  · intro y j; cases y <;> cases j <;> exact ⟨true, by simp [M0]⟩
  · intro h
    obtain ⟨i, hi⟩ := h false false
    cases i <;> simp [rescale, M0] at hi

end Levels

section Cardinal

variable {ι X : Type*}

/-- Utilitarian best: maximal sum of degrees. -/
def SumBest [Fintype ι] (P : ι → X → ℚ) (x : X) : Prop := ∀ y, ∑ i, P i y ≤ ∑ i, P i x

/-- Invariant under a common positive scale factor with per-party shifts: sums need a common unit,
not a common zero. -/
theorem sumBest_affine [Fintype ι] (a : ℚ) (ha : 0 < a) (b : ι → ℚ) (P : ι → X → ℚ) (x : X) :
    SumBest (rescale (fun i v => a * v + b i) P) x ↔ SumBest P x := by
  unfold SumBest rescale
  have key : ∀ y, ∑ i, (a * P i y + b i) = a * ∑ i, P i y + ∑ i, b i := by
    intro y; rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [key, add_le_add_iff_right]
  exact forall_congr' fun y => mul_le_mul_iff_of_pos_left ha

def U0 : Bool → Bool → ℚ := fun i x => if i then (if x then 1 else 0) else (if x then 0 else 2)

/-- Not invariant under per-party positive scaling (no common unit). -/
theorem sumBest_not_scale :
    SumBest U0 false ∧ ¬ SumBest (rescale (fun i v => (if i then 3 else 1) * v) U0) false := by
  refine ⟨fun y => ?_, fun h => ?_⟩
  · cases y <;> norm_num [U0]
  · have := h true
    norm_num [rescale, U0] at this

def U1 : Bool → Bool → ℚ := fun i x => if x then (if i then 0 else 3) else 2

/-- Not invariant under a common strictly monotone non-affine map (cubing). -/
theorem sumBest_not_common_monotone :
    StrictMono (fun v : ℚ => v ^ 3) ∧ SumBest U1 false ∧
    ¬ SumBest (rescale (fun _ v => v ^ 3) U1) false := by
  refine ⟨Odd.strictMono_pow (by decide), fun y => ?_, fun h => ?_⟩
  · cases y <;> norm_num [U1]
  · have := h true
    norm_num [rescale, U1] at this

/-- Interpersonal intensity: `i` prefers `y` over `x` more strongly than `j` does. -/
def MoreIntense (P : ι → X → ℚ) (i j : ι) (x y : X) : Prop := P j y - P j x < P i y - P i x

/-- Invariant under a common positive scale factor with per-party shifts. -/
theorem moreIntense_affine (a : ℚ) (ha : 0 < a) (b : ι → ℚ) (P : ι → X → ℚ) (i j : ι)
    (x y : X) : MoreIntense (rescale (fun k v => a * v + b k) P) i j x y ↔ MoreIntense P i j x y := by
  unfold MoreIntense rescale
  have e : ∀ k, a * P k y + b k - (a * P k x + b k) = a * (P k y - P k x) := fun k => by ring
  rw [e, e]
  exact mul_lt_mul_iff_of_pos_left ha

def I0 : Bool → Bool → ℚ := fun i x => if i then (if x then 1 else 0) else (if x then 2 else 0)

/-- Not invariant under per-party positive scaling. -/
theorem moreIntense_not_scale :
    MoreIntense I0 false true false true ∧
    ¬ MoreIntense (rescale (fun i v => (if i then 1 else 1 / 4) * v) I0) false true false true := by
  refine ⟨?_, ?_⟩
  · norm_num [MoreIntense, I0]
  · norm_num [MoreIntense, rescale, I0]

def I1 : Bool → Bool → ℚ := fun i x => if i then (if x then 2 else 0) else (if x then 4 else 3)

/-- Not invariant under a common strictly monotone non-affine map. -/
theorem moreIntense_not_common_monotone :
    MoreIntense I1 true false false true ∧
    ¬ MoreIntense (rescale (fun _ v => v ^ 3) I1) true false false true := by
  refine ⟨?_, ?_⟩
  · norm_num [MoreIntense, I1]
  · norm_num [MoreIntense, rescale, I1]

/-- Intrapersonal intensity: `i` prefers `x → y` more than `z → w`. Cardinal, not interpersonal. -/
def IntraMore (P : ι → X → ℚ) (i : ι) (x y z w : X) : Prop := P i w - P i z < P i y - P i x

/-- Invariant under per-party positive affine maps (different units and zeros per party). -/
theorem intraMore_affine (a b : ι → ℚ) (ha : ∀ i, 0 < a i) (P : ι → X → ℚ) (i : ι)
    (x y z w : X) :
    IntraMore (rescale (fun k v => a k * v + b k) P) i x y z w ↔ IntraMore P i x y z w := by
  unfold IntraMore rescale
  have e : ∀ u v : X, a i * P i v + b i - (a i * P i u + b i) = a i * (P i v - P i u) :=
    fun u v => by ring
  rw [e, e]
  exact mul_lt_mul_iff_of_pos_left (ha i)

/-- Not invariant under a common (hence per-party) strictly monotone map. -/
theorem intraMore_not_monotone :
    IntraMore (fun (_ : Unit) (v : ℚ) => v) () 0 2 3 4 ∧
    ¬ IntraMore (rescale (fun _ v => v ^ 3) (fun (_ : Unit) (v : ℚ) => v)) () 0 2 3 4 := by
  refine ⟨?_, ?_⟩
  · norm_num [IntraMore]
  · norm_num [IntraMore, rescale]

end Cardinal

/-! ## 1. General principle: uniform ordinal encodings give scale-free overlap -/

section General

variable {ι X D D' Y : Type*}

/-- If an encoding of graded wills into sets ignores strictly monotone re-scaling, so does overlap
under it, party by party. Top sets and anchored cuts are such encodings; the cut at a fixed
degree is not. -/
theorem overlap_ordinal (e : (X → D) → Set Y) (e' : (X → D') → Set Y)
    (φ : ι → D → D') (he : ∀ i (g : X → D), e' (fun x => φ i (g x)) = e g) (P : ι → X → D) :
    OverlapAgr e' (rescale φ P) ↔ OverlapAgr e P := by
  unfold OverlapAgr rescale
  simp only [he]

end General

/-! ## 2. Will and evaluation: role from the act law -/

section Roles

variable {X D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- Graded act law: the choice from every finite menu is maximal for the attitude. -/
def GuidesG (g : X → D) (ch : Finset X → X) : Prop := ∀ F : Finset X, ∀ y ∈ F, g y ≤ g (ch F)

/-- Choice law of the tree: the act chosen is on the menu. -/
def OnMenu (ch : Finset X → X) : Prop := ∀ F : Finset X, F.Nonempty → ch F ∈ F

/-- The act law sees only ordinal content: degrees beyond the ordering are not fixed by action. -/
theorem guidesG_rescale (φ : D → D') (hφ : StrictMono φ) (g : X → D) (ch : Finset X → X) :
    GuidesG (fun x => φ (g x)) ch ↔ GuidesG g ch := by
  unfold GuidesG
  simp only [hφ.le_iff_le]

/-- Divergence (costly restraint on the menu `{a, b}`) forbids both attitudes guiding. -/
theorem not_both_guide [DecidableEq X] (g e : X → D) (ch : Finset X → X) (hch : OnMenu ch)
    {a b : X} (hg : g a < g b) (he : e b < e a) : ¬ (GuidesG g ch ∧ GuidesG e ch) := by
  rintro ⟨G, E⟩
  have hm := hch {a, b} ⟨a, by simp⟩
  have h1 := G {a, b} b (by simp)
  have h2 := E {a, b} a (by simp)
  rcases Finset.mem_insert.1 hm with h | h
  · rw [h] at h1; exact absurd h1 (not_le.2 hg)
  · rw [Finset.mem_singleton.1 h] at h2; exact absurd h2 (not_le.2 he)

/-- Labelled mind: a will, an evaluation (same type), and a choice function. -/
structure Mind (X D : Type*) where
  will : X → D
  eval : X → D
  ch : Finset X → X

/-- Role-free data: the unlabelled pair of attitudes and the choice. -/
def roleFree (m : Mind X D) : Set (X → D) × (Finset X → X) := ({m.will, m.eval}, m.ch)

/-- Without any law, the role is not definable from the material: swapping labels keeps the
role-free data. [model; near-immediate] -/
theorem role_not_from_material :
    ¬ ∃ F : Set (Bool → ℕ) × (Finset Bool → Bool) → (Bool → ℕ),
      ∀ m : Mind Bool ℕ, m.will = F (roleFree m) := by
  rintro ⟨F, hF⟩
  let g : Bool → ℕ := fun x => if x then 1 else 0
  let h : Bool → ℕ := fun _ => 0
  have e1 := hF ⟨g, h, fun _ => true⟩
  have e2 := hF ⟨h, g, fun _ => true⟩
  have hs : roleFree (⟨g, h, fun _ => true⟩ : Mind Bool ℕ) = roleFree ⟨h, g, fun _ => true⟩ := by
    simp [roleFree, Set.pair_comm]
  have := congrFun (e1.trans (hs ▸ e2.symm) : g = h) true
  simp [g, h] at this

/-- Role from law: among minds obeying the act law and the choice law whose two attitudes diverge
somewhere, the will is determined by the role-free data. -/
theorem role_from_law [DecidableEq X] (m m' : Mind X D)
    (hm : GuidesG m.will m.ch ∧ OnMenu m.ch) (hm' : GuidesG m'.will m'.ch ∧ OnMenu m'.ch)
    (hdiv : ∃ a b, m.will a < m.will b ∧ m.eval b < m.eval a)
    (hsame : roleFree m = roleFree m') : m'.will = m.will := by
  obtain ⟨a, b, hab, hba⟩ := hdiv
  have hpair : ({m.will, m.eval} : Set (X → D)) = {m'.will, m'.eval} := congrArg Prod.fst hsame
  have hch : m.ch = m'.ch := congrArg Prod.snd hsame
  have hw : m'.will ∈ ({m.will, m.eval} : Set (X → D)) := hpair ▸ Set.mem_insert _ _
  rcases hw with h | h
  · exact h
  · exfalso
    apply not_both_guide m.will m.eval m.ch hm.2 hab hba
    refine ⟨hm.1, ?_⟩
    rw [← h, hch]
    exact hm'.1

/-- Without divergence the act law cannot tell the roles apart: two labelled minds with the same
role-free data, both obeying the laws, with different wills. -/
def chTop (F : Finset Bool) : Bool := if true ∈ F then true else false

theorem onMenu_chTop : OnMenu chTop := by
  intro F ⟨y, hy⟩
  unfold chTop
  split_ifs with h
  · exact h
  · cases y
    · exact hy
    · exact absurd hy h

theorem guides_chTop (g : Bool → ℕ) (hg : g false ≤ g true) : GuidesG g chTop := by
  intro F y hy
  unfold chTop
  split_ifs with h
  · cases y
    · exact hg
    · exact le_refl _
  · cases y
    · exact le_refl _
    · exact absurd hy h

theorem role_underdetermined_without_divergence :
    ∃ m m' : Mind Bool ℕ, (GuidesG m.will m.ch ∧ OnMenu m.ch) ∧
      (GuidesG m'.will m'.ch ∧ OnMenu m'.ch) ∧ roleFree m = roleFree m' ∧ m.will ≠ m'.will := by
  let g : Bool → ℕ := fun x => if x then 2 else 0
  let h : Bool → ℕ := fun x => if x then 1 else 0
  refine ⟨⟨g, h, chTop⟩, ⟨h, g, chTop⟩, ⟨guides_chTop g (by simp [g]), onMenu_chTop⟩,
    ⟨guides_chTop h (by simp [h]), onMenu_chTop⟩, by simp [roleFree, Set.pair_comm], ?_⟩
  intro e
  have := congrFun e true
  simp [g, h] at this

/-- The information law does not separate will from evaluation: both are invariant (82), so any
two invariant attitudes get the same treatment under every evidence. Immediate. -/
theorem info_law_blind {Ω : Type*} (E A B : Set Ω) :
    (keepUpd E A = A) ∧ (keepUpd E B = B) := ⟨rfl, rfl⟩

end Roles

/-! ## 3. Binary wills inside graded wills -/

section Binary

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

open Classical in
/-- A binary will as a graded will on the two-point scale. -/
noncomputable def boolWill (L : Set X) : X → Bool := fun x => decide (x ∈ L)

theorem true_le_iff (b : Bool) : true ≤ b ↔ b = true := by cases b <;> decide

theorem cut_boolWill (L : Set X) : cut (boolWill L) true = L := by
  ext x; simp [cut, boolWill, true_le_iff]

theorem boolWill_cut (g : X → Bool) : boolWill (cut g true) = g := by
  funext x; cases h : g x <;> simp [boolWill, cut, h]

/-- Binary joint consistency is graded agreement at the top of the two-point scale. -/
theorem jc_iff_agreeDeg_top (P : ι → Set X) :
    JointConsistent P ↔ AgreeDeg true (fun i => boolWill (P i)) := by
  rw [agreeDeg_iff, jc_iff_exists]
  simp [boolWill, true_le_iff]

/-- The bottom degree is idle. Immediate. -/
theorem agreeDeg_bot [Nonempty X] (P : ι → X → Bool) : AgreeDeg false P :=
  (agreeDeg_iff _ _).2 ⟨Classical.arbitrary X, fun _ => Bool.false_le _⟩

/-- Binary agreement needs no common scale: it survives any per-party strictly monotone embedding
of the two-point scale, with the threshold at each party's image of "accept". -/
theorem binary_scale_free (φ : ι → Bool → D') (hφ : ∀ i, StrictMono (φ i)) (P : ι → Set X) :
    JointConsistent P ↔
      ThrAgree (fun i => φ i true) (rescale φ (fun i => boolWill (P i))) := by
  rw [thrAgree_rescale φ hφ, ThrAgree]
  simp only [cut_boolWill]

/-- More generally: full acceptance (the top degree) is preserved by per-party order isomorphisms,
since the top is order-definable. -/
theorem topCut_iso [OrderTop D] [OrderTop D'] (φ : ι → D ≃o D') (P : ι → X → D) (i : ι) :
    cut (rescale (fun i => φ i) P i) ⊤ = cut (P i) ⊤ := by
  rw [← (φ i).map_top]
  exact cut_rescale (φ i) (φ i).strictMono (P i) ⊤

/-- On a finite chain the only order automorphism is the identity: if degrees are named public
levels, per-party re-scaling within the same scale is trivial. -/
theorem finite_chain_auto_trivial {n : ℕ} (φ : Fin n ≃o Fin n) : φ = OrderIso.refl _ :=
  Subsingleton.elim _ _

/-- The graded act law on the two-point scale is the binary act law: whenever the menu meets the
will, the choice lies in the will. -/
theorem guides_boolWill_iff (L : Set X) (ch : Finset X → X) :
    GuidesG (boolWill L) ch ↔ ∀ F : Finset X, ∀ y ∈ F, y ∈ L → ch F ∈ L := by
  unfold GuidesG
  refine forall_congr' fun F => forall_congr' fun y => forall_congr' fun _ => ?_
  by_cases hy : y ∈ L <;> by_cases hc : ch F ∈ L <;> simp [boolWill, hy, hc]

/-- A graded will is a chain of binary wills. -/
theorem cuts_chain (g : X → D) (d e : D) : cut g d ⊆ cut g e ∨ cut g e ⊆ cut g d := by
  rcases le_total d e with h | h
  · exact Or.inr (cut_antitone g h)
  · exact Or.inl (cut_antitone g h)

end Binary


end Agree.Scales
