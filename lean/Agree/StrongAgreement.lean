/-
Stage 104. Three strong agreements, kept apart: (S1) every party exceeds its own reference point,
(S2) the minimum aligned degree exceeds a common threshold, (S3) the aggregate (sum) of aligned
degrees exceeds a threshold. Strict or weak exceeding is an explicit parameter. Relations between
S1–S3, invariance under the re-scaling classes of stage 99, ordinal vs cardinal content, and scale
alignment as data (externally supplied, independently calibrated, or itself agreed).
Integration layer: imports `Agree.Scales` (99), which imports `WillOrders` (95) and
`AgreementLayers` (98).
-/
import Agree.Scales

namespace Agree.StrongAgreement

open Agree Agree.WillOrders Agree.AgreementLayers Agree.Scales

/-! ## 0. Exceeding: the weak or the strict reading, chosen explicitly -/

/-- The reading of "exceeds": `weak` is `≤`, `strict` is `<`. -/
inductive Rd where
  | weak
  | strict
  deriving DecidableEq

section Reading

variable {D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- `r.rel a b`: `b` exceeds `a` in reading `r`. -/
def Rd.rel : Rd → D → D → Prop
  | .weak, a, b => a ≤ b
  | .strict, a, b => a < b

theorem Rd.rel_map (r : Rd) {φ : D → D'} (hφ : StrictMono φ) (a b : D) :
    r.rel (φ a) (φ b) ↔ r.rel a b := by
  cases r
  · exact hφ.le_iff_le
  · exact hφ.lt_iff_lt

theorem Rd.rel_of_le_left (r : Rd) {a a' b : D} (h : a' ≤ a) (hr : r.rel a b) : r.rel a' b := by
  cases r
  · exact le_trans h hr
  · exact lt_of_le_of_lt h hr

theorem Rd.le_of_rel (r : Rd) {a b : D} (hr : r.rel a b) : a ≤ b := by
  cases r
  · exact hr
  · exact hr.le

/-- The two readings differ: a tie exceeds weakly, never strictly. -/
theorem weak_ne_strict (a : D) : Rd.weak.rel a a ∧ ¬ Rd.strict.rel a a :=
  ⟨le_refl a, lt_irrefl a⟩

end Reading

/-! ## 1. (S1) Every party exceeds its own reference point (own scale; no comparison) -/

section S1

variable {ι X D D' : Type*} [LinearOrder D] [LinearOrder D']

/-- (S1), level form: at `x` every party `i` exceeds its own reference level `t i`, on its own scale. -/
def RefStrong (r : Rd) (t : ι → D) (P : ι → X → D) (x : X) : Prop := ∀ i, r.rel (t i) (P i x)

/-- (S1), outcome form: the reference point of party `i` is its own degree at an anchor outcome. -/
def AnchorStrong (r : Rd) (a : ι → X) (P : ι → X → D) (x : X) : Prop :=
  RefStrong r (fun i => P i (a i)) P x

/-- S1 survives per-party strictly monotone re-scaling (PP-SM), each reference level carried along
by its own party's map. [by construction: the reference is transported] -/
theorem refStrong_rescale (r : Rd) (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (t : ι → D)
    (P : ι → X → D) (x : X) :
    RefStrong r (fun i => φ i (t i)) (rescale φ P) x ↔ RefStrong r t P x := by
  unfold RefStrong rescale
  exact forall_congr' fun i => r.rel_map (hφ i) _ _

/-- S1 with outcome anchors survives PP-SM with nothing to transport. -/
theorem anchorStrong_rescale (r : Rd) (φ : ι → D → D') (hφ : ∀ i, StrictMono (φ i)) (a : ι → X)
    (P : ι → X → D) (x : X) : AnchorStrong r a (rescale φ P) x ↔ AnchorStrong r a P x :=
  refStrong_rescale r φ hφ (fun i => P i (a i)) P x

/-- S1 with outcome anchors is ordinal: its verdict is a function of the parties' orderings alone,
in both readings. -/
theorem anchorStrong_ordinal (r : Rd) (a : ι → X) (x : X) :
    ∃ F : (ι → X → X → Prop) → Prop, ∀ P : ι → X → D, AnchorStrong r a P x ↔ F (OrdOf P) := by
  cases r
  · exact ⟨fun O => ∀ i, O i (a i) x, fun P => Iff.rfl⟩
  · refine ⟨fun O => ∀ i, ¬ O i x (a i), fun P => forall_congr' fun i => ?_⟩
    show P i (a i) < P i x ↔ ¬ P i x ≤ P i (a i)
    exact not_le.symm

/-- Weak S1 is carried forward by per-party merely monotone maps (PP-WM). -/
theorem refStrong_weak_monotone (φ : ι → D → D') (hφ : ∀ i, Monotone (φ i)) (t : ι → D)
    (P : ι → X → D) (x : X) (h : RefStrong .weak t P x) :
    RefStrong .weak (fun i => φ i (t i)) (rescale φ P) x :=
  fun i => hφ i (h i)

/-- Strict S1 is not: a constant (monotone, non-injective) map destroys it. -/
theorem refStrong_strict_not_weakMono :
    RefStrong .strict (fun _ : Unit => (0 : ℕ)) (fun _ (_ : Unit) => (1 : ℕ)) () ∧
    Monotone (fun _ : ℕ => (0 : ℕ)) ∧
    ¬ RefStrong .strict (fun _ : Unit => (0 : ℕ))
        (rescale (fun _ _ => (0 : ℕ)) (fun _ (_ : Unit) => (1 : ℕ))) () := by
  refine ⟨fun _ => Nat.zero_lt_one, monotone_const, fun h => ?_⟩
  exact lt_irrefl _ (h ())

/-- Link to 99 (immediate): existential weak S1 at levels is `ThrAgree`. -/
theorem exists_refStrong_weak_iff_thrAgree (t : ι → D) (P : ι → X → D) :
    (∃ x, RefStrong .weak t P x) ↔ ThrAgree t P := by
  rw [ThrAgree, jc_iff_exists]
  rfl

/-- Link to 99 (immediate): existential weak S1 with anchors is `AnchorAgree`. -/
theorem exists_anchorStrong_weak_iff_anchorAgree (a : ι → X) (P : ι → X → D) :
    (∃ x, AnchorStrong .weak a P x) ↔ AnchorAgree a P := by
  rw [AnchorAgree, jc_iff_exists]
  rfl

/-- Link to 99 (immediate): existential strict S1 with one public anchor is `ImproveAgree`. -/
theorem exists_anchorStrong_strict_iff_improve (a₀ : X) (P : ι → X → D) :
    (∃ x, AnchorStrong .strict (fun _ => a₀) P x) ↔ ImproveAgree a₀ P := Iff.rfl

/-- Binary wills: strict S1 above "reject" is membership in every will. -/
theorem refStrong_bool (L : ι → Set X) (x : X) :
    RefStrong .strict (fun _ => false) (fun i => boolWill (L i)) x ↔ ∀ i, x ∈ L i := by
  unfold RefStrong
  refine forall_congr' fun i => ?_
  by_cases hx : x ∈ L i <;> simp [Rd.rel, boolWill, hx]

/-- So on binary wills, existential S1 is joint consistency: "strong" adds nothing to a yes/no will. -/
theorem exists_refStrong_bool_iff_jc (L : ι → Set X) :
    (∃ x, RefStrong .strict (fun _ => false) (fun i => boolWill (L i)) x) ↔ JointConsistent L := by
  rw [jc_iff_exists]
  simp only [refStrong_bool]

end S1

/-! ## 2. (S2) The minimum degree on a common scale exceeds a threshold -/

section S2

variable {ι X D C C' : Type*} [LinearOrder D] [LinearOrder C] [LinearOrder C']
  [Fintype ι] [Nonempty ι]

/-- (S2): the least party degree at `x`, on the common scale `C`, exceeds the threshold `c`. -/
def MinStrong (r : Rd) (c : C) (Q : ι → X → C) (x : X) : Prop :=
  r.rel c (Finset.univ.inf' Finset.univ_nonempty (fun i => Q i x))

theorem minStrong_iff_forall (r : Rd) (c : C) (Q : ι → X → C) (x : X) :
    MinStrong r c Q x ↔ ∀ i, r.rel c (Q i x) := by
  cases r
  · simp [MinStrong, Rd.rel, Finset.le_inf'_iff]
  · simp [MinStrong, Rd.rel, Finset.lt_inf'_iff]

/-- S2 is S1 with every reference point at the common threshold, both on the common scale.
[immediate once the minimum is unfolded] -/
theorem minStrong_iff_refStrong_const (r : Rd) (c : C) (Q : ι → X → C) (x : X) :
    MinStrong r c Q x ↔ RefStrong r (fun _ => c) Q x :=
  minStrong_iff_forall r c Q x

/-- Link to 95 (immediate): existential weak S2 is `AgreeDeg`. -/
theorem exists_minStrong_weak_iff_agreeDeg (c : C) (Q : ι → X → C) :
    (∃ x, MinStrong .weak c Q x) ↔ AgreeDeg c Q := by
  rw [agreeDeg_iff]
  simp only [minStrong_iff_forall]
  rfl

/-- S1 ⇒ S2 through a strictly monotone alignment `A`, when every party's reference maps to at
least the common threshold. -/
theorem minStrong_of_refStrong (r : Rd) (A : ι → D → C) (hA : ∀ i, StrictMono (A i))
    (t : ι → D) (c : C) (hc : ∀ i, c ≤ A i (t i)) (P : ι → X → D) (x : X)
    (h : RefStrong r t P x) : MinStrong r c (rescale A P) x := by
  rw [minStrong_iff_forall]
  intro i
  exact r.rel_of_le_left (hc i) ((r.rel_map (hA i) _ _).2 (h i))

/-- S2 ⇒ S1 through a strictly monotone alignment, when every party's reference maps to at most
the common threshold. -/
theorem refStrong_of_minStrong (r : Rd) (A : ι → D → C) (hA : ∀ i, StrictMono (A i))
    (t : ι → D) (c : C) (hc : ∀ i, A i (t i) ≤ c) (P : ι → X → D) (x : X)
    (h : MinStrong r c (rescale A P) x) : RefStrong r t P x := by
  rw [minStrong_iff_forall] at h
  intro i
  exact (r.rel_map (hA i) _ _).1 (r.rel_of_le_left (hc i) (h i))

/-- S1 ⇔ S2 when the references are calibrated: each maps exactly to the common threshold. -/
theorem minStrong_iff_refStrong_calibrated (r : Rd) (A : ι → D → C) (hA : ∀ i, StrictMono (A i))
    (t : ι → D) (c : C) (hc : ∀ i, A i (t i) = c) (P : ι → X → D) (x : X) :
    MinStrong r c (rescale A P) x ↔ RefStrong r t P x :=
  ⟨refStrong_of_minStrong r A hA t c (fun i => (hc i).le) P x,
    minStrong_of_refStrong r A hA t c (fun i => (hc i).ge) P x⟩

/-- Independently established alignment: if an outcome `a₀` is placed at `c` for every party, S2 at
`c` is anchored S1 at `a₀`, which is ordinal. -/
theorem minStrong_iff_anchorStrong_common_anchor (r : Rd) (A : ι → D → C)
    (hA : ∀ i, StrictMono (A i)) (P : ι → X → D) (a₀ : X) (c : C) (hc : ∀ i, A i (P i a₀) = c)
    (x : X) : MinStrong r c (rescale A P) x ↔ AnchorStrong r (fun _ => a₀) P x :=
  minStrong_iff_refStrong_calibrated r A hA (fun i => P i a₀) c hc P x

/-- S2 survives one strictly monotone map of the common scale (C-SM), threshold carried along.
C-Aff is a special case. -/
theorem minStrong_common_rescale (r : Rd) (ψ : C → C') (hψ : StrictMono ψ) (c : C)
    (Q : ι → X → C) (x : X) :
    MinStrong r (ψ c) (rescale (fun _ => ψ) Q) x ↔ MinStrong r c Q x := by
  simp only [minStrong_iff_forall, rescale]
  exact forall_congr' fun i => r.rel_map hψ _ _

/-- The translation family used below: party `true` shifted by 10. It is in PP-Tr (factor 1). -/
def shift10 : Bool → ℚ → ℚ := fun i v => v + (if i then 10 else 0)

theorem shift10_strictMono (i : Bool) : StrictMono (shift10 i) := by
  intro a b h
  simp only [shift10]
  linarith

/-- S2 is not invariant under per-party translations (PP-Tr, hence not under PP-Aff or PP-SM):
no transported threshold whatever reproduces the verdicts. -/
theorem minStrong_not_perParty_translation :
    ¬ ∃ c' : ℚ, ∀ Q : Bool → Unit → ℚ,
      (MinStrong .strict c' (rescale shift10 Q) () ↔ MinStrong .strict 1 Q ()) := by
  rintro ⟨c', h⟩
  have h1 := (h (fun _ _ => 2)).2 (by
    rw [minStrong_iff_forall]; intro i; show (1 : ℚ) < 2; norm_num)
  rw [minStrong_iff_forall] at h1
  have hc : c' < 2 := by simpa [Rd.rel, rescale, shift10] using h1 false
  have h2 := (h (fun i _ => if i then 0 else 5)).1 (by
    rw [minStrong_iff_forall]
    intro i
    cases i
    · show c' < 5 + 0; linarith
    · show c' < 0 + 10; linarith)
  rw [minStrong_iff_forall] at h2
  have := h2 true
  simp [Rd.rel] at this
  norm_num at this

end S2

/-! ## 3. (S3) The aggregate degree exceeds a threshold (common scale ℚ, with a sum) -/

section S3

variable {ι X : Type*} [Fintype ι]

/-- (S3): the sum of the parties' degrees at `x`, on the common scale ℚ, exceeds `c`. -/
def SumStrong (r : Rd) (c : ℚ) (Q : ι → X → ℚ) (x : X) : Prop := r.rel c (∑ i, Q i x)

/-- S2 at `c` gives S3 at `n · c` (`n` parties), in each reading: "the average exceeds `c`". -/
theorem sumStrong_of_minStrong [Nonempty ι] (r : Rd) (c : ℚ) (Q : ι → X → ℚ) (x : X)
    (h : MinStrong r c Q x) : SumStrong r (Fintype.card ι * c) Q x := by
  rw [minStrong_iff_forall] at h
  have e : (Fintype.card ι : ℚ) * c = ∑ _i : ι, c := by
    simp [Finset.sum_const, nsmul_eq_mul]
  unfold SumStrong
  rw [e]
  cases r
  · exact Finset.sum_le_sum fun i _ => h i
  · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i

/-- S2 ⇒ S3 at the same threshold, provided the threshold is non-negative (needs a fixed zero). -/
theorem sumStrong_of_minStrong_nonneg [Nonempty ι] (r : Rd) (c : ℚ) (hc : 0 ≤ c)
    (Q : ι → X → ℚ) (x : X) (h : MinStrong r c Q x) : SumStrong r c Q x := by
  have hn : (1 : ℚ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact r.rel_of_le_left (le_mul_of_one_le_left hc hn) (sumStrong_of_minStrong r c Q x h)

/-- Without the sign condition S2 does not give S3 at the same threshold, in either reading. -/
theorem minStrong_not_sumStrong_neg :
    MinStrong .strict (-1) (fun (_ : Bool) (_ : Unit) => (-1 / 2 : ℚ)) () ∧
    ¬ SumStrong .strict (-1) (fun (_ : Bool) (_ : Unit) => (-1 / 2 : ℚ)) () ∧
    MinStrong .weak (-1) (fun (_ : Bool) (_ : Unit) => (-1 : ℚ)) () ∧
    ¬ SumStrong .weak (-1) (fun (_ : Bool) (_ : Unit) => (-1 : ℚ)) () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minStrong_iff_forall]; intro i; show (-1 : ℚ) < -1 / 2; norm_num
  · norm_num [SumStrong, Rd.rel]
  · rw [minStrong_iff_forall]; intro i; exact le_refl _
  · norm_num [SumStrong, Rd.rel]

/-- High aggregate does not make every party strong: S3 (even at `n · c`, the average) holds while
S2 at `c` and S1 with every reference at `c` fail, in each reading. -/
theorem sumStrong_not_minStrong (r : Rd) :
    SumStrong r (2 * 1) (fun (i : Bool) (_ : Unit) => if i then (10 : ℚ) else 0) () ∧
    ¬ MinStrong r 1 (fun (i : Bool) (_ : Unit) => if i then (10 : ℚ) else 0) () ∧
    ¬ RefStrong r (fun _ => 1) (fun (i : Bool) (_ : Unit) => if i then (10 : ℚ) else 0) () := by
  have hnot : ¬ r.rel (1 : ℚ) 0 := fun h => by
    have := r.le_of_rel h; norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · unfold SumStrong
    cases r
    · show (2 * 1 : ℚ) ≤ ∑ i : Bool, (if i then (10 : ℚ) else 0); simp; norm_num
    · show (2 * 1 : ℚ) < ∑ i : Bool, (if i then (10 : ℚ) else 0); simp; norm_num
  · rw [minStrong_iff_forall]; exact fun h => hnot (h false)
  · exact fun h => hnot (h false)

/-- S3 survives a common positive factor with per-party shifts (PP-Tr; C-Aff is the case of equal
shifts), the threshold transported to `a c + Σ b`. -/
theorem sumStrong_translation (r : Rd) (a : ℚ) (ha : 0 < a) (b : ι → ℚ) (c : ℚ) (Q : ι → X → ℚ)
    (x : X) :
    SumStrong r (a * c + ∑ i, b i) (rescale (fun i v => a * v + b i) Q) x ↔ SumStrong r c Q x := by
  unfold SumStrong rescale
  have key : ∑ i, (a * Q i x + b i) = a * ∑ i, Q i x + ∑ i, b i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [key]
  have hφ : StrictMono (fun v : ℚ => a * v + ∑ i, b i) := fun u v h => by
    have := mul_lt_mul_of_pos_left h ha
    simp only
    linarith
  exact r.rel_map hφ c (∑ i, Q i x)

/-- Per-party factors used below: party `false` scaled by 3 (in PP-Aff, not PP-Tr). -/
def scale3 : Bool → ℚ → ℚ := fun i v => (if i then 1 else 3) * v

/-- S3 is not invariant under per-party positive scaling (PP-Aff): no transported threshold works. -/
theorem sumStrong_not_perParty_scale :
    (∀ i, StrictMono (scale3 i)) ∧
    ¬ ∃ c' : ℚ, ∀ Q : Bool → Unit → ℚ,
      (SumStrong .strict c' (rescale scale3 Q) () ↔ SumStrong .strict (5 / 2) Q ()) := by
  refine ⟨fun i u v h => by cases i <;> simp [scale3] <;> linarith, ?_⟩
  rintro ⟨c', h⟩
  have h1 := (h (fun i _ => if i then 3 else 0)).2 (by simp [SumStrong, Rd.rel]; norm_num)
  have hc : c' < 3 := by simpa [SumStrong, Rd.rel, rescale, scale3] using h1
  have h2 := (h (fun i _ => if i then 0 else 2)).1 (by
    simp [SumStrong, Rd.rel, rescale, scale3]; linarith)
  simp [SumStrong, Rd.rel] at h2
  norm_num at h2

/-- S3 is not invariant under one common strictly monotone non-affine map (C-SM: cubing). -/
theorem sumStrong_not_common_monotone :
    StrictMono (fun v : ℚ => v ^ 3) ∧
    ¬ ∃ c' : ℚ, ∀ Q : Bool → Unit → ℚ,
      (SumStrong .strict c' (rescale (fun _ v => v ^ 3) Q) () ↔ SumStrong .strict (7 / 2) Q ()) := by
  refine ⟨Odd.strictMono_pow (by decide), ?_⟩
  rintro ⟨c', h⟩
  have h1 := (h (fun _ _ => 2)).2 (by simp [SumStrong, Rd.rel]; norm_num)
  have hc : c' < 16 := by
    simp [SumStrong, Rd.rel, rescale] at h1; norm_num at h1; linarith
  have h2 := (h (fun i _ => if i then 0 else 3)).1 (by
    simp [SumStrong, Rd.rel, rescale]; norm_num; linarith)
  simp [SumStrong, Rd.rel] at h2
  norm_num at h2

end S3

/-! ## 4. Scale alignment as data -/

section Alignment

/-- An alignment: one map per party from its own scale `D` into a common scale `C`. It is data,
not a primitive; strict monotonicity is a hypothesis where used. -/
abbrev Alignment (ι D C : Type*) := ι → D → C

/-- Own-scale profile: party `true` grades (outcome `true`, `false`) as (2, 0), party `false` as
(1, 0). -/
def P0 : Bool → Bool → ℚ := fun i x => if x then (if i then 2 else 1) else 0

/-- Two alignments: the identity, and one lowering party `false` by 1. -/
def Aid : Alignment Bool ℚ ℚ := fun _ v => v
def Ash : Alignment Bool ℚ ℚ := fun i v => if i then v else v - 1

theorem Aid_strictMono (i : Bool) : StrictMono (Aid i) := fun _ _ h => h

theorem Ash_strictMono (i : Bool) : StrictMono (Ash i) := by
  intro u v h; cases i <;> simp [Ash] <;> linarith

theorem Aid_ne_Ash : Aid ≠ Ash := by
  intro e
  have := congrFun (congrFun e false) 0
  simp [Aid, Ash] at this

/-- Same individual orderings, two alignments, different S2 and S3 verdicts (both readings);
S1 with an anchor gives the same verdict under both. -/
theorem alignment_matters :
    OrdOf (rescale Aid P0) = OrdOf (rescale Ash P0) ∧
    AnchorStrong .strict (fun _ => false) (rescale Aid P0) true ∧
    AnchorStrong .strict (fun _ => false) (rescale Ash P0) true ∧
    MinStrong .strict (1 / 2) (rescale Aid P0) true ∧
    ¬ MinStrong .strict (1 / 2) (rescale Ash P0) true ∧
    MinStrong .weak 1 (rescale Aid P0) true ∧ ¬ MinStrong .weak 1 (rescale Ash P0) true ∧
    SumStrong .strict 2 (rescale Aid P0) true ∧ ¬ SumStrong .strict 2 (rescale Ash P0) true ∧
    SumStrong .weak 3 (rescale Aid P0) true ∧ ¬ SumStrong .weak 3 (rescale Ash P0) true := by
  refine ⟨by rw [ordOf_rescale _ Aid_strictMono, ordOf_rescale _ Ash_strictMono], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [Rd.rel, rescale, Aid, P0]
  · intro i; cases i <;> simp [Rd.rel, rescale, Ash, P0]
  · rw [minStrong_iff_forall]; intro i; cases i <;> simp [Rd.rel, rescale, Aid, P0] <;> norm_num
  · rw [minStrong_iff_forall]; intro h; have := h false; simp [Rd.rel, rescale, Ash, P0] at this; norm_num at this
  · rw [minStrong_iff_forall]; intro i; cases i <;> simp [Rd.rel, rescale, Aid, P0]
  · rw [minStrong_iff_forall]; intro h; have := h false; simp [Rd.rel, rescale, Ash, P0] at this; norm_num at this
  · norm_num [SumStrong, Rd.rel, rescale, Aid, P0]
  · norm_num [SumStrong, Rd.rel, rescale, Ash, P0]
  · norm_num [SumStrong, Rd.rel, rescale, Aid, P0]
  · norm_num [SumStrong, Rd.rel, rescale, Ash, P0]

/-- Hence S2 is not a function of the parties' orderings (Padoa). -/
theorem minStrong_not_ordinal :
    ¬ ∃ F : (Bool → Bool → Bool → Prop) → Prop, ∀ Q : Bool → Bool → ℚ,
      (MinStrong .strict (1 / 2) Q true ↔ F (OrdOf Q)) := by
  rintro ⟨F, hF⟩
  obtain ⟨hord, -, -, h1, h2, -⟩ := alignment_matters
  exact h2 ((hF _).2 (hord ▸ (hF _).1 h1))

/-- Nor is S3. -/
theorem sumStrong_not_ordinal :
    ¬ ∃ F : (Bool → Bool → Bool → Prop) → Prop, ∀ Q : Bool → Bool → ℚ,
      (SumStrong .strict 2 Q true ↔ F (OrdOf Q)) := by
  rintro ⟨F, hF⟩
  obtain ⟨hord, -, -, -, -, -, -, h1, h2, -⟩ := alignment_matters
  exact h2 ((hF _).2 (hord ▸ (hF _).1 h1))

/-- S1 with anchors never depends on the alignment (strictly monotone alignments). -/
theorem anchorStrong_alignment_free {ι X D C : Type*} [LinearOrder D] [LinearOrder C] (r : Rd)
    (A : Alignment ι D C) (hA : ∀ i, StrictMono (A i)) (a : ι → X) (P : ι → X → D) (x : X) :
    AnchorStrong r a (rescale A P) x ↔ AnchorStrong r a P x :=
  anchorStrong_rescale r A hA a P x

variable {ι X D C : Type*} [LinearOrder D] [LinearOrder C] [Fintype ι] [Nonempty ι]

/-- Alignment itself agreed: some alignment acceptable to every party (a will over the outcome
space of alignments) under which S2 holds. -/
def AgreedMin (W : ι → Set (Alignment ι D C)) (r : Rd) (c : C) (P : ι → X → D) (x : X) : Prop :=
  ∃ A, (∀ i, A ∈ W i) ∧ MinStrong r c (rescale A P) x

/-- Robust version: S2 under every jointly acceptable alignment. -/
def RobustMin (W : ι → Set (Alignment ι D C)) (r : Rd) (c : C) (P : ι → X → D) (x : X) : Prop :=
  ∀ A, (∀ i, A ∈ W i) → MinStrong r c (rescale A P) x

omit [LinearOrder D] in
/-- Agreed-alignment S2 is joint consistency of wills on the outcome space of alignments, each
restricted to the alignments that give the verdict. [immediate] -/
theorem agreedMin_iff_jc (W : ι → Set (Alignment ι D C)) (r : Rd) (c : C) (P : ι → X → D)
    (x : X) :
    AgreedMin W r c P x ↔ JointConsistent (fun i => W i ∩ {A | MinStrong r c (rescale A P) x}) := by
  rw [jc_iff_exists]
  refine exists_congr fun A => ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2⟩, fun h => ⟨fun i => (h i).1, ?_⟩⟩
  exact (h (Classical.arbitrary ι)).2

omit [LinearOrder D] in
/-- In the agreed mode, agreement on the alignment is required. -/
theorem jc_of_agreedMin (W : ι → Set (Alignment ι D C)) (r : Rd) (c : C) (P : ι → X → D) (x : X)
    (h : AgreedMin W r c P x) : JointConsistent W := by
  obtain ⟨A, hA, -⟩ := h
  exact (jc_iff_exists W).2 ⟨A, hA⟩

omit [LinearOrder D] [LinearOrder C] [Fintype ι] [Nonempty ι] in
/-- The agreement on alignments is binary joint consistency, which needs no alignment of its own
(99's `binary_scale_free` on the space of alignments). [immediate instance] -/
theorem alignment_agreement_scale_free {D' : Type*} [LinearOrder D'] (W : ι → Set (Alignment ι D C))
    (φ : ι → Bool → D') (hφ : ∀ i, StrictMono (φ i)) :
    JointConsistent W ↔ ThrAgree (fun i => φ i true) (rescale φ (fun i => boolWill (W i))) :=
  binary_scale_free φ hφ W

/-- External supply needs no agreement on the alignment: wills over alignments that are not
jointly consistent, an externally supplied alignment under which S2 holds, and the agreed mode
failing. -/
theorem external_without_agreement :
    ¬ JointConsistent (fun i : Bool => if i then ({Aid} : Set (Alignment Bool ℚ ℚ)) else {Ash}) ∧
    ¬ AgreedMin (fun i : Bool => if i then ({Aid} : Set (Alignment Bool ℚ ℚ)) else {Ash})
        .strict (1 / 2) P0 true ∧
    MinStrong .strict (1 / 2) (rescale Aid P0) true := by
  have hnjc : ¬ JointConsistent
      (fun i : Bool => if i then ({Aid} : Set (Alignment Bool ℚ ℚ)) else {Ash}) := by
    rw [jc_iff_exists]
    rintro ⟨A, hA⟩
    have h1 : A = Aid := by simpa using hA true
    have h2 : A = Ash := by simpa using hA false
    exact Aid_ne_Ash (h1.symm.trans h2)
  exact ⟨hnjc, fun h => hnjc (jc_of_agreedMin _ _ _ _ _ h), alignment_matters.2.2.2.1⟩

/-- Agreeing on a set of alignments may leave the verdict open: agreed (existential) S2 holds,
robust S2 fails. -/
theorem agreed_not_robust :
    JointConsistent (fun _ : Bool => ({Aid, Ash} : Set (Alignment Bool ℚ ℚ))) ∧
    AgreedMin (fun _ : Bool => ({Aid, Ash} : Set (Alignment Bool ℚ ℚ))) .strict (1 / 2) P0 true ∧
    ¬ RobustMin (fun _ : Bool => ({Aid, Ash} : Set (Alignment Bool ℚ ℚ))) .strict (1 / 2) P0 true := by
  obtain ⟨-, -, -, h1, h2, -⟩ := alignment_matters
  refine ⟨(jc_iff_exists _).2 ⟨Aid, fun _ => by simp⟩, ⟨Aid, fun _ => by simp, h1⟩, ?_⟩
  intro h
  exact h2 (h Ash fun _ => by simp)

end Alignment

end Agree.StrongAgreement
