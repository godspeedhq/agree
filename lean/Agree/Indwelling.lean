/-
Stage 73 (59.OPEN1, OPEN2, OPEN4, OPEN5). Indwelling, love as regard for a will, grounds, learning a
disposition.
-/
import Agree.Kernel
import Agree.Primitives
import Mathlib.Tactic

namespace Agree.Indwelling

open Agree

/-! ## 1. Indwelling (59.OPEN2) -/

/-- Mutual containment in a respect: each feature's kernel is contained in the other's
(each refines the other). For information partitions this is mutual informational containment;
for responses it is `CoDetermined` for two parties. -/
def MutualIn {Ω S T : Type*} (s : Ω → S) (t : Ω → T) : Prop := KerLe s t ∧ KerLe t s

theorem mutualIn_iff_same_partition {Ω S T : Type*} (s : Ω → S) (t : Ω → T) :
    MutualIn s t ↔ ∀ a b, (s a = s b ↔ t a = t b) := by
  constructor
  · rintro ⟨h1, h2⟩ a b; exact ⟨h1 a b, h2 a b⟩
  · intro h; exact ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩

theorem mutualIn_refl {Ω S : Type*} (s : Ω → S) : MutualIn s s :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem mutualIn_symm {Ω S T : Type*} {s : Ω → S} {t : Ω → T} (h : MutualIn s t) :
    MutualIn t s := ⟨h.2, h.1⟩

theorem mutualIn_trans {Ω S T U : Type*} {s : Ω → S} {t : Ω → T} {r : Ω → U}
    (h1 : MutualIn s t) (h2 : MutualIn t r) : MutualIn s r :=
  ⟨fun a b h => h2.1 a b (h1.1 a b h), fun a b h => h1.2 a b (h2.2 a b h)⟩

/-- Antisymmetry trap: if "x in y" is read as `f x ≤ f y` in a partial order (inclusion of
wills, refinement of partitions taken up to kernel, ...), mutual "in" forces equality in that
respect; and if the respect is all of the party (`f` injective), the parties are identical. -/
theorem in_antisymm_collapse {P F : Type*} [PartialOrder F] (f : P → F) {a b : P}
    (hab : f a ≤ f b) (hba : f b ≤ f a) : f a = f b := le_antisymm hab hba

theorem in_collapse_injective {P F : Type*} [PartialOrder F] (f : P → F)
    (hf : Function.Injective f) {a b : P} (hab : f a ≤ f b) (hba : f b ≤ f a) : a = b :=
  hf (le_antisymm hab hba)

/-- Mutual will-containment is one will (12). -/
theorem will_containment_collapse {X : Type*} {W₁ W₂ : Set X} (h₁ : W₁ ⊆ W₂) (h₂ : W₂ ⊆ W₁) :
    W₁ = W₂ := Set.Subset.antisymm h₁ h₂

/-- Mutual informational containment without equal values: two parties see "the same
distinctions" under different labels (01.THM6), and the parties differ in will. -/
theorem mutual_info_distinct_parties :
    let π₁ : Bool → Bool := id
    let π₂ : Bool → Bool := not
    let W₁ : Set Bool := {true}
    let W₂ : Set Bool := {false}
    MutualIn π₁ π₂ ∧ (∀ ω, π₁ ω ≠ π₂ ω) ∧ W₁ ≠ W₂ := by
  intro π₁ π₂ W₁ W₂
  refine ⟨⟨fun a b h => ?_, fun a b h => ?_⟩, fun ω => ?_, ?_⟩
  · simp only [π₁, π₂, id] at h ⊢; rw [h]
  · simp only [π₁, π₂, id] at h ⊢; simpa using h
  · cases ω <;> simp [π₁, π₂]
  · intro h
    have := Set.ext_iff.mp h true
    simp [W₁, W₂] at this

/-- Mutual will-determination (over a space `M` of profiles) can be opposition: each will
recovers the other, and they are disjoint at every profile. -/
theorem codetermined_wills_opposed :
    let w₁ : Bool → Set Bool := fun m => {m}
    let w₂ : Bool → Set Bool := fun m => {!m}
    MutualIn w₁ w₂ ∧ ∀ m, w₁ m ∩ w₂ m = ∅ := by
  intro w₁ w₂
  refine ⟨⟨fun a b h => ?_, fun a b h => ?_⟩, fun m => ?_⟩
  · have := Set.ext_iff.mp h a; simp [w₁] at this; simp [w₂, this]
  · have := Set.ext_iff.mp h (!a); simp [w₂] at this; simp [w₁, this]
  · ext x; cases m <;> cases x <;> simp [w₁, w₂]

/-- Mutual will-determination with compatibility at every profile, without one will: each will
recovers the other, they always overlap, and they are never equal. -/
theorem codetermined_wills_compatible :
    let w₁ : Bool → Set (Bool × Bool) := fun m => {x | x.1 = m}
    let w₂ : Bool → Set (Bool × Bool) := fun m => {x | x.2 = m}
    MutualIn w₁ w₂ ∧ (∀ m, (m, m) ∈ w₁ m ∩ w₂ m) ∧ ∀ m, w₁ m ≠ w₂ m := by
  intro w₁ w₂
  refine ⟨⟨fun a b h => ?_, fun a b h => ?_⟩, fun m => by simp [w₁, w₂], fun m h => ?_⟩
  · have := Set.ext_iff.mp h (a, a); simp [w₁] at this; rw [this]
  · have := Set.ext_iff.mp h (a, a); simp [w₂] at this; rw [this]
  · have := Set.ext_iff.mp h (m, !m); simp [w₁, w₂] at this

/-- Weak discernibility (10.THM6-7): `R a b` but not `R a a`. -/
def WeaklyDiscerns {P : Type*} (R : P → P → Prop) (a b : P) : Prop := R a b ∧ ¬ R a a

/-- A reflexive relation never weakly discerns. So a reflexive "in" cannot itself ground the
distinctness of the two; that must come from elsewhere. -/
theorem reflexive_never_discerns {P : Type*} (R : P → P → Prop) (hR : ∀ x, R x x) (a b : P) :
    ¬ WeaklyDiscerns R a b := fun h => h.2 (hR a)

/-- A model with provenance where each entity has its own channel (69.DEF2, generalised). -/
structure ProvN (Ω E R : Type*) where
  act : E → Ω → R
  src : E → E

def ProvN.info {Ω E R : Type*} (m : ProvN Ω E R) (e : E) : Ω → R := m.act (m.src e)

/-- "a knows through b": b's act is a's channel. -/
def Through {Ω E R : Type*} (m : ProvN Ω E R) (a b : E) : Prop := m.src a = b

/-- Mutual provenance between twins: equal information (so mutual informational containment),
each knows through the other, and provenance weakly discerns them. -/
theorem mutual_provenance_twins {Ω E R : Type*} (m : ProvN Ω E R) {a b : E} (hab : a ≠ b)
    (hsa : m.src a = b) (hsb : m.src b = a) (htw : m.act a = m.act b) :
    m.info a = m.info b ∧ MutualIn (m.info a) (m.info b) ∧ Through m a b ∧ Through m b a ∧
      WeaklyDiscerns (Through m) a b ∧ WeaklyDiscerns (Through m) b a := by
  have hi : m.info a = m.info b := by simp [ProvN.info, hsa, hsb, htw]
  refine ⟨hi, by rw [hi]; exact mutualIn_refl _, hsa, hsb, ⟨hsa, fun h => ?_⟩, ⟨hsb, fun h => ?_⟩⟩
  · exact hab (h.symm.trans hsa)
  · exact hab ((h.symm.trans hsb).symm)

/-- Non-vacuous witness, and the swap of the two is an automorphism of the whole model (so they
are weakly but not absolutely discernible). -/
theorem twin_witness :
    let m : ProvN Bool Bool Bool := ⟨fun _ ω => ω, not⟩
    (m.info false = m.info true ∧ WeaklyDiscerns (Through m) false true ∧
      WeaklyDiscerns (Through m) true false) ∧
    ∀ x, m.src (!x) = !(m.src x) ∧ m.act (!x) = m.act x := by
  intro m
  refine ⟨?_, fun x => ⟨rfl, rfl⟩⟩
  obtain ⟨h1, -, -, -, h5, h6⟩ :=
    mutual_provenance_twins m (a := false) (b := true) (by decide) rfl rfl rfl
  exact ⟨h1, h5, h6⟩

/-! ## 2. Love as regard for the other's will (59.OPEN1) -/

/-- j values i's will: every outcome i accepts is valued strictly above every outcome i refuses. -/
def ValuesWill (W : Bool → Bool) (v : Bool → ℕ) : Prop :=
  ∀ x y, W x = true → W y = false → v y < v x

/-- Padoa, level 1: same act (j gives; outcome `true`, which i wills), both acts optimal for
the agent's own evaluation, one evaluation values i's will and the other does not. -/
theorem love_not_from_acts :
    let W : Bool → Bool := id
    let act₁ := true
    let act₂ := true
    let v₁ : Bool → ℕ := fun x => if x then 1 else 0
    let v₂ : Bool → ℕ := fun _ => 0
    act₁ = act₂ ∧ (∀ y, v₁ y ≤ v₁ act₁) ∧ (∀ y, v₂ y ≤ v₂ act₂) ∧
      ValuesWill W v₁ ∧ ¬ ValuesWill W v₂ := by
  intro W act₁ act₂ v₁ v₂
  refine ⟨rfl, fun y => by cases y <;> simp [v₁, act₁], fun y => le_rfl, ?_, ?_⟩
  · intro x y hx hy; simp [W] at hx hy; subst hx; subst hy; simp [v₁]
  · intro h; exact absurd (h true false rfl rfl) (by simp [v₂])

/-- Regard *de dicto*: an evaluation-rule that values whatever i wills. -/
def Tracks (E : (Bool → Bool) → (Bool → ℕ)) : Prop := ∀ W, ValuesWill W (E W)

def track (W : Bool → Bool) : Bool → ℕ := fun x => if W x then 1 else 0

theorem track_tracks : Tracks track := by
  intro W x y hx hy; simp [track, hx, hy]

/-- Padoa, level 2: same actual will, same actual evaluation (hence same acts); one rule
tracks i's will, the other is the actual evaluation held fixed. -/
theorem regard_not_from_actual :
    let E₁ := track
    let E₂ : (Bool → Bool) → (Bool → ℕ) := fun _ => track id
    E₁ id = E₂ id ∧ Tracks E₁ ∧ ¬ Tracks E₂ := by
  intro E₁ E₂
  refine ⟨rfl, track_tracks, fun h => ?_⟩
  have := h not false true rfl rfl
  simp [E₂, track] at this

def thresh (v : Bool → ℕ) : Bool → Bool := fun x => decide (1 ≤ v x)

/-- Mutual regard alone leaves content open (06.THM7(c) again): if each will is the threshold of
an evaluation that tracks the other's will, every common will is a consistent solution. -/
theorem mutual_regard_any_content (W : Bool → Bool) :
    thresh (track W) = W := by
  funext x; cases h : W x <;> simp [thresh, track, h]

/-! ## 3. Grounds (59.OPEN4) -/

/-- Live dependence of an evaluation on an act, across histories. -/
def Live {Ω A V : Type*} (act : Ω → A) (u : Ω → V) : Prop :=
  KerLe act u ∧ ∃ ω ω', u ω ≠ u ω'

/-- If the act is the same in every history, "u depends on the act" says only that u is
constant: there is no live ground. -/
theorem dependence_needs_contingent_act {Ω A V : Type*} (act : Ω → A) (u : Ω → V)
    (hc : ∀ ω ω', act ω = act ω') : KerLe act u ↔ ∀ ω ω', u ω = u ω' :=
  ⟨fun h ω ω' => h ω ω' (hc ω ω'), fun h a b _ => h a b⟩

theorem no_live_ground_if_act_necessary {Ω A V : Type*} (act : Ω → A) (u : Ω → V)
    (hc : ∀ ω ω', act ω = act ω') : ¬ Live act u := by
  rintro ⟨h, ω, ω', hne⟩
  exact hne ((dependence_needs_contingent_act act u hc).1 h ω ω')

/-- Not observable on the actual history: two models agree on the actual act and the actual
evaluation; in one the evaluation depends live on the act, in the other it is constant. -/
theorem ground_not_observable :
    let act₁ : Bool → Bool := id
    let u₁ : Bool → Bool := id
    let act₂ : Bool → Bool := id
    let u₂ : Bool → Bool := fun _ => true
    act₁ true = act₂ true ∧ u₁ true = u₂ true ∧ Live act₁ u₁ ∧ ∀ ω ω', u₂ ω = u₂ ω' := by
  intro act₁ u₁ act₂ u₂
  exact ⟨rfl, rfl, ⟨fun a b h => h, true, false, by decide⟩, fun _ _ => rfl⟩

/-- A ground as a rule on act types (G : Act → Eval) is not definable from the histories when
the act is necessary: two rules agree on the only act ever done. -/
theorem rule_not_from_histories :
    ¬ ∃ F : (Unit → Bool) → (Bool → Bool),
      ∀ G : Bool → Bool, G = F (G ∘ fun (_ : Unit) => true) := by
  apply not_definable_of_pair (fun G : Bool → Bool => G ∘ fun (_ : Unit) => true) id
    (id : Bool → Bool) (fun _ => true) rfl
  intro h; have := congrFun h false; simp at this

/-! ## 4. Learning a disposition (59.OPEN5) -/

/-- If dispositions are computed by a fixed rule from attitudes, a change of disposition needs a
change of attitude. -/
theorem fixed_rule_needs_attitude_change {A D : Type*} (rule : A → D) {a₀ a₁ : A}
    (h : rule a₀ ≠ rule a₁) : a₀ ≠ a₁ := fun he => h (he ▸ rfl)

/-- A party at a time: information, will, evaluation, disposition (situation → act). -/
structure Stage where
  info : Bool → Bool
  will : Set Bool
  eval : Bool → ℕ
  disp : Bool → Bool

/-- Padoa (by construction): attitudes the same, dispositions differ. -/
theorem disposition_not_from_attitudes :
    ¬ ∃ F : (Bool → Bool) × Set Bool × (Bool → ℕ) → (Bool → Bool),
      ∀ s : Stage, s.disp = F (s.info, s.will, s.eval) := by
  apply not_definable_of_pair (fun s : Stage => (s.info, s.will, s.eval)) Stage.disp
    ⟨id, {true}, fun _ => 0, not⟩ ⟨id, {true}, fun _ => 0, fun _ => true⟩ rfl
  intro h; have := congrFun h true; simp at this

/-- Learning vs exercising, not separable by behaviour. Situation `true` = costly; act `true` =
obey. Time 0 meets only the easy situation, time 1 the costly one. In model 1 the disposition
changes (disobeys in costly situations at 0, obeys at 1); in model 2 it is constant obedience,
first exercised at 1. The observed acts coincide. -/
theorem learning_vs_exercise :
    let d₀₁ : Bool → Bool := not
    let d₁₁ : Bool → Bool := fun _ => true
    let d₀₂ : Bool → Bool := fun _ => true
    let d₁₂ : Bool → Bool := fun _ => true
    (d₀₁ false, d₁₁ true) = (d₀₂ false, d₁₂ true) ∧ d₀₁ ≠ d₁₁ ∧ d₀₂ = d₁₂ := by
  intro d₀₁ d₁₁ d₀₂ d₁₂
  refine ⟨rfl, fun h => ?_, rfl⟩
  have := congrFun h true; simp [d₀₁, d₁₁] at this

/-- Experience-driven update (non-vacuous): the disposition at time 1 depends on the experience
at time 0, and differs from the old one exactly when the costly situation was suffered. -/
theorem experience_driven :
    let d₀ : Bool → Bool := not
    let U : Bool → (Bool → Bool) := fun e => if e then (fun _ => true) else d₀
    U true ≠ d₀ ∧ U false = d₀ := by
  intro d₀ U
  refine ⟨fun h => ?_, rfl⟩
  have := congrFun h true; simp [U, d₀] at this

end Agree.Indwelling
