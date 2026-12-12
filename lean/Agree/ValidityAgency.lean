/-
Stage 109. Validity conditions from agency: capacity and freedom from coercion read on B's choice
partitions (14's `Moment.Guarantees`), against 106's `Ability` and `CoGround`.

Integration layer. Three parts:
  1. capacity as ability is B's guarantee by a real cell of the promiser's choice partition, read
     through a content link `out : H → X` (each history's outcome). `canSee_abilityOf` builds
     106's `Ability` from any choice structure with the same verdicts; `ability_representable_iff`
     represents an `Ability` as a one-agent choice structure exactly when every available option
     has some result (an option with no result sees to everything, even the empty content, which
     no real cell can guarantee);
  2. coercion read on B: refusing is acceptable given another agent's cell when every history with
     the promiser refusing and the other in that cell has an outcome the promiser finds acceptable
     (`ok`, read from the will W). With a designated baseline cell of the other agent, 106's three
     coercion data are computed (`coerced_toCoGround`), attribution is redundant
     (`coercedB_iff`), and coercion implies the other agent is a difference-maker for the
     acceptability of refusing (`coercedB_dm`);
  3. the baseline is not fixed by B and W: one moment, one outcome map, one acceptability set and
     one actual history give coercion under one baseline and not under another (`baseline_free`);
     the existential baseline ("had the other chosen anything else") over-generates.

Labels: the docstring labels VA.* below are internal to this file. The log's labels are 109.THM1–3
and 109.CEX1 (notes/109; cross-reference by theorem name in notes/110). [110] Capacity as ability
and coercion are expressible in B only given an outcome map (and, for coercion, an acceptable set,
a refusal cell and a baseline), none of which is in the core: an extension, with results derived
over it.
-/
import Mathlib
import Agree.Tree
import Agree.ValidityConditions

namespace Agree.ValidityAgency

open Set Classical Agree.Moment Agree.AttitudeBond Agree.ValidityConditions

variable {H N X : Type*} {C : N → Type*}

/-! ## 1. Capacity as ability, from B -/

/-- Ability read on B. The content link `out : H → X` gives each history's outcome. Agent `i` is
able to see to `φ` when some real cell of its choice partition (a cell some history falls in)
guarantees (14.THM5's `Guarantees`) that the outcome lies in `φ`. The same shape as
`Consolidate.CanEnsure`. -/
def AbleB (ch : ∀ i, H → C i) (i : N) (out : H → X) (φ : Set X) : Prop :=
  ∃ h₀, Guarantees ch i (ch i h₀) (fun h => out h ∈ φ)

/-- 106's `Ability` induced by a choice structure: the options are the real cells of `i`, and a
cell's results are the outcomes of the histories in it. -/
def abilityOf (ch : ∀ i, H → C i) (i : N) (out : H → X) : Ability (C i) X :=
  ⟨range (ch i), fun K => out '' {h | ch i h = K}⟩

/-- VA.THM1a [general; immediate]. The induced `Ability` sees to exactly what B's agent can
ensure. -/
theorem canSee_abilityOf (ch : ∀ i, H → C i) (i : N) (out : H → X) (φ : Set X) :
    CanSee (abilityOf ch i out) φ ↔ AbleB ch i out φ := by
  constructor
  · rintro ⟨K, ⟨h₀, rfl⟩, hK⟩
    exact ⟨h₀, fun h hh => hK ⟨h, hh, rfl⟩⟩
  · rintro ⟨h₀, hg⟩
    refine ⟨ch i h₀, ⟨h₀, rfl⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact hg h hh

/-- Every option of an induced `Ability` has some result. -/
theorem abilityOf_nonempty (ch : ∀ i, H → C i) (i : N) (out : H → X) :
    ∀ K ∈ (abilityOf ch i out).opts, ((abilityOf ch i out).res K).Nonempty := by
  rintro _ ⟨h, rfl⟩
  exact ⟨out h, h, rfl, rfl⟩

/-- VA.THM1b [general; immediate]. No real cell guarantees the empty content. -/
theorem not_ableB_empty (ch : ∀ i, H → C i) (i : N) (out : H → X) : ¬ AbleB ch i out ∅ :=
  fun ⟨h₀, hg⟩ => hg h₀ rfl

/-- An option with no result sees to every content, the empty one included. -/
theorem canSee_of_empty_option {A : Type*} (ab : Ability A X) {a : A} (ha : a ∈ ab.opts)
    (he : ab.res a = ∅) (φ : Set X) : CanSee ab φ :=
  ⟨a, ha, by rw [he]; exact empty_subset φ⟩

section Represent

universe u v

variable {A : Type u} {Y : Type v}

/-- Histories for an `Ability`: an available option with one of its results. -/
def HistOf (ab : Ability A Y) : Type (max u v) := {p : A × Y // p.1 ∈ ab.opts ∧ p.2 ∈ ab.res p.1}

/-- One agent, whose cell is the option taken. -/
def chOf (ab : Ability A Y) : Unit → HistOf ab → A := fun _ h => h.1.1

/-- The outcome of a history. -/
def outOf (ab : Ability A Y) : HistOf ab → Y := fun h => h.1.2

/-- VA.THM1c [general; small]. An `Ability` whose available options each have a result is a
one-agent choice structure with the same verdicts. -/
theorem canSee_iff_ableB (ab : Ability A Y) (hne : ∀ a ∈ ab.opts, (ab.res a).Nonempty)
    (φ : Set Y) : CanSee ab φ ↔ AbleB (C := fun _ => A) (chOf ab) () (outOf ab) φ := by
  constructor
  · rintro ⟨a, ha, hsub⟩
    obtain ⟨y, hy⟩ := hne a ha
    refine ⟨⟨(a, y), ha, hy⟩, fun h hh => hsub ?_⟩
    have := h.2.2
    simp only [chOf] at hh
    rw [hh] at this
    exact this
  · rintro ⟨h₀, hg⟩
    refine ⟨h₀.1.1, h₀.2.1, fun y hy => hg ⟨(h₀.1.1, y), h₀.2.1, hy⟩ rfl⟩

/-- VA.THM1d (exact range of the bridge) [general]. An `Ability` is represented by a one-agent
choice structure (same verdict for every content) iff every available option has a result. The
failing case is an option with no result: it sees to the empty content, which no real cell can
guarantee (`not_ableB_empty`, for any number of agents). -/
theorem ability_representable_iff (ab : Ability A Y) :
    (∃ (H' : Type (max u v)) (ch : Unit → H' → A) (out : H' → Y),
        ∀ φ, CanSee ab φ ↔ AbleB (C := fun _ => A) ch () out φ) ↔
      ∀ a ∈ ab.opts, (ab.res a).Nonempty := by
  constructor
  · rintro ⟨H', ch, out, hrep⟩ a ha
    by_contra hne
    exact not_ableB_empty (C := fun _ => A) ch () out
      ((hrep ∅).1 (canSee_of_empty_option ab ha (not_nonempty_iff_eq_empty.1 hne) ∅))
  · intro hne
    exact ⟨HistOf ab, chOf ab, outOf ab, canSee_iff_ableB ab hne⟩

end Represent

/-- VA.THM1e [general; by construction of the capacity field]. With capacity read as B's ability,
the bond in 106's one-act model follows B's guarantee exactly. -/
theorem bound_iff_ableB (m : Mode) (ch : ∀ i, H → C i) (i : N) (out : H → Bool) :
    Bound m NP (wV (vAb (abilityOf ch i out)) true) false true phi 1 ↔ AbleB ch i out phi := by
  rw [cap_ability_bound, canSee_abilityOf]

/-- VA.THM1f (inherited from 14.THM5) [general]. Under independence of agents, a promiser lacks
capacity (read as ability) for any content another agent can prevent. -/
theorem unable_of_preventable [Nonempty H] (ch : ∀ i, H → C i) (hIA : IA ch) {i j : N}
    (hij : i ≠ j) (out : H → X) {φ : Set X} (Kj : C j) (hj : ∀ h, ch j h = Kj → out h ∉ φ) :
    ¬ AbleB ch i out φ :=
  fun ⟨h₀, hg⟩ => no_guarantee_against ch hIA hij Kj hj (ch i h₀) hg

/-! ## 2. Coercion, from B and the will -/

/-- Refusing is acceptable given `j`'s cell `Kj`: some history has the promiser `p` refusing
(cell `Kr`) with `j` in `Kj`, and every such history has an outcome in `ok`. The set `ok` is the
promiser's acceptable outcomes, read from the will W (for instance the first-order will
`w.L p t` of 101's `World`). -/
def RefuseOk (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p) (j : N)
    (Kj : C j) : Prop :=
  (∃ h, ch p h = Kr ∧ ch j h = Kj) ∧ ∀ h, ch p h = Kr → ch j h = Kj → out h ∈ ok

/-- Coercion read on B and W, with a designated baseline cell `Kb` of the other agent `j`: on
the actual history `h₁`, `j` chose other than the baseline; refusing would have been acceptable
had `j` chosen the baseline, and is not acceptable given `j`'s actual cell. -/
def CoercedB (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p) (j : N)
    (Kb : C j) (h₁ : H) : Prop :=
  ch j h₁ ≠ Kb ∧ RefuseOk ch out ok p Kr j Kb ∧ ¬ RefuseOk ch out ok p Kr j (ch j h₁)

/-- 106's `CoGround` computed from B, W and the baseline. The freedom field is carried, unread. -/
noncomputable def toCoGround (M : Freedoms.OneStep) (ch : ∀ i, H → C i) (out : H → X)
    (ok : Set X) (p : N) (Kr : C p) (j : N) (Kb : C j) (h₁ : H) : CoGround :=
  ⟨M, decide (RefuseOk ch out ok p Kr j Kb), decide (RefuseOk ch out ok p Kr j (ch j h₁)),
    decide (ch j h₁ ≠ Kb)⟩

/-- VA.THM2a [general; immediate]. 106's `Coerced` on the computed ground is `CoercedB`. -/
theorem coerced_toCoGround (M : Freedoms.OneStep) (ch : ∀ i, H → C i) (out : H → X)
    (ok : Set X) (p : N) (Kr : C p) (j : N) (Kb : C j) (h₁ : H) :
    Coerced (toCoGround M ch out ok p Kr j Kb h₁) ↔ CoercedB ch out ok p Kr j Kb h₁ := by
  simp only [Coerced, toCoGround, CoercedB, decide_eq_true_eq, decide_eq_false_iff_not]

/-- VA.THM2b (attribution is redundant on B) [general; immediate]. Once the baseline is one of
`j`'s cells, "refusing acceptable at the baseline, not as things are" already forces `j`'s actual
cell to differ from the baseline: 106's `byOther` is implied. -/
theorem coercedB_iff (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p) (j : N)
    (Kb : C j) (h₁ : H) :
    CoercedB ch out ok p Kr j Kb h₁ ↔
      RefuseOk ch out ok p Kr j Kb ∧ ¬ RefuseOk ch out ok p Kr j (ch j h₁) := by
  constructor
  · exact fun h => h.2
  · rintro ⟨h0, h1⟩
    refine ⟨fun he => h1 (he ▸ h0), h0, h1⟩

/-- VA.THM2c (coercion is difference-making by another) [general; immediate]. If `p` is coerced,
`j`'s choice of cell makes a difference to whether refusing is acceptable. So where no choice of
`j` makes such a difference (a flood, the needy borrower's need), no baseline yields coercion. -/
theorem coercedB_dm (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p) (j : N)
    (Kb : C j) (h₁ : H) (h : CoercedB ch out ok p Kr j Kb h₁) :
    ∃ K K', RefuseOk ch out ok p Kr j K ∧ ¬ RefuseOk ch out ok p Kr j K' :=
  ⟨Kb, ch j h₁, h.2⟩

theorem not_coercedB_of_no_dm (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p)
    (j : N) (hnd : ∀ K K', RefuseOk ch out ok p Kr j K → RefuseOk ch out ok p Kr j K') (Kb : C j)
    (h₁ : H) : ¬ CoercedB ch out ok p Kr j Kb h₁ :=
  fun h => h.2.2 (hnd _ _ h.2.1)

/-- Coercion with the existential baseline: refusing would have been acceptable had `j` chosen
some cell, and is not acceptable as things are. Read from B and W alone. -/
def CoercedE (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p) (j : N)
    (h₁ : H) : Prop :=
  (∃ K, RefuseOk ch out ok p Kr j K) ∧ ¬ RefuseOk ch out ok p Kr j (ch j h₁)

/-- VA.THM2d [general; immediate]. The existential reading is coercion under some baseline. -/
theorem coercedE_iff (ch : ∀ i, H → C i) (out : H → X) (ok : Set X) (p : N) (Kr : C p) (j : N)
    (h₁ : H) : CoercedE ch out ok p Kr j h₁ ↔ ∃ Kb, CoercedB ch out ok p Kr j Kb h₁ := by
  simp only [CoercedE, coercedB_iff]
  constructor
  · rintro ⟨⟨K, hK⟩, h⟩
    exact ⟨K, hK, h⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨⟨K, hK⟩, h⟩

/-! ## 3. The baseline is a further datum -/

/-- Two agents: `false` the promiser, `true` the other. A history is a pair of cells: the
promiser's (`true` accept, `false` refuse) and the other's. -/
def chT : Bool → Bool × Bool → Bool := fun i h => if i then h.2 else h.1

/-- The outcome is acceptable (`true`) iff the promiser accepts or the other chose `true`. -/
def outT (h : Bool × Bool) : Bool := h.1 || h.2

theorem refuseOkT (K : Bool) :
    RefuseOk (C := fun _ => Bool) chT outT {true} false false true K ↔ K = true := by
  constructor
  · rintro ⟨-, hall⟩
    simpa [outT] using hall (false, K) (by simp [chT]) (by simp [chT])
  · rintro rfl
    refine ⟨⟨(false, true), by simp [chT], by simp [chT]⟩, ?_⟩
    rintro ⟨a, b⟩ _ h2
    simp only [chT, ite_true] at h2
    simp [outT, h2]

/-- VA.THM2e (the baseline is free; Padoa) [model]. One moment, one outcome map, one set of
acceptable outcomes and one actual history (the promiser accepts; the other chose `false`). If
the other's baseline is `true` (its `false` is a threat: the gunman), the promiser is coerced and
not bound; if the baseline is `false` (its `false` is doing nothing, its `true` a gift it need not
make: the non-donor), the promiser is not coerced and is bound. The existential reading counts
both as coercion, so it over-generates. The freedom field is the same throughout. -/
theorem baseline_free (m : Mode) (M : Freedoms.OneStep) :
    CoercedB (C := fun _ => Bool) chT outT {true} false false true true (true, false) ∧
    ¬ CoercedB (C := fun _ => Bool) chT outT {true} false false true false (true, false) ∧
    CoercedE (C := fun _ => Bool) chT outT {true} false false true (true, false) ∧
    ¬ Bound m NP (wV (vFree (toCoGround (C := fun _ => Bool) M chT outT {true} false false true
      true (true, false))) true) false true phi 1 ∧
    Bound m NP (wV (vFree (toCoGround (C := fun _ => Bool) M chT outT {true} false false true
      false (true, false))) true) false true phi 1 := by
  have hact : chT true (true, false) = false := by simp [chT]
  have hc1 : CoercedB (C := fun _ => Bool) chT outT {true} false false true true (true, false) := by
    rw [coercedB_iff, hact, refuseOkT, refuseOkT]; simp
  have hc0 : ¬ CoercedB (C := fun _ => Bool) chT outT {true} false false true false
      (true, false) := by
    rw [coercedB_iff, hact, refuseOkT]; simp
  refine ⟨hc1, hc0, (coercedE_iff _ _ _ _ _ _ _).2 ⟨true, hc1⟩, ?_, ?_⟩
  · rw [free_reading, coerced_toCoGround]; exact not_not.2 hc1
  · rw [free_reading, coerced_toCoGround]; exact hc0

end Agree.ValidityAgency
