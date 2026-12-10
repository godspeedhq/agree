/-
Agree.Embedding — 47.OPEN1 (41.OPEN2): 41 §3's embedding of the cyclic gadgets into a hypergraph.

Encoding: hyperedges `E : ι → Set V` (any index type, no finiteness needed); a family of wills
`W : ι → Set (V → X)` in `Agree.Gluing`'s cylinder representation. `IsFamily`: each will is a
non-empty cylinder over its hyperedge. `LocallyConsistent`: any two wills have equal projections onto
the common parties. `NoJoint`: no outcome lies in every will.

* `embed_*`: one generic embedding theorem covering 41 §3 and 47.THM3 at once.
* `cycle_embedding`: case (i), chordless cycle of length ≥ 4, values `ZMod 2`.
* `clique_embedding_sum`: case (ii), 41's sum gadget, values `ZMod (|C| - 1)`, "anything" elsewhere.
* `clique_embedding_binary`: case (ii), 47.THM3, values `Bool`, "at most one yes" elsewhere.
* `exists_minimalGap`: a clique gap (≥ 2 members) contains a minimal one (≥ 3 members).
* `embedding`: (i) or (ii) ⇒ a `Bool`-valued family, locally consistent, with no joint outcome.
-/
import Agree.Cyclic

namespace Agree
namespace Embedding

open Finset Cyclic

variable {V X ι A : Type*}

/-- A family of hyperedge wills is locally consistent (BFMY pairwise consistency, 28.DEF1 LK). -/
def LocallyConsistent (E : ι → Set V) (W : ι → Set (V → X)) : Prop :=
  ∀ i j, proj (E i ∩ E j) (W i) = proj (E i ∩ E j) (W j)

/-- A will family over the hypergraph `E`: each will is a non-empty cylinder over its hyperedge. -/
def IsFamily (E : ι → Set V) (W : ι → Set (V → X)) : Prop :=
  ∀ i, Cyl (E i) (W i) ∧ (W i).Nonempty

/-- No joint outcome. -/
def NoJoint (W : ι → Set (V → X)) : Prop := ¬ ∃ t, ∀ i, t ∈ W i

theorem proj_univ (S : Set V) : proj S (Set.univ : Set (V → X)) = Set.univ :=
  Set.eq_univ_of_forall fun t => ⟨t, trivial, fun _ _ => rfl⟩

theorem nonempty_of_proj {S : Set V} {Z : Set (V → X)} (h : (proj S Z).Nonempty) : Z.Nonempty := by
  obtain ⟨_, u, hu, _⟩ := h; exact ⟨u, hu⟩

theorem cyl_mono {S T : Set V} {W : Set (V → X)} (hST : S ⊆ T) (h : Cyl S W) : Cyl T W :=
  fun t u htu ht => h t u (fun n hn => htu n (hST hn)) ht

/-! ### The generic embedding -/

section Generic

variable (E : ι → Set V) (B : A → Set V) (G : A → Set (V → X)) (D : ι → Set (V → X))

open Classical in
/-- The embedded family: a hyperedge containing the base `B a` of a gadget relation carries `G a`;
any other hyperedge carries the background will `D i`. -/
noncomputable def embed (i : ι) : Set (V → X) :=
  if h : ∃ a, B a ⊆ E i then G (Classical.choose h) else D i

variable {E B G D}

theorem embed_of (hU : ∀ i a b, B a ⊆ E i → B b ⊆ E i → a = b) {i : ι} {a : A}
    (ha : B a ⊆ E i) : embed E B G D i = G a := by
  have h : ∃ a, B a ⊆ E i := ⟨a, ha⟩
  simp only [embed, h, ↓reduceDIte]
  rw [hU i _ _ (Classical.choose_spec h) ha]

theorem embed_of_not {i : ι} (h : ¬ ∃ a, B a ⊆ E i) : embed E B G D i = D i := by
  simp only [embed, h, ↓reduceDIte]

/-- The generic embedding theorem. Hypotheses:
* (U) a hyperedge contains the base of at most one gadget relation;
* (Cov) every gadget base lies in some hyperedge;
* (PG) a gadget relation sitting in hyperedge `e` projects onto any `S ⊆ e` that misses part of its
  base as the reference set `Q S`;
* (PD) a background will projects onto any `S` inside its hyperedge as `Q S`;
* the gadget relations have no common point, and are cylinders over their bases.
Then the embedded family is locally consistent and has no joint outcome. -/
theorem embed_locally_consistent (Q : Set V → Set (V → X))
    (hU : ∀ i a b, B a ⊆ E i → B b ⊆ E i → a = b)
    (hPG : ∀ i a S, B a ⊆ E i → S ⊆ E i → ¬ B a ⊆ S → proj S (G a) = Q S)
    (hPD : ∀ i S, (¬ ∃ a, B a ⊆ E i) → S ⊆ E i → proj S (D i) = Q S) :
    LocallyConsistent E (embed E B G D) := by
  intro i j
  by_cases hS : ∃ a, B a ⊆ E i ∩ E j
  · obtain ⟨a, ha⟩ := hS
    rw [embed_of hU (fun x hx => (ha hx).1), embed_of hU (fun x hx => (ha hx).2)]
  · push Not at hS
    have side : ∀ k, E i ∩ E j ⊆ E k → proj (E i ∩ E j) (embed E B G D k) = Q (E i ∩ E j) := by
      intro k hk
      by_cases hk' : ∃ a, B a ⊆ E k
      · obtain ⟨a, ha⟩ := hk'
        rw [embed_of hU ha]
        exact hPG k a _ ha hk (hS a)
      · rw [embed_of_not hk']
        exact hPD k _ hk' hk
    rw [side i Set.inter_subset_left, side j Set.inter_subset_right]

theorem embed_noJoint (hU : ∀ i a b, B a ⊆ E i → B b ⊆ E i → a = b)
    (hCov : ∀ a, ∃ i, B a ⊆ E i) (hG : ¬ ∃ t, ∀ a, t ∈ G a) :
    NoJoint (embed E B G D) := by
  rintro ⟨t, ht⟩
  refine hG ⟨t, fun a => ?_⟩
  obtain ⟨i, hi⟩ := hCov a
  have := ht i
  rwa [embed_of hU hi] at this

theorem embed_isFamily (Q : Set V → Set (V → X))
    (hU : ∀ i a b, B a ⊆ E i → B b ⊆ E i → a = b)
    (hPG : ∀ i a S, B a ⊆ E i → S ⊆ E i → ¬ B a ⊆ S → proj S (G a) = Q S)
    (hPD : ∀ i S, (¬ ∃ a, B a ⊆ E i) → S ⊆ E i → proj S (D i) = Q S)
    (hQ : (Q ∅).Nonempty) (hB : ∀ a, (B a).Nonempty)
    (hGc : ∀ a, Cyl (B a) (G a)) (hDc : ∀ i, Cyl (E i) (D i)) :
    IsFamily E (embed E B G D) := by
  intro i
  by_cases hk : ∃ a, B a ⊆ E i
  · obtain ⟨a, ha⟩ := hk
    rw [embed_of hU ha]
    refine ⟨cyl_mono ha (hGc a), nonempty_of_proj (S := ∅) ?_⟩
    obtain ⟨x, hx⟩ := hB a
    rw [hPG i a ∅ ha (Set.empty_subset _) (fun h => h hx)]
    exact hQ
  · rw [embed_of_not hk]
    refine ⟨hDc i, nonempty_of_proj (S := ∅) ?_⟩
    rw [hPD i ∅ hk (Set.empty_subset _)]
    exact hQ

end Generic

/-- `ZMod 2 ≃ Bool`. -/
def zmod2Bool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Relabelling the values along a bijection preserves all three properties. -/
theorem transport {Y : Type*} (e : X ≃ Y) {E : ι → Set V} (W : ι → Set (V → X)) :
    let W' : ι → Set (V → Y) := fun i => {t | (e.symm ∘ t) ∈ W i}
    (IsFamily E W → IsFamily E W') ∧ (LocallyConsistent E W → LocallyConsistent E W') ∧
      (NoJoint W → NoJoint W') := by
  intro W'
  have hp : ∀ (S : Set V) (Z : Set (V → X)) (t : V → Y),
      t ∈ proj S {t | (e.symm ∘ t) ∈ Z} ↔ (e.symm ∘ t) ∈ proj S Z := by
    intro S Z t
    constructor
    · rintro ⟨u, hu, htu⟩
      exact ⟨e.symm ∘ u, hu, fun n hn => by simp [htu n hn]⟩
    · rintro ⟨u, hu, htu⟩
      refine ⟨e ∘ u, by simpa [Function.comp_def] using hu, fun n hn => ?_⟩
      have := htu n hn
      simp only [Function.comp_apply] at this ⊢
      rw [← this, Equiv.apply_symm_apply]
  refine ⟨fun hF i => ⟨fun t u htu ht => (hF i).1 _ _ (fun n hn => by simp [htu n hn]) ht, ?_⟩,
    fun hL i j => Set.ext fun t => by rw [hp, hp, hL i j], fun hN ⟨t, ht⟩ => hN ⟨_, ht⟩⟩
  obtain ⟨u, hu⟩ := (hF i).2
  exact ⟨e ∘ u, by simpa [W', Function.comp_def] using hu⟩

theorem transport_bool {E : ι → Set V} (W : ι → Set (V → ZMod 2)) :
    (IsFamily E W → IsFamily E (fun i => {t : V → Bool | (zmod2Bool.symm ∘ t) ∈ W i})) ∧
    (LocallyConsistent E W →
      LocallyConsistent E (fun i => {t : V → Bool | (zmod2Bool.symm ∘ t) ∈ W i})) ∧
    (NoJoint W → NoJoint (fun i => {t : V → Bool | (zmod2Bool.symm ∘ t) ∈ W i})) :=
  transport zmod2Bool W

theorem zmod_ne_zero {k n : ℕ} (hn : 0 < n) (hk : n < k) : ((n : ℕ) : ZMod k) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff n k).mp h
  exact absurd (Nat.le_of_dvd hn this) (by omega)

/-! ### Case (i): a chordless cycle of length at least 4 -/

section CycleCase

variable {k : ℕ}

/-- `c` is a chordless cycle of length `k ≥ 4` in the primal graph of the hypergraph `E`:
distinct vertices, consecutive ones share a hyperedge, and a hyperedge containing two cycle
vertices contains only equal or consecutive ones. -/
structure ChordlessCycle (E : ι → Set V) (k : ℕ) (c : ZMod k → V) : Prop where
  four : 4 ≤ k
  inj : Function.Injective c
  edge : ∀ i, ∃ e, c i ∈ E e ∧ c (i + 1) ∈ E e
  chordless : ∀ e i j, c i ∈ E e → c j ∈ E e → j = i ∨ j = i + 1 ∨ i = j + 1

/-- The base of the `i`-th cycle relation. -/
def cycBase (c : ZMod k → V) (i : ZMod k) : Set V := {c i, c (i + 1)}

/-- The `i`-th cycle relation (41.THM2's `stepWill`, transported along `c`). -/
def cycWill (c : ZMod k → V) (d : ZMod k → ZMod 2) (i : ZMod k) : Set (V → ZMod 2) :=
  {t | t (c (i + 1)) = t (c i) + d i}

theorem cycWill_cyl (c : ZMod k → V) (d : ZMod k → ZMod 2) (i : ZMod k) :
    Cyl (cycBase c i) (cycWill c d i) := by
  intro t u h ht
  simp only [cycWill, Set.mem_ofPred_eq] at ht ⊢
  rw [← h _ (by simp [cycBase]), ← h _ (by simp [cycBase]), ht]

theorem cycWill_proj (c : ZMod k → V) (hc : Function.Injective c) (h1 : (1 : ZMod k) ≠ 0)
    (d : ZMod k → ZMod 2) (i : ZMod k) {S : Set V} (hS : ¬ cycBase c i ⊆ S) :
    proj S (cycWill c d i) = Set.univ := by
  classical
  have hne : c i ≠ c (i + 1) := fun h => h1 (by
    have := congrArg (· - i) (hc h); simp only [add_sub_cancel_left, sub_self] at this
    exact this.symm)
  ext t
  simp only [proj, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : c (i + 1) ∈ S
  · have h0 : c i ∉ S := fun h0 => hS (by
      intro x hx; simp only [cycBase, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption)
    refine ⟨Function.update t (c i) (t (c (i + 1)) - d i), ?_, fun n hn => ?_⟩
    · simp [cycWill, Function.update_of_ne hne.symm]
    · have : n ≠ c i := fun e => h0 (e ▸ hn)
      simp [Function.update_of_ne this]
  · refine ⟨Function.update t (c (i + 1)) (t (c i) + d i), ?_, fun n hn => ?_⟩
    · simp [cycWill, Function.update_of_ne hne]
    · have : n ≠ c (i + 1) := fun e => h (e ▸ hn)
      simp [Function.update_of_ne this]

/-- 41 §3 case (i), formalised: a chordless cycle of length `≥ 4` in the primal graph carries a
non-empty, cylindrical, locally consistent family of binary (`ZMod 2`) wills with no joint outcome.
The hyperedges meeting the cycle in a consecutive pair carry that pair's difference equation, the
others carry "anything". -/
theorem cycle_embedding (E : ι → Set V) (c : ZMod k → V) (hc : ChordlessCycle E k c) :
    ∃ W : ι → Set (V → ZMod 2), IsFamily E W ∧ LocallyConsistent E W ∧ NoJoint W := by
  have h4 := hc.four
  have h1 : (1 : ZMod k) ≠ 0 := by exact_mod_cast zmod_ne_zero (n := 1) (by norm_num) (by omega)
  have h2 : (2 : ZMod k) ≠ 0 := by exact_mod_cast zmod_ne_zero (n := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod k) ≠ 0 := by exact_mod_cast zmod_ne_zero (n := 3) (by norm_num) (by omega)
  let d : ZMod k → ZMod 2 := fun i => if i = 0 then 1 else 0
  let B := cycBase c
  let G := cycWill c d
  let D : ι → Set (V → ZMod 2) := fun _ => Set.univ
  let Q : Set V → Set (V → ZMod 2) := fun _ => Set.univ
  -- (U): a hyperedge contains at most one consecutive pair (this is where `k ≥ 4` is used)
  have hU : ∀ e a b, B a ⊆ E e → B b ⊆ E e → a = b := by
    intro e a b ha hb
    have ma0 : c a ∈ E e := ha (by simp [B, cycBase])
    have ma1 : c (a + 1) ∈ E e := ha (by simp [B, cycBase])
    have mb0 : c b ∈ E e := hb (by simp [B, cycBase])
    have mb1 : c (b + 1) ∈ E e := hb (by simp [B, cycBase])
    rcases hc.chordless e a b ma0 mb0 with h | h | h
    · exact h.symm
    · subst h
      rcases hc.chordless e a (a + 1 + 1) ma0 mb1 with h' | h' | h'
      · exact absurd (by linear_combination h') h2
      · exact absurd (by linear_combination h') h1
      · exact absurd (by linear_combination -h') h3
    · subst h
      rcases hc.chordless e b (b + 1 + 1) mb0 ma1 with h' | h' | h'
      · exact absurd (by linear_combination h') h2
      · exact absurd (by linear_combination h') h1
      · exact absurd (by linear_combination -h') h3
  have hPG : ∀ i a S, B a ⊆ E i → S ⊆ E i → ¬ B a ⊆ S → proj S (G a) = Q S :=
    fun _ a _ _ _ hS => cycWill_proj c hc.inj h1 d a hS
  have hPD : ∀ i S, (¬ ∃ a, B a ⊆ E i) → S ⊆ E i → proj S (D i) = Q S :=
    fun _ S _ _ => proj_univ S
  have hG : ¬ ∃ t, ∀ a, t ∈ G a := by
    rintro ⟨t, ht⟩
    have : NeZero k := ⟨by omega⟩
    refine cycle_no_joint (k := k) d ?_ ⟨t ∘ c, fun i => ht i⟩
    simp only [d, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    decide
  refine ⟨embed E B G D, embed_isFamily Q hU hPG hPD ⟨0, trivial⟩ ?_ (cycWill_cyl c d)
    (fun _ _ _ _ _ => trivial), embed_locally_consistent Q hU hPG hPD,
    embed_noJoint hU (fun a => ?_) hG⟩
  · exact fun a => ⟨c a, by simp [B, cycBase]⟩
  · obtain ⟨e, h0, h1⟩ := hc.edge a
    exact ⟨e, fun x hx => by
      simp only [B, cycBase, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption⟩

end CycleCase

/-! ### Case (ii): a primal clique contained in no hyperedge -/

section CliqueCase

variable [DecidableEq V]

/-- `C` is a primal clique (any two distinct members share a hyperedge), with at least two members,
contained in no hyperedge. -/
structure CliqueGap (E : ι → Set V) (C : Finset V) : Prop where
  two : 2 ≤ C.card
  clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ e, x ∈ E e ∧ y ∈ E e
  gap : ∀ e, ¬ (↑C : Set V) ⊆ E e

/-- A minimal clique gap: at least three members, in no hyperedge, but each "all but one" is in
some hyperedge. -/
structure MinimalGap (E : ι → Set V) (C : Finset V) : Prop where
  three : 3 ≤ C.card
  gap : ∀ e, ¬ (↑C : Set V) ⊆ E e
  almost : ∀ v ∈ C, ∃ e, (↑(C.erase v) : Set V) ⊆ E e

/-- 41 §3, first step: a clique gap contains a minimal one. -/
theorem exists_minimalGap {E : ι → Set V} {C : Finset V} (h : CliqueGap E C) :
    ∃ C' ⊆ C, MinimalGap E C' := by
  classical
  set P := C.powerset.filter (fun D : Finset V => ∀ e, ¬ (↑D : Set V) ⊆ E e)
  have hP : P.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self C, h.gap⟩⟩
  obtain ⟨C', hC'P, hmin⟩ := Finset.exists_min_image P Finset.card hP
  obtain ⟨hC'C, hgap⟩ := Finset.mem_filter.mp hC'P
  rw [Finset.mem_powerset] at hC'C
  refine ⟨C', hC'C, ⟨?_, hgap, fun v hv => ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by have := h.two; omega : 1 < C.card)
    interval_cases hc : C'.card
    · rw [Finset.card_eq_zero] at hc
      obtain ⟨e, _, _⟩ := h.clique x hx y hy hxy
      exact hgap e (by simp [hc])
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      have ha : a ∈ C := hC'C (Finset.mem_singleton_self a)
      obtain ⟨b, hb, hab⟩ : ∃ b ∈ C, a ≠ b := by
        by_cases hax : a = x
        · exact ⟨y, hy, hax ▸ hxy⟩
        · exact ⟨x, hx, hax⟩
      obtain ⟨e, hae, _⟩ := h.clique a ha b hb hab
      exact hgap e (by simpa using hae)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, hae, hbe⟩ := h.clique a (hC'C (by simp)) b (hC'C (by simp)) hab
      exact hgap e (by
        intro z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption)
  · by_contra hn
    push Not at hn
    have hmem : C'.erase v ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v C').trans hC'C), hn⟩
    have := hmin _ hmem
    have := Finset.card_erase_lt_of_mem hv
    omega

/-- (U) for the clique gadgets: a hyperedge contains `C ∖ {v}` for at most one `v ∈ C`. -/
theorem gap_unique {E : ι → Set V} {C : Finset V} (hgap : ∀ e, ¬ (↑C : Set V) ⊆ E e) :
    ∀ e (a b : {v // v ∈ C}), (↑(C.erase a) : Set V) ⊆ E e → (↑(C.erase b) : Set V) ⊆ E e →
      a = b := by
  intro e a b ha hb
  by_contra hne
  apply hgap e
  intro x hx
  by_cases hxa : x = a
  · exact hb (by
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨hx, fun h => hne (Subtype.ext (hxa.symm.trans h))⟩)
  · exact ha (by simp [hx, hxa])

/-- 41 §3 case (ii) with the sum gadget (41.THM1, values `ZMod (|C| - 1)`), the other hyperedges
carrying "anything". -/
theorem clique_embedding_sum (E : ι → Set V) (C : Finset V) (hC : MinimalGap E C) :
    ∃ W : ι → Set (V → ZMod (C.card - 1)), IsFamily E W ∧ LocallyConsistent E W ∧ NoJoint W := by
  have h3 := hC.three
  obtain ⟨c0, hc0⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  let b : V → ZMod (C.card - 1) := fun v => if v = c0 then 1 else 0
  let B : {v // v ∈ C} → Set V := fun a => ↑(C.erase a)
  let G : {v // v ∈ C} → Set (V → ZMod (C.card - 1)) := fun a => sumWill C b a
  let D : ι → Set (V → ZMod (C.card - 1)) := fun _ => Set.univ
  let Q : Set V → Set (V → ZMod (C.card - 1)) := fun _ => Set.univ
  have hU := gap_unique (E := E) hC.gap
  have hPG : ∀ i a S, B a ⊆ E i → S ⊆ E i → ¬ B a ⊆ S → proj S (G a) = Q S := by
    intro _ a S _ _ hS
    obtain ⟨u, hu, huS⟩ := Set.not_subset.mp hS
    exact sumWill_proj_univ C b a (Finset.mem_coe.mp hu) huS
  have hPD : ∀ i S, (¬ ∃ a, B a ⊆ E i) → S ⊆ E i → proj S (D i) = Q S :=
    fun _ S _ _ => proj_univ S
  have hG : ¬ ∃ t, ∀ a, t ∈ G a := by
    rintro ⟨t, ht⟩
    refine clique_no_joint C b ?_ ⟨t, fun v hv => ht ⟨v, hv⟩⟩
    simp only [b, Finset.sum_ite_eq', hc0, ite_true]
    exact_mod_cast zmod_ne_zero (n := 1) (k := C.card - 1) (by norm_num) (by omega)
  refine ⟨embed E B G D, embed_isFamily Q hU hPG hPD ⟨0, trivial⟩ (fun a => ?_)
    (fun a => sumWill_cyl C b a) (fun _ _ _ _ _ => trivial),
    embed_locally_consistent Q hU hPG hPD, embed_noJoint hU (fun a => hC.almost a a.2) hG⟩
  have : 0 < (C.erase a).card := by rw [Finset.card_erase_of_mem a.2]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp this
  exact ⟨x, Finset.mem_coe.mpr hx⟩

omit [DecidableEq V] in
theorem yes_mono {S T : Finset V} (h : S ⊆ T) (t : V → Bool) : yes S t ≤ yes T t :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

open Classical in
/-- "At most one yes among the members of `C` in `S`". -/
noncomputable def atMostOne (C : Finset V) (S : Set V) : Set (V → Bool) :=
  {t | yes (C.filter (· ∈ S)) t ≤ 1}

omit [DecidableEq V] in
open Classical in
theorem atMostOne_cyl (C : Finset V) (S : Set V) : Cyl S (atMostOne C S) := by
  intro t u h ht
  simp only [atMostOne, Set.mem_ofPred_eq] at ht ⊢
  rwa [← yes_congr fun x hx => h x (Finset.mem_filter.mp hx).2]

omit [DecidableEq V] in
/-- "At most one yes" over `T` projects onto `S ⊆ T` as "at most one yes" over `S`. -/
theorem atMostOne_proj (C : Finset V) {S T : Set V} (hST : S ⊆ T) :
    proj S (atMostOne C T) = atMostOne C S := by
  classical
  ext t
  simp only [proj, atMostOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, htu⟩
    rw [yes_congr fun x hx => htu x (Finset.mem_filter.mp hx).2]
    refine le_trans (yes_mono ?_ u) hu
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hST hx.2⟩
  · intro h
    set u : V → Bool := fun x => if x ∈ S then t x else false
    refine ⟨u, le_trans (b := yes (C.filter (· ∈ S)) u) ?_ (le_trans (le_of_eq ?_) h),
      fun x hx => by simp [u, hx]⟩
    · exact Finset.card_le_card fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        have hxS : x ∈ S := by by_contra hn; simp [u, hn] at hx2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1).1, hxS⟩, hx2⟩
    · exact yes_congr fun x hx => by simp [u, (Finset.mem_filter.mp hx).2]

/-- 47.THM3, formalised: case (ii) with two values. A hyperedge containing `C ∖ {v}` carries "exactly
one yes among `C ∖ {v}`" (42's `oneWill`); every other hyperedge `g` carries "at most one yes among
`g ∩ C`". -/
theorem clique_embedding_binary (E : ι → Set V) (C : Finset V) (hC : MinimalGap E C) :
    ∃ W : ι → Set (V → Bool), IsFamily E W ∧ LocallyConsistent E W ∧ NoJoint W := by
  classical
  have h3 := hC.three
  let B : {v // v ∈ C} → Set V := fun a => ↑(C.erase a)
  let G : {v // v ∈ C} → Set (V → Bool) := fun a => oneWill C a
  let D : ι → Set (V → Bool) := fun i => atMostOne C (E i)
  let Q : Set V → Set (V → Bool) := fun S => atMostOne C S
  have hU := gap_unique (E := E) hC.gap
  have hPG : ∀ i a S, B a ⊆ E i → S ⊆ E i → ¬ B a ⊆ S → proj S (G a) = Q S := by
    intro i a S ha hSi hS
    obtain ⟨u, hu, huS⟩ := Set.not_subset.mp hS
    -- `a` itself is outside `E i`, hence outside `S`: otherwise `E i ⊇ C`
    have haS : (a : V) ∉ S := fun h => hC.gap i (by
      intro x hx
      by_cases hxa : x = a
      · exact hxa ▸ hSi h
      · exact ha (by simp [B, Finset.mem_coe.mp hx, hxa]))
    ext t
    rw [oneWill_proj C a (Finset.mem_coe.mp hu) huS]
    simp only [Q, atMostOne, Set.mem_ofPred_eq]
    have : (C.erase a).filter (· ∈ S) = C.filter (· ∈ S) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, hxS⟩; exact ⟨hx, hxS⟩
      · rintro ⟨hx, hxS⟩; exact ⟨⟨fun e => haS (e ▸ hxS), hx⟩, hxS⟩
    rw [this]
  have hPD : ∀ i S, (¬ ∃ a, B a ⊆ E i) → S ⊆ E i → proj S (D i) = Q S :=
    fun i _ _ hS => atMostOne_proj C hS
  have hG : ¬ ∃ t, ∀ a, t ∈ G a := by
    rintro ⟨t, ht⟩
    exact oneWill_no_joint C h3 ⟨t, fun v hv => ht ⟨v, hv⟩⟩
  have hQ : (Q ∅).Nonempty := ⟨fun _ => false, by simp [Q, atMostOne, yes]⟩
  refine ⟨embed E B G D, embed_isFamily Q hU hPG hPD hQ (fun a => ?_)
    (fun a => ?_) (fun i => atMostOne_cyl C (E i)),
    embed_locally_consistent Q hU hPG hPD, embed_noJoint hU (fun a => hC.almost a a.2) hG⟩
  · have : 0 < (C.erase a).card := by rw [Finset.card_erase_of_mem a.2]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp this
    exact ⟨x, Finset.mem_coe.mpr hx⟩
  · intro t u h ht
    simp only [G, oneWill, Set.mem_ofPred_eq] at ht ⊢
    rwa [← yes_congr fun x hx => h x (Finset.mem_coe.mpr hx)]

/-- 41.THM0's construction, end to end, case (ii): a primal clique (≥ 2 members) in no hyperedge
yields a binary family with all the properties. -/
theorem cliqueGap_embedding (E : ι → Set V) (C : Finset V) (hC : CliqueGap E C) :
    ∃ W : ι → Set (V → Bool), IsFamily E W ∧ LocallyConsistent E W ∧ NoJoint W := by
  obtain ⟨C', _, hC'⟩ := exists_minimalGap hC
  exact clique_embedding_binary E C' hC'

end CliqueCase

/-- 41.THM0 (the "only if" direction of 41.COR1), modulo BFMY's structural dichotomy: if the
hypergraph has a chordless cycle of length ≥ 4 in its primal graph, or a primal clique (≥ 2 members)
contained in no hyperedge, some binary (two-valued) family of non-empty hyperedge wills is locally
consistent and has no joint outcome. Binary values: `Bool` for the clique, `ZMod 2` for the cycle,
transported to `Bool` below. -/
theorem embedding [DecidableEq V] (E : ι → Set V)
    (h : (∃ k, ∃ c : ZMod k → V, ChordlessCycle E k c) ∨ ∃ C : Finset V, CliqueGap E C) :
    ∃ W : ι → Set (V → Bool), IsFamily E W ∧ LocallyConsistent E W ∧ NoJoint W := by
  rcases h with ⟨k, c, hc⟩ | ⟨C, hC⟩
  · obtain ⟨W, hF, hL, hN⟩ := cycle_embedding E c hc
    exact ⟨_, (transport_bool (E := E) W).1 hF, (transport_bool (E := E) W).2.1 hL, (transport_bool (E := E) W).2.2 hN⟩
  · exact cliqueGap_embedding E C hC

end Embedding
end Agree
