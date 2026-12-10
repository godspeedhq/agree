/-
Agree.Tree — stages 14–15: the branching structure (P1a, P2).

Informal sources: notes/14 (14.DEF1–DEF8, 14.THM1–THM6, 14.CEX1), notes/15 (15.THM1, 15.THM2).
Formalised in notes/32.

Two layers.

* `Moment`: one moment. `H` is the set of histories through it; each agent `i` has a choice map
  `ch i : H → C i` sending a history to the cell containing it (a partition of `H` is the kernel of
  such a map). Independence of agents (IA) is surjectivity of the joint map.

* `DTree`: discrete trees in which every history is finite (an inductive type: well-founded, any
  branching, unbounded height allowed). At a node, `S` is the set of immediate successors and
  `c i : S → C i` gives agent `i`'s cell. A history through a node is a successor followed by a
  history of the subtree. Choices are attached to immediate successors, so NC (no choice between
  undivided histories) holds by construction; `nc_iff_factors` shows that at one moment this
  representation loses nothing.

Assumptions: Lean's core logic and Mathlib; `Classical` where a selection is extended or a failing
profile is chosen (stated per theorem in notes/32).
-/
import Agree.Kernel
import Mathlib.Tactic

namespace Agree

/-! ## One moment -/

namespace Moment

variable {H N : Type*} {C : N → Type*}

/-- The profile of cells a history falls in. -/
def cells (ch : ∀ i, H → C i) (h : H) : ∀ i, C i := fun i => ch i h

/-- 14.DEF3 (independence of agents): every selection of one cell per agent is hit by a history. -/
def IA (ch : ∀ i, H → C i) : Prop := Function.Surjective (cells ch)

/-- 14.THM1: IA is exactly "every selection of cells has non-empty intersection". -/
theorem ia_iff (ch : ∀ i, H → C i) :
    IA ch ↔ ∀ k : ∀ i, C i, ∃ h, ∀ i, ch i h = k i := by
  constructor
  · intro hs k
    obtain ⟨h, hh⟩ := hs k
    exact ⟨h, fun i => congrFun hh i⟩
  · intro hk k
    obtain ⟨h, hh⟩ := hk k
    exact ⟨h, funext hh⟩

/-- 14.DEF2 (NC) in a discrete tree: if two histories pass through the same immediate successor
(they are undivided), no agent's choice separates them. `next h` is the successor `h` passes through. -/
def NC {S : Type*} (next : H → S) (ch : ∀ i, H → C i) : Prop := ∀ i, KerLe next (ch i)

/-- NC holds iff every choice is a function of the immediate successor. This justifies attaching
choices to successors in `DTree` below. -/
theorem nc_iff_factors {S : Type*} [∀ i, Nonempty (C i)] (next : H → S) (ch : ∀ i, H → C i) :
    NC next ch ↔ ∃ c : ∀ i, S → C i, ∀ i, ch i = c i ∘ next := by
  constructor
  · intro h
    choose c hc using fun i => (factorisation next (ch i)).mpr (h i)
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩ i
    rw [hc i]
    exact (factorisation next (c i ∘ next)).mp ⟨c i, rfl⟩

/-- 14.THM4 (but-for source is defined under IA): for any alternative cell `K` of `i`, some history
has `i` in `K` and every other agent where it was on `h`. -/
theorem butFor_defined (ch : ∀ i, H → C i) (hIA : IA ch) (i : N) (K : C i) (h : H) :
    ∃ h', ch i h' = K ∧ ∀ j, j ≠ i → ch j h' = ch j h := by
  classical
  obtain ⟨h', hh⟩ := hIA (Function.update (cells ch h) i K)
  refine ⟨h', ?_, fun j hj => ?_⟩
  · simpa [cells] using congrFun hh i
  · simpa [cells, Function.update_of_ne hj] using congrFun hh j

/-- 14.THM4, second half: without IA the counterfactual can be empty. Two agents whose cells are
perfectly correlated (one history per matching pair): "had agent 0 chosen `false`, with agent 1 as
it was on the history `true`" picks out no history. -/
theorem butFor_undefined_without_ia :
    let ch : Fin 2 → Bool → Bool := fun _ h => h
    ¬ IA (C := fun _ => Bool) ch ∧
      ¬ ∃ h', ch 0 h' = false ∧ ∀ j, j ≠ 0 → ch j h' = ch j true := by
  intro ch
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨h, hh⟩ := hs (fun i => decide (i = 0))
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    simp [cells, ch] at h0 h1
    simp [h0] at h1
  · rintro ⟨h', h0, h1⟩
    have := h1 1 (by decide)
    simp [ch] at h0 this
    simp [h0] at this

/-- `K` guarantees `φ` for agent `i`: every history in the cell satisfies `φ`. -/
def Guarantees (ch : ∀ i, H → C i) (i : N) (K : C i) (φ : H → Prop) : Prop :=
  ∀ h, ch i h = K → φ h

/-- 14.THM5 (no one can guarantee what another can prevent), under IA. Needs at least one history:
with none, every cell guarantees everything vacuously (see `guarantee_vacuous_without_histories`). -/
theorem no_guarantee_against [Nonempty H] (ch : ∀ i, H → C i) (hIA : IA ch) {i j : N} (hij : i ≠ j)
    {φ : H → Prop} (Kj : C j) (hj : ∀ h, ch j h = Kj → ¬ φ h) (K : C i) :
    ¬ Guarantees ch i K φ := by
  classical
  intro hK
  obtain ⟨h0⟩ := ‹Nonempty H›
  obtain ⟨h, hh⟩ := hIA (Function.update (Function.update (cells ch h0) i K) j Kj)
  have hi : ch i h = K := by
    simpa [cells, Function.update_of_ne hij] using congrFun hh i
  have hjj : ch j h = Kj := by simpa [cells] using congrFun hh j
  exact hj h hjj (hK h hi)

/-- The boundary of 14.THM5: a moment with no histories, two agents with one cell each. IA holds
vacuously only if the cell types are empty, so here IA fails; but the guarantee and the prevention
both hold, which is why `no_guarantee_against` needs a history. -/
theorem guarantee_vacuous_without_histories :
    let ch : Fin 2 → Empty → Unit := fun _ h => h.elim
    Guarantees (C := fun _ => Unit) ch 0 () (fun _ => False) ∧
      Guarantees (C := fun _ => Unit) ch 1 () (fun _ => True) := by
  intro ch
  exact ⟨fun h => h.elim, fun h => h.elim⟩

/-- 14.THM6 (group agency): under IA every selection of cells for a group is realised. -/
theorem group_ia [Nonempty H] (ch : ∀ i, H → C i) (hIA : IA ch) (G : Set N) :
    Function.Surjective (fun (h : H) (i : G) => ch i h) := by
  classical
  intro k
  obtain ⟨h0⟩ := ‹Nonempty H›
  obtain ⟨h, hh⟩ := hIA (fun i => if hi : i ∈ G then k ⟨i, hi⟩ else ch i h0)
  refine ⟨h, funext fun i => ?_⟩
  simpa [cells, i.2] using congrFun hh i

/-- Group agency is not individual agency summed: two independent agents, histories = pairs of
choices, `φ` = "both chose `true`". Neither can guarantee `φ`; together they can. -/
theorem group_exceeds_members :
    let ch : Fin 2 → Bool × Bool → Bool := fun i h => if i = 0 then h.1 else h.2
    let φ : Bool × Bool → Prop := fun h => h = (true, true)
    IA (C := fun _ => Bool) ch ∧
      (∀ i K, ¬ Guarantees (C := fun _ => Bool) ch i K φ) ∧
      (∀ h, ch 0 h = true → ch 1 h = true → φ h) := by
  intro ch φ
  refine ⟨?_, ?_, ?_⟩
  · intro k
    refine ⟨(k 0, k 1), funext fun i => ?_⟩
    fin_cases i <;> rfl
  · intro i K hK
    fin_cases i
    · have := hK (K, false) rfl
      simp [φ] at this
    · have := hK (false, K) rfl
      simp [φ] at this
  · rintro ⟨a, b⟩ ha hb
    simp [ch] at ha hb
    simp [φ, ha, hb]

/-- 15.THM2 (necessary agreement in act under IA is non-interference). `Fit` judges a profile of
cells. Under IA, fit on every history iff fit on every selection. A restatement of surjectivity:
recorded so that the informal theorem's content is visible. -/
theorem necessary_iff_noninterfering (ch : ∀ i, H → C i) (hIA : IA ch) (Fit : (∀ i, C i) → Prop) :
    (∀ h, Fit (cells ch h)) ↔ ∀ k, Fit k := by
  constructor
  · intro h k
    obtain ⟨x, rfl⟩ := hIA k
    exact h x
  · intro h x
    exact h _

end Moment

/-! ## 15.THM1: necessary co-determination under a product -/

section CoDet

variable {Ω S T : Type*}

/-- Two functions on `Ω` have equal kernels. -/
def SameKernel (s : Ω → S) (t : Ω → T) : Prop := KerLe s t ∧ KerLe t s

/-- 15.THM1. Realisable profiles form a product `R₁ × R₂`. Every realisable profile is
co-determined iff all strategies of both agents share one kernel `κ`. Both sets must be non-empty:
see `necessary_codetermination_needs_nonempty`. -/
theorem necessary_codetermination (R₁ : Set (Ω → S)) (R₂ : Set (Ω → T))
    (h1 : R₁.Nonempty) (h2 : R₂.Nonempty) :
    (∀ s ∈ R₁, ∀ t ∈ R₂, SameKernel s t) ↔
      ∃ κ : Ω → Ω → Prop, (∀ s ∈ R₁, ∀ a b, s a = s b ↔ κ a b) ∧
        (∀ t ∈ R₂, ∀ a b, t a = t b ↔ κ a b) := by
  obtain ⟨s0, hs0⟩ := h1
  obtain ⟨t0, ht0⟩ := h2
  constructor
  · intro h
    refine ⟨fun a b => s0 a = s0 b, fun s hs a b => ?_, fun t ht a b => ?_⟩
    · have h1 := h s hs t0 ht0
      have h2 := h s0 hs0 t0 ht0
      exact ⟨fun e => h2.2 a b (h1.1 a b e), fun e => h1.2 a b (h2.1 a b e)⟩
    · have := h s0 hs0 t ht
      exact ⟨this.2 a b, this.1 a b⟩
  · rintro ⟨κ, hR₁, hR₂⟩ s hs t ht
    exact ⟨fun a b e => (hR₂ t ht a b).2 ((hR₁ s hs a b).1 e),
           fun a b e => (hR₁ s hs a b).2 ((hR₂ t ht a b).1 e)⟩

/-- The boundary of 15.THM1: if one agent has no strategies, every profile is co-determined
vacuously, while the other agent's strategies need not share a kernel. -/
theorem necessary_codetermination_needs_nonempty :
    let R₂ : Set (Bool → Bool) := {id, fun _ => true}
    (∀ s ∈ (∅ : Set (Bool → Bool)), ∀ t ∈ R₂, SameKernel s t) ∧
      ¬ ∃ κ : Bool → Bool → Prop, ∀ t ∈ R₂, ∀ a b, t a = t b ↔ κ a b := by
  intro R₂
  refine ⟨fun s hs => by simp at hs, ?_⟩
  rintro ⟨κ, hκ⟩
  have e1 := hκ id (by simp [R₂]) true false
  have e2 := hκ (fun _ => true) (by simp [R₂]) true false
  simp at e1 e2
  exact e1 e2

end CoDet

/-! ## Discrete trees with finite histories -/

universe u

/-- A discrete tree in which every history is finite. At a `node`, `S` is the set of immediate
successors, `C i` the cells of agent `i`, `c i s` the cell of `i` containing the histories through
`s`, and `next s` the subtree at `s`. Branching not separated by any agent's cells is nature's. -/
inductive DTree (N : Type u) : Type (u + 1)
  | leaf : DTree N
  | node (S : Type u) (C : N → Type u) (c : ∀ i, S → C i) (next : S → DTree N) : DTree N

namespace DTree

variable {N : Type u}

/-- Histories through the root. -/
def Hist : DTree N → Type u
  | leaf => PUnit
  | node S _ _ next => Σ s : S, Hist (next s)

/-- 14.DEF5: a strategy for `i` assigns a cell at every node. -/
def Strat (i : N) : DTree N → Type u
  | leaf => PUnit
  | node S C _ next => C i × ((s : S) → Strat i (next s))

/-- A history realises a profile of strategies if it lies in every prescribed cell along its way. -/
def Realises : (t : DTree N) → (∀ i, Strat i t) → Hist t → Prop
  | leaf, _, _ => True
  | node _ _ c next, σ, ⟨s, h⟩ =>
      (∀ i, c i s = (σ i).1) ∧ Realises (next s) (fun i => (σ i).2 s) h

/-- Every profile of strategies is realised by some history. -/
def AllRealisable (t : DTree N) : Prop := ∀ σ : ∀ i, Strat i t, ∃ h, Realises t σ h

/-- IA at every node. -/
def IAAll : DTree N → Prop
  | leaf => True
  | node _ _ c next => Function.Surjective (fun s i => c i s) ∧ ∀ s, IAAll (next s)

/-- The exact condition (found in formalisation, notes/32): every selection of cells is realised
by some successor whose subtree is again viable. -/
def Viable : DTree N → Prop
  | leaf => True
  | node _ C c next => ∀ k : ∀ i, C i, ∃ s, (∀ i, c i s = k i) ∧ Viable (next s)

/-- Every agent has at least one cell at every node (true of any partition of a non-empty set). -/
def WellFormed : DTree N → Prop
  | leaf => True
  | node _ C _ next => (∀ i, Nonempty (C i)) ∧ ∀ s, WellFormed (next s)

/-- No nature: at every node, distinct successors are separated by some agent's cells. -/
def NoNature : DTree N → Prop
  | leaf => True
  | node _ _ c next => Function.Injective (fun s i => c i s) ∧ ∀ s, NoNature (next s)

theorem strat_nonempty (i : N) : ∀ t : DTree N, WellFormed t → Nonempty (Strat i t)
  | leaf, _ => ⟨PUnit.unit⟩
  | node _ _ _ next, ⟨hC, hn⟩ =>
      ⟨((hC i).some, fun s => (strat_nonempty i (next s) (hn s)).some)⟩

/-- IA everywhere implies viability. -/
theorem viable_of_iaAll : ∀ t : DTree N, IAAll t → Viable t
  | leaf, _ => trivial
  | node S C c next, ⟨hs, hn⟩ => by
      intro k
      obtain ⟨s, hsk⟩ := hs k
      exact ⟨s, fun i => congrFun hsk i, viable_of_iaAll (next s) (hn s)⟩

/-- Viability suffices for every profile to be realised. -/
theorem allRealisable_of_viable : ∀ t : DTree N, Viable t → AllRealisable t
  | leaf, _ => fun _ => ⟨PUnit.unit, trivial⟩
  | node S C c next, hv => by
      intro σ
      obtain ⟨s, hsk, hvs⟩ := hv (fun i => (σ i).1)
      obtain ⟨h, hh⟩ := allRealisable_of_viable (next s) hvs (fun i => (σ i).2 s)
      exact ⟨⟨s, h⟩, hsk, hh⟩

/-- 14.THM2 as stated informally: IA at every node ⇒ every profile is realised. -/
theorem allRealisable_of_iaAll (t : DTree N) (h : IAAll t) : AllRealisable t :=
  allRealisable_of_viable t (viable_of_iaAll t h)

/-- Viability is exactly the condition for every profile to be realised (in well-formed trees). -/
theorem viable_iff_allRealisable : ∀ t : DTree N, WellFormed t → (Viable t ↔ AllRealisable t)
  | leaf, _ => ⟨fun _ _ => ⟨PUnit.unit, trivial⟩, fun _ => trivial⟩
  | node S C c next, ⟨hC, hn⟩ => by
      classical
      refine ⟨allRealisable_of_viable _, fun hall k => ?_⟩
      by_contra hne0
      have hne : ∀ s, (∀ i, c i s = k i) → ¬ Viable (next s) :=
        fun s hs hv => hne0 ⟨s, hs, hv⟩
      -- For each successor, a profile of substrategies that fails there, if one exists.
      have g : ∀ s, ∃ τ : ∀ i, Strat i (next s),
          (∀ i, c i s = k i) → ¬ ∃ h, Realises (next s) τ h := by
        intro s
        by_cases hs : ∀ i, c i s = k i
        · have hnv := hne s hs
          have : ¬ AllRealisable (next s) := fun ha =>
            hnv ((viable_iff_allRealisable (next s) (hn s)).mpr ha)
          simp only [AllRealisable, not_forall] at this
          obtain ⟨τ, hτ⟩ := this
          exact ⟨τ, fun _ => hτ⟩
        · exact ⟨fun i => (strat_nonempty i (next s) (hn s)).some, fun h => absurd h hs⟩
      choose τ hτ using g
      obtain ⟨⟨s, h⟩, hsk, hh⟩ := hall (fun i => (k i, fun s => τ s i))
      exact hτ s (fun i => hsk i) ⟨h, hh⟩

/-- Without nature, viability is IA everywhere: the converse of 14.THM2 holds. -/
theorem viable_iff_iaAll_of_noNature : ∀ t : DTree N, NoNature t → (Viable t ↔ IAAll t)
  | leaf, _ => ⟨fun _ => trivial, fun _ => trivial⟩
  | node S C c next, ⟨hinj, hn⟩ => by
      refine ⟨fun hv => ⟨fun k => ?_, fun s => ?_⟩, viable_of_iaAll _⟩
      · obtain ⟨s, hsk, _⟩ := hv k
        exact ⟨s, funext hsk⟩
      · obtain ⟨s', hs', hvs'⟩ := hv (fun i => c i s)
        have : s' = s := hinj (funext hs')
        subst this
        exact (viable_iff_iaAll_of_noNature (next s') (hn s')).mp hvs'

/-- With nature, the converse of 14.THM2 fails. Two agents choose a bit each; nature adds a third.
If nature says `true` the history enters a moment where the agents' cells are perfectly correlated
(IA fails). Every profile is still realised, because nature can take the other branch. -/
def natureRescue : DTree Bool :=
  node (Bool × Bool × Bool) (fun _ => Bool) (fun i s => cond i s.1 s.2.1)
    (fun s => cond s.2.2 (node Bool (fun _ => Bool) (fun _ s => s) (fun _ => leaf)) leaf)

theorem natureRescue_viable_not_iaAll :
    WellFormed natureRescue ∧ AllRealisable natureRescue ∧ ¬ IAAll natureRescue := by
  have hwf : WellFormed natureRescue := by
    refine ⟨fun _ => ⟨true⟩, fun s => ?_⟩
    rcases s with ⟨a, b, n⟩
    cases n
    · trivial
    · exact ⟨fun _ => ⟨true⟩, fun _ => trivial⟩
  have hv : Viable natureRescue := by
    intro k
    refine ⟨(k true, k false, false), fun i => ?_, trivial⟩
    cases i <;> rfl
  refine ⟨hwf, (viable_iff_allRealisable _ hwf).mp hv, ?_⟩
  rintro ⟨_, hn⟩
  have hb : IAAll (node Bool (fun _ => Bool) (fun _ s => s) (fun _ => (leaf : DTree Bool))) :=
    hn (true, true, true)
  obtain ⟨hs, _⟩ := hb
  obtain ⟨x, hx⟩ := hs (fun i => i)
  have h1 := congrFun hx true
  have h0 := congrFun hx false
  simp at h1 h0
  simp [h1] at h0

/-- 38.DEF1 (robust realisation): the profile's cells are jointly possible at every node it reaches,
and **every** successor nature may pick within them leads on to a robust realisation. -/
def RobustReal : (t : DTree N) → (∀ i, Strat i t) → Prop
  | leaf, _ => True
  | node _ _ c next, σ =>
      (∃ s, ∀ i, c i s = (σ i).1) ∧
        ∀ s, (∀ i, c i s = (σ i).1) → RobustReal (next s) (fun i => (σ i).2 s)

/-- Every profile is robustly realised: the agents can carry out any plan, whatever nature does. -/
def AllRobust (t : DTree N) : Prop := ∀ σ : ∀ i, Strat i t, RobustReal t σ

/-- 38.THM1(a): IA at every node gives robust realisation of every profile. -/
theorem allRobust_of_iaAll : ∀ t : DTree N, IAAll t → AllRobust t
  | leaf, _ => fun _ => trivial
  | node S C c next, ⟨hs, hn⟩ => by
      intro σ
      obtain ⟨s, hsk⟩ := hs (fun i => (σ i).1)
      exact ⟨⟨s, fun i => congrFun hsk i⟩,
        fun s' _ => allRobust_of_iaAll (next s') (hn s') (fun i => (σ i).2 s')⟩

/-- 38.THM1(b): in well-formed trees, robust realisation of every profile requires IA at every node.
So `AllRobust ↔ IAAll`, with or without nature (32.OPEN2 answered). -/
theorem iaAll_of_allRobust : ∀ t : DTree N, WellFormed t → AllRobust t → IAAll t
  | leaf, _, _ => trivial
  | node S C c next, ⟨hC, hn⟩, hall => by
      classical
      have dflt : ∀ i s, Strat i (next s) := fun i s => (strat_nonempty i (next s) (hn s)).some
      refine ⟨fun k => ?_, fun s => ?_⟩
      · obtain ⟨⟨s, hsk⟩, _⟩ := hall (fun i => (k i, dflt i))
        exact ⟨s, funext hsk⟩
      · refine iaAll_of_allRobust (next s) (hn s) (fun τ => ?_)
        have h := (hall (fun i => (c i s, Function.update (dflt i) s (τ i)))).2 s (fun _ => rfl)
        simpa using h

theorem allRobust_iff_iaAll (t : DTree N) (hw : WellFormed t) : AllRobust t ↔ IAAll t :=
  ⟨iaAll_of_allRobust t hw, allRobust_of_iaAll t⟩

/-- In `natureRescue`, every profile is realised by some history, but not robustly. -/
theorem natureRescue_not_robust : ¬ AllRobust natureRescue := fun h =>
  natureRescue_viable_not_iaAll.2.2 (iaAll_of_allRobust _ natureRescue_viable_not_iaAll.1 h)

end DTree

end Agree
