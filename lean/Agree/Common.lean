/-
Agree.Common — stage 33: common knowledge, transparency and interdependent intentions.

Informal sources: notes/33 (33.DEF1–DEF3, 33.THM1–THM5), answering 31.OPEN1.
Modelling choice: knowledge as partitions (`Knows` from `Agree.Knowledge`, S5). Common knowledge
is the iterate account: everyone knows, everyone knows that everyone knows, and so on.
-/
import Agree.Knowledge
import Mathlib.Tactic

namespace Agree
namespace Common

variable {Ω ι D : Type*} {C : ι → Type*}

/-- The event "the agent with information `π` knows `φ`". -/
def K (π : Ω → D) (φ : Set Ω) : Set Ω := {ω | Knows π φ ω}

theorem K_subset (π : Ω → D) (φ : Set Ω) : K π φ ⊆ φ := fun _ h => knows_true h

theorem K_mono (π : Ω → D) {φ ψ : Set Ω} (h : φ ⊆ ψ) : K π φ ⊆ K π ψ :=
  fun _ hω ω' e => h (hω ω' e)

/-- Positive introspection. -/
theorem K_K (π : Ω → D) (φ : Set Ω) : K π φ ⊆ K π (K π φ) :=
  fun _ hω _ e _ e' => hω _ (e'.trans e)

/-- "Everyone knows `φ`." -/
def E (π : ∀ i, Ω → C i) (φ : Set Ω) : Set Ω := {ω | ∀ i, Knows (π i) φ ω}

theorem E_mono (π : ∀ i, Ω → C i) {φ ψ : Set Ω} (h : φ ⊆ ψ) : E π φ ⊆ E π ψ :=
  fun _ hω i => K_mono (π i) h (hω i)

theorem E_subset [Nonempty ι] (π : ∀ i, Ω → C i) (φ : Set Ω) : E π φ ⊆ φ :=
  fun _ hω => knows_true (hω (Classical.arbitrary ι))

/-- The levels `E φ`, `E (E φ)`, … -/
def Eit (π : ∀ i, Ω → C i) (φ : Set Ω) : ℕ → Set Ω
  | 0 => E π φ
  | n + 1 => E π (Eit π φ n)

/-- Common knowledge: every level holds. -/
def CK (π : ∀ i, Ω → C i) (φ : Set Ω) : Set Ω := {ω | ∀ n, ω ∈ Eit π φ n}

theorem eit_mono (π : ∀ i, Ω → C i) {φ ψ : Set Ω} (h : φ ⊆ ψ) : ∀ n, Eit π φ n ⊆ Eit π ψ n
  | 0 => E_mono π h
  | n + 1 => E_mono π (eit_mono π h n)

theorem ck_mono (π : ∀ i, Ω → C i) {φ ψ : Set Ω} (h : φ ⊆ ψ) : CK π φ ⊆ CK π ψ :=
  fun _ hω n => eit_mono π h n (hω n)

theorem ck_subset [Nonempty ι] (π : ∀ i, Ω → C i) (φ : Set Ω) : CK π φ ⊆ φ :=
  fun _ hω => E_subset π φ (hω 0)

/-- Common knowledge is itself known to everyone (it is public). -/
theorem ck_public (π : ∀ i, Ω → C i) (φ : Set Ω) : CK π φ ⊆ E π (CK π φ) :=
  fun _ hω i ω' e n => (hω (n + 1)) i ω' e

theorem eit_of_transparent (π : ∀ i, Ω → C i) {J : Set Ω} (hJ : J ⊆ E π J) : ∀ n, J ⊆ Eit π J n
  | 0 => hJ
  | n + 1 => hJ.trans (E_mono π (eit_of_transparent π hJ n))

/-- 33.THM1 (transparency is common knowledge). "Whenever `J` holds, everyone knows it holds" is
equivalent to "whenever `J` holds, it is common knowledge". A condition that looks like first-order
awareness, applied to the agreement itself, already gives every level. -/
theorem transparent_iff_ck (π : ∀ i, Ω → C i) (J : Set Ω) : J ⊆ E π J ↔ J ⊆ CK π J :=
  ⟨fun hJ _ hω n => eit_of_transparent π hJ n hω, fun h _ hω => h hω 0⟩

/-- 33.THM2 (the largest transparent part of a condition is its common knowledge). With at least
one agent: `CK G` lies in `G`, is transparent, and contains every transparent event inside `G`. -/
theorem largest_transparent [Nonempty ι] (π : ∀ i, Ω → C i) (G : Set Ω) :
    CK π G ⊆ G ∧ CK π G ⊆ E π (CK π G) ∧ ∀ J ⊆ G, J ⊆ E π J → J ⊆ CK π G :=
  ⟨ck_subset π G, ck_public π G, fun J hJG hJ =>
    ((transparent_iff_ck π J).mp hJ).trans (ck_mono π hJG)⟩

/-- 33.THM1 boundary: with no agents, "everyone knows" holds of everything, so common knowledge of
a false condition holds (cf. 31.THM1). -/
theorem ck_no_agents {C' : Empty → Type*} (π : ∀ i : Empty, Ω → C' i) (φ : Set Ω) :
    CK π φ = Set.univ := by
  ext ω
  refine ⟨fun _ => trivial, fun _ n => ?_⟩
  cases n <;> exact fun i => i.elim

/-! ### Interdependent intentions -/

/-- 33.DEF2 (interdependent conditional intentions). `I i` is where `i` is disposed to intend;
`X i` is where `i` actually intends. Each intends exactly when disposed to and knowing that every
other party intends. -/
def Interdependent (π : ∀ i, Ω → C i) (I X : ι → Set Ω) : Prop :=
  ∀ i, X i = I i ∩ {ω | ∀ j, j ≠ i → Knows (π i) (X j) ω}

/-- 33.THM3(a) (interdependence forces coincidence): all parties intend at exactly the same states.
Needs only factivity. -/
theorem interdependent_coincide {π : ∀ i, Ω → C i} {I X : ι → Set Ω}
    (h : Interdependent π I X) (i j : ι) : X i = X j := by
  have sub : ∀ i j, X i ⊆ X j := by
    intro i j ω hω
    by_cases hji : j = i
    · subst hji; exact hω
    · rw [h i] at hω
      exact knows_true (hω.2 j hji)
  exact Set.Subset.antisymm (sub i j) (sub j i)

/-- 33.THM3(b) (the solutions are the public events inside the dispositions). Provided every party
has a partner, a common intention event `J` solves the interdependence equations iff `J` lies
inside every disposition and is transparent. -/
theorem interdependent_iff_public (hn : ∀ i : ι, ∃ j, j ≠ i) (π : ∀ i, Ω → C i) (I : ι → Set Ω)
    (J : Set Ω) :
    Interdependent π I (fun _ => J) ↔ (J ⊆ ⋂ i, I i) ∧ J ⊆ E π J := by
  constructor
  · intro h
    refine ⟨fun ω hω => Set.mem_iInter.mpr fun i => ((Set.ext_iff.mp (h i) ω).mp hω).1,
      fun ω hω i => ?_⟩
    obtain ⟨j, hj⟩ := hn i
    exact ((Set.ext_iff.mp (h i) ω).mp hω).2 j hj
  · rintro ⟨hI, hE⟩ i
    ext ω
    constructor
    · intro hω
      exact ⟨Set.mem_iInter.mp (hI hω) i, fun _ _ => hE hω i⟩
    · rintro ⟨-, hk⟩
      obtain ⟨j, hj⟩ := hn i
      exact knows_true (hk j hj)

/-- 33.THM3(c): wherever anyone intends interdependently, everyone's disposition to intend is
common knowledge. No separate common-knowledge clause is needed. -/
theorem interdependent_gives_ck (hn : ∀ i : ι, ∃ j, j ≠ i) {π : ∀ i, Ω → C i} {I X : ι → Set Ω}
    (h : Interdependent π I X) (i : ι) : X i ⊆ CK π (⋂ i, I i) := by
  have hX : X = fun _ => X i := funext fun j => interdependent_coincide h j i
  rw [hX] at h
  obtain ⟨hI, hE⟩ := (interdependent_iff_public hn π I (X i)).mp h
  exact ((transparent_iff_ck π _).mp hE).trans (ck_mono π hI)

/-- 33.THM4 (Velleman's worry, made exact): the equations have a least and a greatest solution.
Nobody intending is always a solution; common knowledge of the dispositions is the greatest. -/
theorem interdependent_extremes [Nonempty ι] (hn : ∀ i : ι, ∃ j, j ≠ i) (π : ∀ i, Ω → C i)
    (I : ι → Set Ω) :
    Interdependent π I (fun _ => ∅) ∧ Interdependent π I (fun _ => CK π (⋂ i, I i)) :=
  ⟨(interdependent_iff_public hn π I ∅).mpr ⟨Set.empty_subset _, Set.empty_subset _⟩,
   (interdependent_iff_public hn π I _).mpr ⟨ck_subset π _, ck_public π _⟩⟩

/-- 33.THM5 (one-way conditioning needs no common knowledge, not even mutual knowledge). Three
states. Party 1 intends at states 0 and 1 and cannot tell them apart; party 2 sees the state and
intends at 0, conditional on knowing that 1 intends. At state 0 both intend, and party 1 does not
know that both do. -/
theorem oneway_without_mutual_knowledge :
    let π₁ : Fin 3 → Bool := fun ω => decide (ω = 2)
    let X₁ : Set (Fin 3) := {0, 1}
    let X₂ : Set (Fin 3) := {0} ∩ K id X₁
    (0 : Fin 3) ∈ X₁ ∩ X₂ ∧ ¬ Knows π₁ (X₁ ∩ X₂) 0 := by
  intro π₁ X₁ X₂
  constructor
  · refine ⟨by simp [X₁], rfl, ?_⟩
    intro ω' h
    simp only [id] at h
    simp [X₁, h]
  · intro h
    have := h 1 (by decide)
    exact absurd this.2.1 (by decide)

/-! ### Conditioning graphs (stage 36) -/

/-- 36.DEF1: interdependence along a graph. `G i j` says that `i` conditions on `j`: `i` intends
exactly when disposed to and knowing that each `j` with `G i j` intends. `Interdependent` is the
complete graph without loops; one-way conditioning (33.THM5) is a single edge. -/
def InterdependentG (G : ι → ι → Prop) (π : ∀ i, Ω → C i) (I X : ι → Set Ω) : Prop :=
  ∀ i, X i = I i ∩ {ω | ∀ j, G i j → Knows (π i) (X j) ω}

theorem graph_edge_subset {G : ι → ι → Prop} {π : ∀ i, Ω → C i} {I X : ι → Set Ω}
    (h : InterdependentG G π I X) {i j : ι} (hij : G i j) : X i ⊆ X j := by
  intro ω hω
  rw [h i] at hω
  exact knows_true (hω.2 j hij)

/-- 36.THM1(a): whoever intends, everyone it reaches by conditioning also intends. -/
theorem graph_reach_subset {G : ι → ι → Prop} {π : ∀ i, Ω → C i} {I X : ι → Set Ω}
    (h : InterdependentG G π I X) {i j : ι} (hr : Relation.ReflTransGen G i j) : X i ⊆ X j := by
  induction hr with
  | refl => exact subset_rfl
  | tail _ hbc ih => exact ih.trans (graph_edge_subset h hbc)

/-- 36.THM1(b): if every party can reach every other by conditioning (strongly connected) and every
party conditions on someone, the intentions coincide, are common knowledge wherever they hold, and
carry common knowledge of all dispositions. -/
theorem graph_strongly_connected_ck {G : ι → ι → Prop} {π : ∀ i, Ω → C i} {I X : ι → Set Ω}
    (h : InterdependentG G π I X) (hsc : ∀ i j, Relation.ReflTransGen G i j)
    (hout : ∀ i, ∃ j, G i j) (i : ι) :
    (∀ j, X j = X i) ∧ X i ⊆ CK π (X i) ∧ X i ⊆ CK π (⋂ k, I k) := by
  have heq : ∀ j, X j = X i := fun j =>
    Set.Subset.antisymm (graph_reach_subset h (hsc j i)) (graph_reach_subset h (hsc i j))
  have htr : X i ⊆ E π (X i) := by
    intro ω hω k
    obtain ⟨j, hkj⟩ := hout k
    have hωk : ω ∈ X k := (heq k).symm ▸ hω
    rw [h k] at hωk
    have := hωk.2 j hkj
    rwa [heq j] at this
  have hck := (transparent_iff_ck π (X i)).mp htr
  refine ⟨heq, hck, hck.trans (ck_mono π fun ω hω => Set.mem_iInter.mpr fun k => ?_)⟩
  have hωk : ω ∈ X k := (heq k).symm ▸ hω
  rw [h k] at hωk
  exact hωk.1

/-! ### Nested information (stage 39) -/

/-- 39.THM2: if party `b`'s information is the coarsest (every party can tell apart at least what
`b` can), then whatever `b` knows is common knowledge. -/
theorem coarsest_knowledge_common (π : ∀ i, Ω → C i) (b : ι)
    (hcoarse : ∀ j ω ω', π j ω' = π j ω → π b ω' = π b ω) (φ : Set Ω) :
    K (π b) φ ⊆ CK π φ := by
  have htr : K (π b) φ ⊆ E π (K (π b) φ) := by
    intro ω hω j ω' e ω'' e''
    exact hω ω'' (e''.trans (hcoarse j ω ω' e))
  exact ((transparent_iff_ck π _).mp htr).trans (ck_mono π (K_subset (π b) φ))

/-- 39.COR1: with equal information, "each knows φ" is common knowledge of φ. -/
theorem equal_information_common [Nonempty ι] (π : ∀ i, Ω → C i)
    (heq : ∀ i j ω ω', π i ω' = π i ω → π j ω' = π j ω) (φ : Set Ω) :
    E π φ ⊆ CK π φ := by
  intro ω hω
  obtain ⟨b⟩ := ‹Nonempty ι›
  exact coarsest_knowledge_common π b (fun j => heq j b) φ (hω b)

/-- 39.CEX1: with non-nested information, both know φ and φ is not common knowledge. States 0, 1,
2; φ = "not 2". Party A cannot tell 0 from 1; party B cannot tell 1 from 2. At 0 both know φ, but A
does not know that B knows φ. -/
theorem nonnested_no_ck :
    let π : ∀ _ : Bool, Fin 3 → Bool := fun i ω => if i then decide (ω = 2) else decide (ω = 0)
    let φ : Set (Fin 3) := {ω | ω ≠ 2}
    (0 : Fin 3) ∈ E (C := fun _ => Bool) π φ ∧ (0 : Fin 3) ∉ CK (C := fun _ => Bool) π φ := by
  intro π φ
  constructor
  · intro i ω' e
    cases i <;> revert ω' <;> decide
  · intro h
    have h1 : (0 : Fin 3) ∈ E (C := fun _ => Bool) π (E (C := fun _ => Bool) π φ) := h 1
    have hB : (1 : Fin 3) ∈ E (C := fun _ => Bool) π φ := h1 true 1 (by decide)
    exact absurd (hB false 2 (by decide)) (by decide)

end Common
end Agree
