/-
Agree.Gluing — stage 28: local and collective agreement.

Informal sources: 28.DEF1–DEF3, 28.THM1–THM6; 17.CEX1, 18.THM1, 11.COR1.

Representation (a definition, not an axiom): a party set `N`, outcomes `X`, full joint outcomes
`N → X`. A relation "over S" (a sub-group's shared will, 17) is a set of full outcomes that only
looks at the coordinates in `S` (a *cylinder*). Then the join of relations is their intersection,
and the projection onto `S` is the cylinder of outcomes that agree on `S` with some member.
This is the standard cylinder representation of relational join and projection.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

namespace Agree

variable {N X : Type*}

/-- Two full outcomes agree on the parties in `S`. -/
def AgreeOn (S : Set N) (t u : N → X) : Prop := ∀ n ∈ S, t n = u n

/-- `W` only depends on the coordinates in `S`. -/
def Cyl (S : Set N) (W : Set (N → X)) : Prop := ∀ t u, AgreeOn S t u → t ∈ W → u ∈ W

/-- Projection onto `S`. -/
def proj (S : Set N) (Z : Set (N → X)) : Set (N → X) := {t | ∃ u ∈ Z, AgreeOn S t u}

/-- BFMY pairwise consistency for two relations: they admit exactly the same options on their
common parties. Here, the inclusion one way (used in 28.THM1). -/
def ConsistentInto (S T : Set N) (W V : Set (N → X)) : Prop :=
  proj (S ∩ T) W ⊆ proj (S ∩ T) V

/-- 28.THM1 (two relations; the base case of acyclic gluing). If every option of `W` on the shared
parties is also an option of `V`, then every option of `W` extends to a joint outcome acceptable to
both. No finiteness is needed. -/
theorem extends_of_consistent {S T : Set N} {W V : Set (N → X)} (hW : Cyl S W) (hV : Cyl T V)
    (h : ConsistentInto S T W V) : ∀ t ∈ W, ∃ u ∈ W ∩ V, AgreeOn S t u := by
  classical
  intro t ht
  obtain ⟨v, hv, htv⟩ := h ⟨t, ht, fun _ _ => rfl⟩
  -- splice: `t` on `S`, `v` elsewhere
  let u : N → X := fun n => if n ∈ S then t n else v n
  have hSu : AgreeOn S t u := fun n hn => by simp [u, hn]
  refine ⟨u, ⟨hW t u hSu ht, ?_⟩, hSu⟩
  apply hV v u _ hv
  intro n hn
  by_cases hnS : n ∈ S
  · simp only [u, hnS, if_true]
    exact (htv n ⟨hnS, hn⟩).symm
  · simp [u, hnS]

/-! ### 28.THM2 — the frustrated triangle (17.CEX1): pairwise consistent, no joint outcome -/

/-- Three parties `0, 1, 2`, binary choices. "0 and 1 do the same", "1 and 2 differ",
"0 and 2 do the same". -/
def wAB : Set (Fin 3 → Bool) := {t | t 0 = t 1}
def wBC : Set (Fin 3 → Bool) := {t | t 1 ≠ t 2}
def wAC : Set (Fin 3 → Bool) := {t | t 0 = t 2}

/-- Each relation allows every value for each single party (so all projections onto any common party
coincide: BFMY pairwise consistency). -/
theorem triangle_full_projections (n : Fin 3) (b : Bool) :
    (∃ t ∈ wAB, t n = b) ∧ (∃ t ∈ wBC, t n = b) ∧ (∃ t ∈ wAC, t n = b) := by
  refine ⟨⟨fun _ => b, by simp [wAB], rfl⟩, ?_, ⟨fun _ => b, by simp [wAC], rfl⟩⟩
  fin_cases n
  · exact ⟨![b, true, false], by simp [wBC], rfl⟩
  · exact ⟨![true, b, !b], by cases b <;> simp [wBC], rfl⟩
  · exact ⟨![true, !b, b], by cases b <;> simp [wBC], rfl⟩

theorem triangle_no_joint : wAB ∩ wBC ∩ wAC = ∅ := by
  ext t
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact (h2 : t 1 ≠ t 2) ((h1 : t 0 = t 1).symm.trans (h3 : t 0 = t 2))
  · intro h
    exact h.elim

/-! ### 28.THM3 — mere pairwise compatibility is not enough even on a path (acyclic)

Four parties on a path 0–1–2–3 (relations on {0,1}, {1,2}, {2,3}: an acyclic pattern). Every two
relations can be met together, yet all three cannot. So the BFMY theorem needs *consistency* (equal
projections), not just compatibility. -/

def p01 : Set (Fin 4 → Bool) := {t | t 1 = false}
def p12 : Set (Fin 4 → Bool) := {t | t 1 = t 2}
def p23 : Set (Fin 4 → Bool) := {t | t 2 = true}

theorem path_pairwise_compatible :
    (p01 ∩ p12).Nonempty ∧ (p12 ∩ p23).Nonempty ∧ (p01 ∩ p23).Nonempty :=
  ⟨⟨fun _ => false, by simp [p01, p12]⟩, ⟨fun _ => true, by simp [p12, p23]⟩,
   ⟨![false, false, true, false], by simp [p01, p23]⟩⟩

theorem path_no_joint : p01 ∩ p12 ∩ p23 = ∅ := by
  ext t
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact Bool.false_ne_true ((h1 : t 1 = false).symm.trans ((h2 : t 1 = t 2).trans h3))
  · intro h
    exact h.elim

/-! ### 28.THM4 — individual wills: collective agreement implies pairwise, not conversely -/

theorem pairwise_of_collective {ι Y : Type*} (L : ι → Set Y) (h : (⋂ i, L i).Nonempty) (i j : ι) :
    (L i ∩ L j).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, Set.mem_iInter.mp hx i, Set.mem_iInter.mp hx j⟩

/-- The hollow simplex (11.COR1): three wills meeting two at a time and not all together. -/
theorem hollow_simplex :
    let L : Fin 3 → Set (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    (∀ i j, (L i ∩ L j).Nonempty) ∧ (⋂ i, L i) = ∅ := by
  intro L
  refine ⟨?_, ?_⟩
  · intro i j
    refine ⟨(![![0, 1, 0], ![1, 1, 2], ![0, 2, 2]] : Fin 3 → Fin 3 → Fin 3) i j, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [L]
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    fin_cases x
    · exact ⟨1, by simp [L]⟩
    · exact ⟨2, by simp [L]⟩
    · exact ⟨0, by simp [L]⟩

/-! ### 28.THM5 — independent simultaneous choice succeeds iff the agreeable set is a product -/

/-- Each party may pick any value it sees in some agreeable joint outcome. -/
def options (J : Set (N → X)) (n : N) : Set X := {x | ∃ t ∈ J, t n = x}

/-- Uncoordinated choice is safe: every combination of individually available options is agreeable. -/
def SafeUncoordinated (J : Set (N → X)) : Prop := ∀ t : N → X, (∀ n, t n ∈ options J n) → t ∈ J

/-- Safety holds exactly when `J` is the product of its options (a "rectangle", 12.DEF3). -/
theorem safe_iff_product (J : Set (N → X)) :
    SafeUncoordinated J ↔ J = {t | ∀ n, t n ∈ options J n} := by
  constructor
  · intro h
    ext t
    exact ⟨fun ht n => ⟨t, ht, rfl⟩, h t⟩
  · intro h t ht
    rw [h]
    exact ht

/-- Example: "do the same" on two parties is agreeable but not safe without coordination. -/
theorem same_not_safe : ¬ SafeUncoordinated ({t | t 0 = t 1} : Set (Fin 2 → Bool)) := by
  intro h
  have := h ![true, false] (by
    intro n
    fin_cases n
    · exact ⟨fun _ => true, rfl, rfl⟩
    · exact ⟨fun _ => false, rfl, rfl⟩)
  simp at this

end Agree
