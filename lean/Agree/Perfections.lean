/-
Agree.Perfections — stage 52: 06.DEF7's perfections, 06.ASM1 (R) and 06.THM8, built (06.CEX2).

Two agents A, B. Scenarios `Ω = Bool` with a uniform prior; acts `X = Bool`. Each agent has
information (a map from scenarios: equal values = cannot tell apart), an evaluation
`u : Ω → X → ℚ`, and a policy `x : Ω → X`.
* P-Act: the same act in every scenario.
* P-Know: the same partition of scenarios.
* P-Pref: `u_A = a·u_B + c` with `a > 0`.
* R: each policy picks, in each cell, the act with the larger total evaluation over the cell
  (uniform prior), ties going to `false` (shared tie-break).
-/
import Mathlib.Tactic

namespace Agree
namespace Perfections

structure Agent where
  π : Bool → Bool
  u : Bool → Bool → ℚ
  x : Bool → Bool

/-- Total evaluation of act `a` over the agent's cell at `ω`. -/
def total (π : Bool → Bool) (u : Bool → Bool → ℚ) (ω a : Bool) : ℚ :=
  (if π false = π ω then u false a else 0) + (if π true = π ω then u true a else 0)

/-- The rational choice (06.ASM1). -/
def rational (π : Bool → Bool) (u : Bool → Bool → ℚ) (ω : Bool) : Bool :=
  decide (total π u ω false < total π u ω true)

def PAct (A B : Agent) : Prop := ∀ ω, A.x ω = B.x ω
def PKnow (A B : Agent) : Prop := ∀ ω ω', (A.π ω = A.π ω' ↔ B.π ω = B.π ω')
def PPref (A B : Agent) : Prop := ∃ a c : ℚ, 0 < a ∧ ∀ ω y, A.u ω y = a * B.u ω y + c
def R (A B : Agent) : Prop := (∀ ω, A.x ω = rational A.π A.u ω) ∧ (∀ ω, B.x ω = rational B.π B.u ω)

/-- 06.THM8 (machine-checked): P-Pref ∧ P-Know ∧ R ⇒ P-Act. -/
theorem thm8 (A B : Agent) (hp : PPref A B) (hk : PKnow A B) (hr : R A B) : PAct A B := by
  obtain ⟨a, c, ha, hu⟩ := hp
  intro ω
  rw [hr.1, hr.2]
  unfold rational total
  have e : ∀ ω', (A.π ω' = A.π ω ↔ B.π ω' = B.π ω) := fun ω' => hk ω' ω
  have hA : ∀ y, (if A.π false = A.π ω then A.u false y else 0) +
      (if A.π true = A.π ω then A.u true y else 0) =
      a * ((if B.π false = B.π ω then B.u false y else 0) +
        (if B.π true = B.π ω then B.u true y else 0)) +
      c * ((if B.π false = B.π ω then 1 else 0) + (if B.π true = B.π ω then 1 else 0)) := by
    intro y
    by_cases h0 : B.π false = B.π ω <;> by_cases h1 : B.π true = B.π ω <;>
      simp [h0, h1, (e false).mpr, (e true).mpr, hu, (e false).not.mpr, (e true).not.mpr] <;> ring
  rw [hA, hA]
  congr 1
  apply propext
  constructor <;> intro h <;> nlinarith

/-! ### Models: every combination allowed by THM8 occurs under R; the excluded one without R. -/

def full : Bool → Bool := id
def none : Bool → Bool := fun _ => false

def mk (π : Bool → Bool) (u : Bool → Bool → ℚ) : Agent := ⟨π, u, rational π u⟩

/-- Evaluations used below. -/
def uYes : Bool → Bool → ℚ := fun _ y => if y then 1 else 0
def uYes' : Bool → Bool → ℚ := fun ω y => if y then (if ω then 1 else 2) else 0
def uNo : Bool → Bool → ℚ := fun _ y => if y then 0 else 1
def uMatch : Bool → Bool → ℚ := fun ω y => if y = ω then 1 else 0
def uMiss : Bool → Bool → ℚ := fun ω y => if y = ω then 0 else 1

theorem rA (π u) : (mk π u).x = rational π u := rfl

/-- 52.THM1 (06.CEX2 rebuilt): under R, seven of the eight combinations of (P-Act, P-Know, P-Pref)
occur; the eighth (Act ✘, Know ✔, Pref ✔) is excluded by THM8 and occurs without R (M3). -/
theorem models :
    -- ✔✔✔
    (PAct (mk full uYes) (mk full uYes) ∧ PKnow (mk full uYes) (mk full uYes) ∧
      PPref (mk full uYes) (mk full uYes)) ∧
    -- M1: ✔✔✘
    (PAct (mk full uYes) (mk full uYes') ∧ PKnow (mk full uYes) (mk full uYes') ∧
      ¬ PPref (mk full uYes) (mk full uYes')) ∧
    -- M2: ✔✘✔
    (PAct (mk full uYes) (mk none uYes) ∧ ¬ PKnow (mk full uYes) (mk none uYes) ∧
      PPref (mk full uYes) (mk none uYes)) ∧
    -- ✔✘✘
    (PAct (mk full uYes) (mk none uYes') ∧ ¬ PKnow (mk full uYes) (mk none uYes') ∧
      ¬ PPref (mk full uYes) (mk none uYes')) ∧
    -- M4: ✘✔✘
    (¬ PAct (mk full uYes) (mk full uNo) ∧ PKnow (mk full uYes) (mk full uNo) ∧
      ¬ PPref (mk full uYes) (mk full uNo)) ∧
    -- M5: ✘✘✔
    (¬ PAct (mk full uMatch) (mk none uMatch) ∧ ¬ PKnow (mk full uMatch) (mk none uMatch) ∧
      PPref (mk full uMatch) (mk none uMatch)) ∧
    -- ✘✘✘
    (¬ PAct (mk full uMatch) (mk none uMiss) ∧ ¬ PKnow (mk full uMatch) (mk none uMiss) ∧
      ¬ PPref (mk full uMatch) (mk none uMiss)) := by
  have p1 : ∀ u, PPref (mk full u) (mk full u) := fun u => ⟨1, 0, one_pos, fun _ _ => by simp⟩
  have p1' : ∀ u π π', PPref (mk π u) (mk π' u) := fun u _ _ => ⟨1, 0, one_pos, fun _ _ => by simp [mk]⟩
  have nk : ¬ PKnow (mk full uYes) (mk none uYes) := fun h => by
    have := (h false true).mpr rfl; simp [mk, full] at this
  refine ⟨⟨fun _ => rfl, fun _ _ => Iff.rfl, p1 _⟩, ⟨?_, fun _ _ => Iff.rfl, ?_⟩,
    ⟨?_, nk, p1' _ _ _⟩, ⟨?_, ?_, ?_⟩, ⟨?_, fun _ _ => Iff.rfl, ?_⟩, ⟨?_, ?_, p1' _ _ _⟩,
    ⟨?_, ?_, ?_⟩⟩
  all_goals first
    | (intro ω; cases ω <;> simp [mk, rational, total, full, none, uYes, uYes', uNo, uMatch, uMiss] <;>
        norm_num)
    | (intro h; have := h true
       norm_num [mk, rational, total, full, none, uYes, uYes', uNo, uMatch, uMiss] at this)
    | (rintro ⟨a, c, ha, hu⟩
       have h1 := hu true true; have h2 := hu false true; have h3 := hu true false
       have h4 := hu false false
       simp [mk, uYes, uYes', uNo, uMatch, uMiss] at h1 h2 h3 h4
       linarith)
    | (intro h; have := (h false true).mpr rfl; simp [mk, full, none] at this)
    | skip

/-- M3 (R violated): same information and evaluation, but B follows a third party and always
picks `false`. P-Know and P-Pref hold, P-Act fails, and R fails for B. -/
theorem m3 :
    let A := mk full uYes
    let B : Agent := ⟨full, uYes, fun _ => false⟩
    ¬ PAct A B ∧ PKnow A B ∧ PPref A B ∧ ¬ R A B := by
  intro A B
  refine ⟨fun h => ?_, fun _ _ => Iff.rfl, ⟨1, 0, one_pos, fun _ _ => by simp [A, B, mk]⟩,
    fun h => ?_⟩
  · have := h true; simp [A, B, mk, rational, total, full, uYes] at this
  · have := h.2 true; simp [B, rational, total, full, uYes] at this

/-! ### 06.CEX1: three notions of legitimacy (G scope, C commitments, W welfare) -/

/-- Options `0`–`3`: `1` lies outside the granted scope, `2` breaks a commitment, `3` harms those
governed; `0` does none of these. -/
def scope : Finset (Fin 4) := {0, 2, 3}
def committed : Finset (Fin 4) := {0, 1, 3}
def harmful : Finset (Fin 4) := {3}

def G (L : Finset (Fin 4)) : Prop := L ⊆ scope
def C (L : Finset (Fin 4)) : Prop := L ⊆ committed
def W (L : Finset (Fin 4)) : Prop := Disjoint L harmful

instance (L : Finset (Fin 4)) : Decidable (G L) := by unfold G; infer_instance
instance (L : Finset (Fin 4)) : Decidable (C L) := by unfold C; infer_instance
instance (L : Finset (Fin 4)) : Decidable (W L) := by unfold W; infer_instance

/-- 52.THM2 (06.CEX1 completed, including W ⇏ G and W ⇏ C, 39 §6): every combination of G, C and W
holds for some will. -/
theorem legitimacy_independent :
    ∀ g c w : Bool, ∃ L : Finset (Fin 4), (G L ↔ g = true) ∧ (C L ↔ c = true) ∧ (W L ↔ w = true) := by
  decide

end Perfections
end Agree
