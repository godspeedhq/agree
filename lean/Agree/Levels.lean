/-
Agree.Levels — stage 54: 11.DEF1's levels of joint agreement (and 06's covenant), as data.

Commitments, dispositions to help, regard and wills about the relationship are not derived from the
tree in this log; they are data (primitives of the normative extension, 18, 25). So the Lean model
can check only what the definitions link and what they leave free. Two parties `A`, `B`.
* K1: the actual outcome is in both wills.
* K2: K1 and cross-responsiveness both ways (J3′; J2, J4, J5 hold trivially here: full information,
  no sanctions, no outside agents).
* K3a/K3b: both committed (to the agreed set / to own part). Rel₂ (06's covenant) is K3 with the
  reliance it secures; here it is K3b.
* K4a: both disposed to help the other perform its part.
* K4b: both give positive weight to the other's good.
* K5: both will the relationship to continue.
-/
import Mathlib.Tactic

namespace Agree
namespace Levels

structure Pair where
  LA : Bool × Bool → Bool
  LB : Bool × Bool → Bool
  x : Bool × Bool
  respA : Bool
  respB : Bool
  intended : Bool
  willA : Bool
  willB : Bool
  partA : Bool
  partB : Bool
  helpA : Bool
  helpB : Bool
  regA : ℕ
  regB : ℕ
  relA : Bool
  relB : Bool

variable (P : Pair)

def K1 : Prop := P.LA P.x = true ∧ P.LB P.x = true
/-- A joint activity is at least intended (11.THM1: K4a refers to "the others' parts"). -/
def Intended : Prop := P.intended = true
def K2 : Prop := K1 P ∧ P.respA = true ∧ P.respB = true ∧ Intended P
def K3a : Prop := P.willA = true ∧ P.willB = true
def K3b : Prop := P.partA = true ∧ P.partB = true
def K4a : Prop := P.helpA = true ∧ P.helpB = true ∧ Intended P
def K4b : Prop := 0 < P.regA ∧ 0 < P.regB
def K5 : Prop := P.relA = true ∧ P.relB = true

instance : Decidable (K1 P) := by unfold K1; infer_instance
instance : Decidable (Intended P) := by unfold Intended; infer_instance
instance : Decidable (K2 P) := by unfold K2 Intended; infer_instance
instance : Decidable (K3a P) := by unfold K3a; infer_instance
instance : Decidable (K3b P) := by unfold K3b; infer_instance
instance : Decidable (K4a P) := by unfold K4a Intended; infer_instance
instance : Decidable (K4b P) := by unfold K4b; infer_instance
instance : Decidable (K5 P) := by unfold K5; infer_instance

/-- 11.THM1: K2 ⇒ K1. -/
theorem k2_k1 : K2 P → K1 P := fun h => h.1

/-- 11.THM1, second clause: K4a and K2 each presuppose an intended joint activity. -/
theorem k4a_intended : K4a P → Intended P := fun h => h.2.2
theorem k2_intended : K2 P → Intended P := fun h => h.2.2.2

/-- 54.THM1: one-sided regard is not K4b (11.CEX1's "helping a stranger" row needs mutual regard). -/
theorem one_sided_regard (h : P.regB = 0) : ¬ K4b P := fun hk => by have := hk.2; omega

/-- A model with a switch for each level. -/
def model (k1 k2 n a b h r l : Bool) : Pair where
  LA _ := k1 || k2
  LB _ := k1 || k2
  x := (true, true)
  respA := k2
  respB := k2
  intended := n
  willA := a
  willB := a
  partA := b
  partB := b
  helpA := h
  helpB := h
  regA := if r then 1 else 0
  regB := if r then 1 else 0
  relA := l
  relB := l

/-- 54.THM2 (11.CEX1 rebuilt; revised in 56): every combination of the levels and "a joint activity
is intended" that respects K2 ⇒ K1, K2 ⇒ intended and K4a ⇒ intended occurs. -/
theorem all_combinations :
    ∀ k1 k2 n a b h r l : Bool, (k2 = true → k1 = true) → (k2 = true → n = true) →
      (h = true → n = true) →
      (K1 (model k1 k2 n a b h r l) ↔ k1 = true) ∧ (K2 (model k1 k2 n a b h r l) ↔ k2 = true) ∧
      (Intended (model k1 k2 n a b h r l) ↔ n = true) ∧
      (K3a (model k1 k2 n a b h r l) ↔ a = true) ∧ (K3b (model k1 k2 n a b h r l) ↔ b = true) ∧
      (K4a (model k1 k2 n a b h r l) ↔ h = true) ∧ (K4b (model k1 k2 n a b h r l) ↔ r = true) ∧
      (K5 (model k1 k2 n a b h r l) ↔ l = true) := by
  decide

end Levels
end Agree
