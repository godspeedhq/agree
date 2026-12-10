/-
Agree.Direction — stage 48: direction, rank, authority and leadership (09.CEX2, 10.DEF1), built.

Two parties `0, 1`. On one matter: a rank relation, an authority (commitment) relation, an
information relation (who shows whom: a direction relevant to agreement, 10.REV1), and a rule on
yes/no will profiles (each party accepts the proposal or not; the rule says whether it passes).
Authority is a commitment, not assumed honoured (honoured authority restricts the domain: 39.REV3).
Leadership is 09.DEF3: the only direct difference-maker under the rule, on the unrestricted domain.
-/
import Mathlib.Tactic

namespace Agree
namespace Direction

abbrev P := Fin 2

structure Str where
  rank : P → P → Bool
  auth : P → P → Bool
  info : P → P → Bool
  rule : (P → Bool) → Bool

variable (S : Str)

/-- Some relation runs one way only. -/
def OneWay (R : P → P → Bool) : Prop := ∃ i j, R i j = true ∧ R j i = false

def DM (i : P) : Prop := ∃ w w' : P → Bool, (∀ j, j ≠ i → w j = w' j) ∧ S.rule w ≠ S.rule w'

def Lead (i : P) : Prop := DM S i ∧ ∀ j, DM S j → j = i

instance (R : P → P → Bool) : Decidable (OneWay R) := by unfold OneWay; infer_instance
instance (i : P) : Decidable (DM S i) := by unfold DM; infer_instance
instance (i : P) : Decidable (Lead S i) := by unfold Lead; infer_instance

/-- 48.THM1 (10.CEX1's "leadership ⇒ direction"): with two parties, a leader makes the relation
"`a` leads and `b` is someone else" one-way. (One-way rank and one-sided authority are one-way
relations by definition, 10.THM1.) -/
theorem lead_oneWay {i : P} (h : Lead S i) :
    OneWay (fun a b => decide (Lead S a ∧ b ≠ a)) := by
  refine ⟨i, 1 - i, ?_, ?_⟩
  · have : (1 - i) ≠ i := by fin_cases i <;> decide
    simp [h, this]
  · have : ¬ Lead S (1 - i) := fun h' => by
      have := h.2 _ h'.1
      fin_cases i <;> simp_all
    simp [this]

/-- A model with each notion switched by its own parameter: `r` one-way rank, `a` one-sided
authority, `d` one-way information, `l` a leader (dictatorship of `0`; otherwise unanimity, under
which both make a difference). -/
def model (r a d l : Bool) : Str where
  rank i j := !r || decide (i ≤ j)
  auth i j := !a || decide (i ≤ j)
  info i j := !d || decide (i ≤ j)
  rule w := if l then w 0 else w 0 && w 1

/-- 48.THM2 (09.CEX2 rebuilt): one-way rank, one-sided authority, one-way information and
leadership occur in all 16 combinations, on one matter, between two parties. -/
theorem all_combinations :
    ∀ r a d l : Bool,
      (OneWay (model r a d l).rank ↔ r = true) ∧
      (OneWay (model r a d l).auth ↔ a = true) ∧
      (OneWay (model r a d l).info ↔ d = true) ∧
      ((∃ i, Lead (model r a d l) i) ↔ l = true) := by
  decide

end Direction
end Agree
