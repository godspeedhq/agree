/-
Agree.Outcome — stage 37: selection, facilitation and execution at one moment (26.DEF1 re-examined).

Modelling choice. One moment; party i has cells `Fin 3`, the others' joint cell is `κ`, there is no
nature, so the outcome is a function `o` of the cells. `A` is the agreement set (which outcomes fit).
All three roles are evaluated at the actual cells, with the others' cells held fixed (14.DEF8).

* Execution (26.DEF1): i is a but-for source of the outcome: some other cell of i gives a different
  outcome. Note: 26.DEF1's "act-determination (selection)" as worded is this same condition.
* Selection (repaired, 37.DEF1): some other cell of i gives a different outcome, both outcomes fitting.
* Facilitation (26.DEF1): some other cell of i changes whether the outcome fits.
-/
import Mathlib.Tactic

namespace Agree
namespace Outcome

variable {κ X : Type*}

/-- Execution: some alternative cell of i changes the outcome. -/
abbrev Exec (o : Fin 3 → κ → X) (k : Fin 3) (c : κ) : Prop := ∃ k', o k' c ≠ o k c

/-- Selection among agreed outcomes. -/
abbrev Sel (A : X → Bool) (o : Fin 3 → κ → X) (k : Fin 3) (c : κ) : Prop :=
  ∃ k', o k' c ≠ o k c ∧ A (o k' c) = true ∧ A (o k c) = true

/-- Facilitation: some alternative cell of i changes whether the outcome fits. -/
abbrev Fac (A : X → Bool) (o : Fin 3 → κ → X) (k : Fin 3) (c : κ) : Prop :=
  ∃ k', A (o k' c) ≠ A (o k c)

/-- 37.THM1(a): selection implies execution. -/
theorem sel_exec {A : X → Bool} {o : Fin 3 → κ → X} {k : Fin 3} {c : κ} :
    Sel A o k c → Exec o k c :=
  fun ⟨k', h, _⟩ => ⟨k', h⟩

/-- 37.THM1(b): facilitation implies execution. -/
theorem fac_exec {A : X → Bool} {o : Fin 3 → κ → X} {k : Fin 3} {c : κ} :
    Fac A o k c → Exec o k c :=
  fun ⟨k', h⟩ => ⟨k', fun e => h (congrArg A e)⟩

/-- 37.THM1(c): the five combinations allowed by (a) and (b) all occur. Outcomes are `Fin 3`; the
actual cell of i is `0`; the others have a single cell. -/
theorem five_combinations :
    -- none
    (¬ Exec (fun _ (_ : Unit) => (0 : Fin 3)) 0 () ∧
      ¬ Sel (fun x => decide (x = 0)) (fun _ (_ : Unit) => (0 : Fin 3)) 0 () ∧
      ¬ Fac (fun x => decide (x = 0)) (fun _ (_ : Unit) => (0 : Fin 3)) 0 ()) ∧
    -- execution only: the alternatives differ, all outside the agreement set
    (Exec (fun k (_ : Unit) => if k = 0 then (1 : Fin 3) else 2) 0 () ∧
      ¬ Sel (fun x => decide (x = 0)) (fun k (_ : Unit) => if k = 0 then (1 : Fin 3) else 2) 0 () ∧
      ¬ Fac (fun x => decide (x = 0)) (fun k (_ : Unit) => if k = 0 then (1 : Fin 3) else 2) 0 ()) ∧
    -- selection and execution, no facilitation
    (Sel (fun x => decide (x ≠ 2)) (fun k (_ : Unit) => if k = 0 then (0 : Fin 3) else 1) 0 () ∧
      ¬ Fac (fun x => decide (x ≠ 2)) (fun k (_ : Unit) => if k = 0 then (0 : Fin 3) else 1) 0 ()) ∧
    -- facilitation and execution, no selection
    (Fac (fun x => decide (x = 0)) (fun k (_ : Unit) => if k = 0 then (0 : Fin 3) else 1) 0 () ∧
      ¬ Sel (fun x => decide (x = 0)) (fun k (_ : Unit) => if k = 0 then (0 : Fin 3) else 1) 0 ()) ∧
    -- all three
    (Sel (fun x => decide (x ≠ 2)) (fun k (_ : Unit) => k) 0 () ∧
      Fac (fun x => decide (x ≠ 2)) (fun k (_ : Unit) => k) 0 ()) := by
  decide

/-- 37.THM2: when the actual outcome fits, execution is exactly selection or facilitation. So a
party who brings about an agreed outcome, and could have done otherwise, either chose among agreed
outcomes or made the difference between fitting and not. -/
theorem exec_iff_of_fits {A : X → Bool} {o : Fin 3 → κ → X} {k : Fin 3} {c : κ}
    (hfit : A (o k c) = true) : Exec o k c ↔ Sel A o k c ∨ Fac A o k c := by
  constructor
  · rintro ⟨k', hk'⟩
    by_cases h : A (o k' c) = true
    · exact Or.inl ⟨k', hk', h, hfit⟩
    · exact Or.inr ⟨k', by rw [hfit]; exact h⟩
  · rintro (h | h)
    · exact sel_exec h
    · exact fac_exec h

end Outcome
end Agree
