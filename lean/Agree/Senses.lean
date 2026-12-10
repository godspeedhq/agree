/-
Agree.Senses — stage 44: the five senses of possible misalignment (30.DEF1), indexed by level
(39.DEF2), in one one-moment model family.

Will level: logical (some admissible profile is misaligned) and epistemic (some profile the observer
cannot rule out is misaligned). Act level: agentive (some party has an available cell all of whose
available histories fail fit, 23.DEF4) and practical (some available history fails fit, J1).
Preference: some available nature branch gives the parties disjoint top sets.

Modelling choice: two parties `i`, `j`; outcomes `Bool`; a will is a predicate on outcomes; histories
through the moment are triples (nature, i's cell, j's cell) of bits, with availability flags. The
admissible and epistemically possible profiles are lists (so that every sense is decidable).
-/
import Mathlib.Tactic

namespace Agree
namespace Senses

abbrev Will := Bool → Bool
abbrev Prof := Will × Will

structure Model where
  adm : List Prof
  epi : List Prof
  Li : Will
  Lj : Will
  avN : Bool → Bool
  avI : Bool → Bool
  avJ : Bool → Bool
  out : Bool → Bool → Bool → Bool
  topI : Bool → Will
  topJ : Bool → Will

def Aligned (p : Prof) : Prop := ∃ x : Bool, p.1 x = true ∧ p.2 x = true

instance (p : Prof) : Decidable (Aligned p) := by unfold Aligned; infer_instance

variable (M : Model)

def Fits (n c d : Bool) : Prop := M.Li (M.out n c d) = true ∧ M.Lj (M.out n c d) = true
def Avail (n c d : Bool) : Prop := M.avN n = true ∧ M.avI c = true ∧ M.avJ d = true

/-- Will level. -/
def Logical : Prop := ∃ p ∈ M.adm, ¬ Aligned p
def Epistemic : Prop := ∃ p ∈ M.epi, ¬ Aligned p
/-- Act level. -/
def Practical : Prop := ∃ n c d, Avail M n c d ∧ ¬ Fits M n c d
def Agentive : Prop :=
  (∃ c, M.avI c = true ∧ ∀ n d, M.avN n = true → M.avJ d = true → ¬ Fits M n c d) ∨
  (∃ d, M.avJ d = true ∧ ∀ n c, M.avN n = true → M.avI c = true → ¬ Fits M n c d)
/-- Preference disagreement on some available branch. -/
def Preference : Prop := ∃ n, M.avN n = true ∧ ∀ x, ¬ (M.topI n x = true ∧ M.topJ n x = true)

instance : Decidable (Logical M) := by unfold Logical; infer_instance
instance : Decidable (Epistemic M) := by unfold Epistemic; infer_instance
instance : Decidable (Practical M) := by unfold Practical Avail Fits; infer_instance
instance : Decidable (Agentive M) := by unfold Agentive Fits; infer_instance
instance : Decidable (Preference M) := by unfold Preference; infer_instance

/-- 44.THM1(a): within the will level, epistemic ⇒ logical, when the observer only considers
admissible profiles (30.THM2's proviso). -/
theorem epistemic_logical (h : ∀ p ∈ M.epi, p ∈ M.adm) : Epistemic M → Logical M :=
  fun ⟨p, hp, hn⟩ => ⟨p, h p hp, hn⟩

/-- 44.THM1(b): within the act level, agentive ⇒ practical, when some history is available. -/
theorem agentive_practical (h : Avail M false false false) : Agentive M → Practical M := by
  rintro (⟨c, hc, hall⟩ | ⟨d, hd, hall⟩)
  · exact ⟨false, c, false, ⟨h.1, hc, h.2.2⟩, hall _ _ h.1 h.2.2⟩
  · exact ⟨false, false, d, ⟨h.1, h.2.1, hd⟩, hall _ _ h.1 h.2.1⟩

/-- Both accept only `true`. -/
def p₀ : Prof := (fun x => x, fun x => x)
/-- `i` accepts only `true`, `j` only `false`. -/
def pₘ : Prof := (fun x => x, fun x => !x)

/-- A model with each sense switched by its own parameter. The actual wills are `p₀`; fit means the
outcome is `true`. Nature's second branch is available iff `o && !a`, i's second cell iff `a`; both
lead to `false`. Party j's tops are disjoint from i's iff `r`. -/
def model (l e a o r : Bool) : Model where
  adm := p₀ :: (if l then [pₘ] else [])
  epi := p₀ :: (if e then [pₘ] else [])
  Li := p₀.1
  Lj := p₀.2
  avN n := !n || (o && !a)
  avI c := !c || a
  avJ d := !d
  out n c _ := !n && !c
  topI _ := fun x => x
  topJ _ := fun x => if r then !x else x

/-- 44.THM2 (30.THM2 rebuilt). Every combination of the five senses that respects the two
within-level links (epistemic ⇒ logical, agentive ⇒ practical) occurs, at one moment, on one matter:
18 combinations. In particular, act-level possibility never implies will-level possibility (take
`l = false`, `a = true`: 30.PHIL2), and preference is independent of all four. -/
theorem all_combinations :
    ∀ l e a o r : Bool, (e = true → l = true) → (a = true → o = true) →
      ((Logical (model l e a o r) ↔ l = true) ∧
       (Epistemic (model l e a o r) ↔ e = true) ∧
       (Agentive (model l e a o r) ↔ a = true) ∧
       (Practical (model l e a o r) ↔ o = true) ∧
       (Preference (model l e a o r) ↔ r = true)) := by
  decide

/-- The models respect the provisos of 44.THM1. -/
theorem model_provisos (l e a o r : Bool) (he : e = true → l = true) :
    (∀ p ∈ (model l e a o r).epi, p ∈ (model l e a o r).adm) ∧
      Avail (model l e a o r) false false false := by
  refine ⟨fun p hp => ?_, by simp [Avail, model]⟩
  cases e <;> cases l <;> simp_all [model]

end Senses
end Agree
