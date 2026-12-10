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

/-! ### 45: the readings of "meaningful agreement" (30.DEF2) -/

/-- (M1) informative: the actual agreement set is not everything. -/
def M1 : Prop := ∃ x : Bool, ¬ (M.Li x = true ∧ M.Lj x = true)
/-- (M2) evidence: an observer cannot rule out a misaligned profile. -/
def M2 : Prop := Epistemic M
/-- (M3) achievement: the actual history fits and some party could have broken it. -/
def M3 : Prop := Fits M false false false ∧ Agentive M
/-- (M4) cost: some party's will excludes an outcome at the top of its evaluation. -/
def M4 : Prop := ∃ x : Bool, M.topI false x = true ∧ M.Li x = false
/-- (M5) contingent fact: some available history fails fit. -/
def M5 : Prop := Practical M

instance : Decidable (M1 M) := by unfold M1; infer_instance
instance : Decidable (M2 M) := by unfold M2; infer_instance
instance : Decidable (M3 M) := by unfold M3 Fits; infer_instance
instance : Decidable (M4 M) := by unfold M4; infer_instance
instance : Decidable (M5 M) := by unfold M5; infer_instance

/-- 45.THM1: the links. (M3) ⇒ (M5) ⇒ (M1) and (M4) ⇒ (M1). -/
theorem m5_m1 : M5 M → M1 M := fun ⟨_, _, _, _, hn⟩ => ⟨_, hn⟩

theorem m4_m1 : M4 M → M1 M := fun ⟨x, _, hx⟩ => ⟨x, fun h => by simp [hx] at h⟩

theorem m3_m5 (h : Avail M false false false) : M3 M → M5 M :=
  fun ⟨_, ha⟩ => agentive_practical M h ha

/-- A second family: `m` makes the actual wills exclude `false`, `c` puts `false` at the top of i's
evaluation. -/
def model₂ (m e a o c : Bool) : Model where
  adm := p₀ :: (if e then [pₘ] else [])
  epi := p₀ :: (if e then [pₘ] else [])
  Li := fun x => x || !m
  Lj := fun x => x || !m
  avN n := !n || (o && !a)
  avI c := !c || a
  avJ d := !d
  out n c _ := !n && !c
  topI _ := fun x => if c then !x else x
  topJ _ := fun x => x

/-- 45.THM2: every combination of (M1)–(M5) that respects 45.THM1 occurs: (M2) is free, and the
others form 7 patterns, so 14 combinations. -/
theorem readings_combinations :
    ∀ m e a o c : Bool, (a = true → o = true) → (o = true → m = true) → (c = true → m = true) →
      ((M1 (model₂ m e a o c) ↔ m = true) ∧
       (M2 (model₂ m e a o c) ↔ e = true) ∧
       (M3 (model₂ m e a o c) ↔ a = true) ∧
       (M4 (model₂ m e a o c) ↔ c = true) ∧
       (M5 (model₂ m e a o c) ↔ o = true)) := by
  decide

/-- 30.DEF2's (M3) on its own terms (14.DEF8, but-for source): the actual history (all cells
`false`) fits, and some party has an available alternative cell which, with the other's actual cell,
admits an available failing history. Weaker than `Agentive`. -/
def ButFor : Prop :=
  (∃ c, c ≠ false ∧ M.avI c = true ∧ ∃ n, M.avN n = true ∧ ¬ Fits M n c false) ∨
  (∃ d, d ≠ false ∧ M.avJ d = true ∧ ∃ n, M.avN n = true ∧ ¬ Fits M n false d)

def M3b : Prop := Fits M false false false ∧ ButFor M

instance : Decidable (M3b M) := by unfold M3b ButFor Fits; infer_instance

/-- 47.THM1: the but-for reading also gives contingency. -/
theorem m3b_m5 (h : M.avJ false = true ∧ M.avI false = true) : M3b M → M5 M := by
  rintro ⟨-, ⟨c, -, hc, n, hn, hf⟩ | ⟨d, -, hd, n, hn, hf⟩⟩
  · exact ⟨n, c, false, ⟨hn, hc, h.1⟩, hf⟩
  · exact ⟨n, false, d, ⟨hn, h.2, hd⟩, hf⟩

/-- 47.THM2: 45.THM2 holds with the but-for reading of (M3) in place of the agentive one. -/
theorem readings_combinations_butFor :
    ∀ m e a o c : Bool, (a = true → o = true) → (o = true → m = true) → (c = true → m = true) →
      ((M1 (model₂ m e a o c) ↔ m = true) ∧
       (M2 (model₂ m e a o c) ↔ e = true) ∧
       (M3b (model₂ m e a o c) ↔ a = true) ∧
       (M4 (model₂ m e a o c) ↔ c = true) ∧
       (M5 (model₂ m e a o c) ↔ o = true)) := by
  decide

end Senses
end Agree
