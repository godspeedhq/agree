/-
Agree.Knowledge — stage 27: knowledge, sufficiency, testimony.

Informal sources: 27.DEF1–DEF5, 27.THM1–THM7.
Modelling choice (a definition, not an axiom): an agent's information is a function `π : Ω → C`
("which cell am I in"); two states are indistinguishable for it iff `π` agrees on them. This is the
partition (S5) model of knowledge of standard epistemic logic.
-/
import Agree.Kernel

namespace Agree

variable {Ω C D A : Type*}

/-- 27.DEF1: knowledge. The agent with information `π` knows `φ` at `ω` if `φ` holds at every state
it cannot distinguish from `ω`. -/
def Knows (π : Ω → C) (φ : Set Ω) (ω : Ω) : Prop := ∀ ω', π ω' = π ω → ω' ∈ φ

/-- Factivity: what is known is true. -/
theorem knows_true {π : Ω → C} {φ : Set Ω} {ω : Ω} (h : Knows π φ ω) : ω ∈ φ := h ω rfl

/-- 27.THM3 (no contradictory knowledge): two agents cannot know contradictory things at the same
state. Contradictory *testimony* therefore shows that some witness does not know. -/
theorem not_knows_both {π₁ : Ω → C} {π₂ : Ω → D} {φ : Set Ω} {ω : Ω}
    (h₁ : Knows π₁ φ ω) (h₂ : Knows π₂ φᶜ ω) : False :=
  (knows_true h₂) (knows_true h₁)

/-! ### Sufficiency of knowledge for a choice -/

/-- 27.DEF2: information `π` is *sufficient* for an admissibility correspondence `adm` if there is a
way of acting that depends only on what the agent can tell apart and is admissible in every state. -/
def Sufficient (π : Ω → C) (adm : Ω → Set A) : Prop := ∃ g : C → A, ∀ ω, g (π ω) ∈ adm ω

/-- 27.THM1 (characterisation of sufficiency): information is sufficient iff in every state some act
is admissible throughout everything the agent cannot rule out. Needs at least one act (see
`sufficient_iff_needs_act`); the `←` direction uses choice. -/
theorem sufficient_iff [Nonempty A] (π : Ω → C) (adm : Ω → Set A) :
    Sufficient π adm ↔ ∀ ω, ∃ a, ∀ ω', π ω' = π ω → a ∈ adm ω' := by
  classical
  constructor
  · rintro ⟨g, hg⟩ ω
    exact ⟨g (π ω), fun ω' h => h ▸ hg ω'⟩
  · intro h
    refine ⟨fun c => if hc : ∃ ω, π ω = c then (h hc.choose).choose else Classical.arbitrary A, ?_⟩
    intro ω
    have hc : ∃ ω₀, π ω₀ = π ω := ⟨ω, rfl⟩
    show (if hc : ∃ ω₀, π ω₀ = π ω then (h hc.choose).choose else Classical.arbitrary A) ∈ adm ω
    split
    · next hc' => exact (h hc'.choose).choose_spec ω hc'.choose_spec.symm
    · next hn => exact absurd hc hn

/-- Boundary found by formalisation: without any act, the characterisation fails. With no states the
right-hand side holds vacuously, but no way of acting exists. -/
theorem sufficient_iff_needs_act :
    ¬ Sufficient (fun ω : Empty => ω.elim : Empty → Unit) (fun _ => (∅ : Set Empty)) ∧
    (∀ ω : Empty, ∃ a : Empty, ∀ ω' : Empty, (ω'.elim : Unit) = ω.elim → a ∈ (∅ : Set Empty)) := by
  refine ⟨?_, fun ω => ω.elim⟩
  rintro ⟨g, -⟩
  exact (g ()).elim

/-- Finer information is never worse (one half of the comparison of experiments): if `π'` can be
computed from `π`, sufficiency of `π'` gives sufficiency of `π`. -/
theorem sufficient_of_finer {π : Ω → C} {π' : Ω → D} (f : C → D) (hf : π' = f ∘ π)
    {adm : Ω → Set A} (h : Sufficient π' adm) : Sufficient π adm := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g ∘ f, fun ω => by simpa [hf] using hg ω⟩

/-! ### 27.THM2 — there need be no *least* sufficient knowledge

Three states, two acts. Act `true` is admissible in states 0 and 1; act `false` in states 1 and 2.
Knowing "is it state 2?" suffices; knowing "is it state 0?" suffices; but what those two pieces of
information have in common (nothing) does not. So "the minimum one must know" is not well defined. -/

def admEx : Fin 3 → Set Bool
  | 0 => {true}
  | 1 => Set.univ
  | 2 => {false}

theorem sufficient_is2 : Sufficient (fun ω : Fin 3 => decide (ω = 2)) admEx :=
  ⟨fun b => !b, by intro ω; fin_cases ω <;> simp [admEx]⟩

theorem sufficient_is0 : Sufficient (fun ω : Fin 3 => decide (ω = 0)) admEx :=
  ⟨fun b => b, by intro ω; fin_cases ω <;> simp [admEx]⟩

theorem insufficient_nothing : ¬ Sufficient (fun _ : Fin 3 => ()) admEx := by
  rintro ⟨g, hg⟩
  have h0 := hg 0
  have h2 := hg 2
  simp only [admEx, Set.mem_singleton_iff] at h0 h2
  rw [h0] at h2
  exact Bool.noConfusion h2

/-! ### Pooling information: distributed knowledge and testimony -/

/-- 27.DEF3: the pooled information of two agents (what they would know by sharing everything). -/
def pool (π₁ : Ω → C) (π₂ : Ω → D) : Ω → C × D := fun ω => (π₁ ω, π₂ ω)

/-- 27.THM4 (distributed knowledge exceeds every member's). Two agents each see one coordinate. Neither
knows the coordinates are equal; pooled, they do. -/
theorem distributed_exceeds :
    let φ : Set (Bool × Bool) := {ω | ω.1 = ω.2}
    ¬ Knows (fun ω : Bool × Bool => ω.1) φ (true, true) ∧
    ¬ Knows (fun ω : Bool × Bool => ω.2) φ (true, true) ∧
    Knows (pool (fun ω : Bool × Bool => ω.1) (fun ω => ω.2)) φ (true, true) := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := h (true, false) rfl; simp [φ] at this
  · intro h; have := h (false, true) rfl; simp [φ] at this
  · intro ω' h
    simp only [pool, Prod.mk.injEq] at h
    simp [φ, h.1, h.2]

/-- 27.THM5 (redundant testimony adds nothing): if a second report can be computed from the first,
pooling it changes no knowledge. This is kernel inclusion (01.DEF2) again. -/
theorem redundant_report {r₁ : Ω → C} {r₂ : Ω → D} (h : KerLe r₁ r₂) (φ : Set Ω) (ω : Ω) :
    Knows (pool r₁ r₂) φ ω ↔ Knows r₁ φ ω := by
  constructor
  · intro hk ω' hω'
    exact hk ω' (by simp [pool, hω', h ω' ω hω'])
  · intro hk ω' hω'
    exact hk ω' (congrArg Prod.fst hω')

/-- 27.THM6 (testimony from a possibly insincere witness establishes nothing). States record the
fact and whether the witness is sincere; the report is the fact if sincere and its negation if not.
A hearer who cannot rule out insincerity does not come to know the fact from the report; a hearer who
knows the witness is sincere does. -/
theorem testimony_needs_trust :
    let report : Bool × Bool → Bool := fun ω => if ω.2 then ω.1 else !ω.1
    let fact : Set (Bool × Bool) := {ω | ω.1 = true}
    ¬ Knows report fact (true, true) ∧
    Knows (pool report (fun ω : Bool × Bool => ω.2)) fact (true, true) := by
  intro report fact
  refine ⟨?_, ?_⟩
  · intro h
    have := h (false, false) (by simp [report])
    simp [fact] at this
  · intro ω' h
    obtain ⟨a, b⟩ := ω'
    simp only [pool, report, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    simpa [fact] using h1

/-- 27.THM7 (unanimous witnesses can be wrong). Two witnesses both repeat a common source rather than
observing the fact. At a state where the source is mistaken they agree, and are wrong. -/
theorem unanimous_but_false :
    let source : Bool × Bool → Bool := fun ω => ω.2
    let w₁ := source
    let w₂ := source
    w₁ (false, true) = w₂ (false, true) ∧ w₁ (false, true) = true ∧ (false, true).1 = false := by
  simp

end Agree
