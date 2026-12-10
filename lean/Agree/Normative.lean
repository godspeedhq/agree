/-
Stage 60: the normative side, excluding forgiveness. Trust, reliance, obligation and breach,
expressed with the existing structures: choice cells (P2), information (P3), belief as a
cell-determined set (35), commitments (P4a). Obligations come from commitments (T_S, 29.DEF1).
-/
import Mathlib

namespace Agree.Normative

variable {H O C : Type*}

/-- Knowledge from an observation function (P3): φ holds at every history `j` cannot tell apart. -/
def Knows (obs : H → O) (φ : H → Prop) (h : H) : Prop := ∀ h', obs h' = obs h → φ h'

/-- Belief determined by what `j` observes (35: introspective belief is constant on cells). -/
def Bel (obs : H → O) (B : O → Set H) (φ : H → Prop) (h : H) : Prop := ∀ h' ∈ B (obs h), φ h'

/-- 60.THM1 (no foreknowledge of a free agent). Suppose `j`'s information does not anticipate `i`'s
choice: at `h`, every cell of `i` is compatible with what `j` observes. If `i` has some choice that
avoids φ, then `j` does not know φ at `h`. -/
theorem no_knowledge_of_free_choice (obs : H → O) (cell : H → C) (φ : H → Prop) (h : H)
    (unanticipated : ∀ c, ∃ h', obs h' = obs h ∧ cell h' = c)
    (free : ∃ c, ∀ h', cell h' = c → ¬ φ h') : ¬ Knows obs φ h := by
  intro hk
  obtain ⟨c, hc⟩ := free
  obtain ⟨h', hobs, hcell⟩ := unanticipated c
  exact hc h' hcell (hk h' hobs)

/-- 60.THM9 (composition of normative and epistemic status). A party can always tell whether a
status φ (e.g. "I am bound") holds, at every history, iff φ depends only on what it observes. So
obligations compose with knowledge exactly when they are measurable for the obliged party's
information. -/
theorem always_knows_status_iff (obs : H → O) (φ : H → Prop) :
    (∀ h, Knows obs φ h ∨ Knows obs (fun x => ¬ φ x) h) ↔
      ∀ h h', obs h = obs h' → (φ h ↔ φ h') := by
  constructor
  · intro hk h h' hobs
    rcases hk h with k | k
    · exact ⟨fun _ => k h' hobs.symm, fun _ => k h rfl⟩
    · exact ⟨fun hh => absurd hh (k h rfl), fun hh => absurd hh (k h' hobs.symm)⟩
  · intro hm h
    by_cases hp : φ h
    · exact Or.inl fun h' hobs => (hm h' h hobs).2 hp
    · exact Or.inr fun h' hobs hh => hp ((hm h' h hobs).1 hh)

/-- 60.THM2 (expectation tracks information). Belief determined by observation cannot differ
between histories `j` cannot tell apart. In particular, an unobserved breach cannot change `j`'s
expectations. -/
theorem bel_constant_on_cells (obs : H → O) (B : O → Set H) (φ : H → Prop) {h h' : H}
    (hobs : obs h = obs h') : Bel obs B φ h ↔ Bel obs B φ h' := by
  unfold Bel; rw [hobs]

/-- 60.THM3 (obligation can change unknown to the obliged). `j`'s commitment is conditional on
`i`'s performance: `j` is bound at `h` iff `i` performed at `h`. If `j` cannot tell a history where
`i` performed from one where `i` did not, `j` knows neither that it is bound nor that it is released. -/
theorem obligation_unknown (obs : H → O) (performs : H → Prop) {h h' : H}
    (hobs : obs h' = obs h) (hp : performs h) (hn : ¬ performs h') :
    ¬ Knows obs performs h ∧ ¬ Knows obs (fun x => ¬ performs x) h :=
  ⟨fun hk => hn (hk h' hobs), fun hk => hk h rfl hp⟩

/-! ### Trust, trustworthiness, entitlement and justified reliance -/

/-- A history records whether `i` promised `j` (a past act) and whether `i` performs (a future,
free choice). -/
abbrev Hist := Bool × Bool

/-- `i` promised `j`: `j` is **entitled** to rely (T_S: entitlement from a directed commitment). -/
def Entitled (h : Hist) : Prop := h.1 = true
/-- `i` performs: `i` is **trustworthy** in this history. -/
def Performs (h : Hist) : Prop := h.2 = true

instance (h : Hist) : Decidable (Entitled h) := by unfold Entitled; infer_instance
instance (h : Hist) : Decidable (Performs h) := by unfold Performs; infer_instance

/-- What `j` observes: the promise (if `seesPromise`), never the performance, which is still to be
chosen. -/
def obsOf (seesPromise : Bool) (h : Hist) : Bool := seesPromise && h.1

/-- `j`'s expectation rule: within what it observes, it expects performance (`hopeful`) or not. -/
def beliefOf (seesPromise hopeful : Bool) (o : Bool) : Set Hist :=
  {x | obsOf seesPromise x = o ∧ x.2 = hopeful}

/-- **Justified reliance**: entitled, and `j` knows it is entitled. -/
def Justified (sp : Bool) (h : Hist) : Prop := Entitled h ∧ Knows (obsOf sp) Entitled h
/-- **Trust** (subjective expectation): `j` believes `i` will perform. -/
def Expects (sp hopeful : Bool) (h : Hist) : Prop :=
  Bel (obsOf sp) (beliefOf sp hopeful) Performs h

/-- 60.THM4: in this model `j` never knows that `i` will perform (60.THM1 instance): performance is
`i`'s free choice and `j`'s observation does not reveal it. -/
theorem never_knows_performance (sp : Bool) (h : Hist) : ¬ Knows (obsOf sp) Performs h := by
  intro hk
  have := hk (h.1, false) (by simp [obsOf])
  simp [Performs] at this

/-- Justified reliance implies entitlement (definition), and requires seeing the promise. -/
theorem justified_entitled (sp : Bool) (h : Hist) (hj : Justified sp h) :
    Entitled h ∧ sp = true := by
  refine ⟨hj.1, ?_⟩
  cases sp
  · exfalso
    have := hj.2 (false, h.2) (by simp [obsOf])
    simp [Entitled] at this
  · rfl

/-- 60.THM5 (independence): entitlement, justified reliance, trustworthiness and trust occur in every
combination allowed by "justified ⇒ entitled" (12 of 16). -/
theorem all_combinations :
    ∀ e j t x : Bool, (j = true → e = true) →
      ∃ sp hopeful : Bool, ∃ h : Hist,
        (Entitled h ↔ e = true) ∧ (Justified sp h ↔ j = true) ∧
        (Performs h ↔ t = true) ∧ (Expects sp hopeful h ↔ x = true) := by
  intro e j t x hje
  refine ⟨j, x, (e, t), ?_, ?_, ?_, ?_⟩
  · simp [Entitled]
  · cases e <;> cases j <;> cases t <;> simp_all [Justified, Knows, Entitled, obsOf]
  · simp [Performs]
  · cases e <;> cases j <;> cases t <;> cases x <;> simp [Expects, Bel, beliefOf, Performs, obsOf]

/-- The witness is not vacuous: every belief set is non-empty (consistent belief, KD45's D), so
"expects" is never true merely because `j` believes nothing. -/
theorem belief_consistent (sp hopeful : Bool) (h : Hist) :
    (beliefOf sp hopeful (obsOf sp h)).Nonempty :=
  ⟨(h.1, hopeful), by simp [beliefOf, obsOf]⟩


/-! ### What a breach changes -/

section Breach

/-- After the breach: `i`'s past performance (`false` in the actual history) and `i`'s next
performance (still to be chosen). -/
abbrev W := Bool × Bool

/-- The actual history: `i` did not perform (the breach); `i` will in fact perform next time. -/
def actual : W := (false, true)

/-- `j` observes the past performance if `sees`; otherwise nothing. -/
def obsAfter (sees : Bool) (w : W) : Bool := sees && w.1

/-- Knowledge (computed from `j`'s observation): `j` knows the breach occurred. Before the breach
there was nothing to know. -/
def knowledgeChanged (sees : Bool) : Bool :=
  decide (∀ w : W, obsAfter sees w = obsAfter sees actual → w.1 = false)

/-- `j`'s beliefs after, within what it observes: a responsive `j` who saw the past expects the
future to be like it; otherwise `j` keeps its earlier expectation of performance. -/
def beliefAfter (sees responsive : Bool) (w : W) : Prop :=
  obsAfter sees w = obsAfter sees actual ∧ (if responsive && sees then w.2 = w.1 else w.2 = true)

instance (sees responsive : Bool) : DecidablePred (beliefAfter sees responsive) := by
  intro w; unfold beliefAfter; infer_instance

/-- Expectation (before: `j` expected performance). It changes if `j` no longer expects it. -/
def expectationChanged (sees responsive : Bool) : Bool :=
  ! decide (∀ w : W, beliefAfter sees responsive w → w.2 = true)

/-- `j`'s own commitment was bound before. If it was conditional on `i`'s performance, the breach
releases it, whether or not `j` knows (60.THM3). -/
def obligationChanged (conditional : Bool) : Bool := conditional && ! actual.1

/-- Agreement of wills (09.DEF1) over the matter "does `i` perform?". Both willed performance
({true}) before the breach. After an **act-only** breach `i` still wills performance (it failed to
act on its will); a breach that also changes `i`'s will leaves {false}. *(Repaired in 64: the wills
are now about performance, and `i` was committed to it.)* -/
def iWill (narrows : Bool) : Finset Bool := if narrows then {false} else {true}
def jWill : Finset Bool := {true}

def agreementChanged (narrows : Bool) : Bool :=
  ! decide (∃ x, x ∈ iWill narrows ∧ x ∈ jWill)

/-- The relationship's commitment layer (07.DEF1 "Commit": commitments kept) fails at a breach. -/
def relationshipChanged : Bool := ! actual.1

/-- The model's belief sets are never empty (not vacuous). -/
theorem beliefAfter_nonempty (sees responsive : Bool) : ∃ w, beliefAfter sees responsive w := by
  cases sees <;> cases responsive <;> decide

/-- 60.THM6 (a breach always changes the relationship): by definition of breach, the layer
"commitments kept" fails. -/
theorem breach_changes_relationship : relationshipChanged = true := rfl

/-- 60.THM7 (expectation needs information): in this model, a change of expectation requires that
`j` came to know of the breach (cf. 60.THM2). -/
theorem expectation_needs_knowledge (sees responsive : Bool) :
    expectationChanged sees responsive = true → knowledgeChanged sees = true := by
  cases sees <;> cases responsive <;> decide

/-- 60.THM8 (the consequences of a breach come apart): every combination of changes to agreement,
knowledge, obligation and expectation occurs, subject only to "expectation ⇒ knowledge" (12 of 16).
*As 64.REV1 records, each consequence is governed by one free parameter, so this independence holds
by construction; the only derived link is THM7.* -/
theorem breach_consequences :
    ∀ a k o x : Bool, (x = true → k = true) →
      ∃ narrows sees conditional responsive : Bool,
        agreementChanged narrows = a ∧ knowledgeChanged sees = k ∧
        obligationChanged conditional = o ∧ expectationChanged sees responsive = x := by
  intro a k o x hxk
  refine ⟨a, k, o, x, ?_, ?_, ?_, ?_⟩ <;>
    cases a <;> cases k <;> cases o <;> cases x <;> simp_all <;> decide

end Breach


/-! ### Rings of conditional covenants (60.OPEN2) -/

section Ring

/-- Parties `0, …, n-1` in a ring. Party `i+1` is bound iff party `i` performs, and each party
performs exactly when bound (faithful). Party `0` is bound iff party `n-1` performs (conditional),
or is bound regardless (`unconditional`). `p i` records whether party `i` performs. -/
def RingConsistent (n : ℕ) (unconditional : Bool) (p : ℕ → Bool) : Prop :=
  (∀ i, i + 1 < n → p (i + 1) = p i) ∧ (if unconditional then p 0 = true else p 0 = p (n - 1))

theorem ring_const {n : ℕ} {u : Bool} {p : ℕ → Bool} (h : RingConsistent n u p) :
    ∀ i, i < n → p i = p 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih => rw [h.1 k hi, ih (by omega)]

/-- 64.THM1 (all or nothing). In a ring of purely conditional covenants, the consistent states are
exactly "everyone performs" and "no one performs"; both are consistent. -/
theorem ring_all_or_nothing (n : ℕ) :
    (∀ p, RingConsistent n false p → (∀ i, i < n → p i = true) ∨ (∀ i, i < n → p i = false)) ∧
      RingConsistent n false (fun _ => true) ∧ RingConsistent n false (fun _ => false) := by
  refine ⟨fun p h => ?_, ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ _ => rfl, rfl⟩⟩
  cases h0 : p 0
  · exact Or.inr fun i hi => (ring_const h i hi).trans h0
  · exact Or.inl fun i hi => (ring_const h i hi).trans h0

/-- 64.THM2 (unravelling). If party `j` fails to perform and everyone after it acts only as bound,
then every later party in the ring is released and does not perform. -/
theorem breach_unravels {n : ℕ} {p : ℕ → Bool} (hstep : ∀ i, i + 1 < n → p (i + 1) = p i)
    {j : ℕ} (hj : p j = false) : ∀ i, j ≤ i → i < n → p i = false := by
  intro i hji hi
  induction i with
  | zero => have : j = 0 := by omega
            subst this; exact hj
  | succ k ih =>
      rcases Nat.lt_or_ge k j with hk | hk
      · have : j = k + 1 := by omega
        subst this; exact hj
      · rw [hstep k hi, ih hk (by omega)]

/-- 64.THM3 (one unconditional member fixes the ring). If party `0` is bound regardless, the only
consistent state is "everyone performs". -/
theorem ring_unconditional (n : ℕ) (p : ℕ → Bool) (h : RingConsistent n true p) :
    ∀ i, i < n → p i = true := by
  intro i hi
  rw [ring_const h i hi]
  simpa [RingConsistent] using h.2

end Ring


/-! ### Networks of conditional covenants (65.OPEN1) -/

section Network

variable {V : Type*} (pred : V → Set V) (uncond : V → Prop)

/-- One step: `v` is bound (and, acting as bound, performs) if it is unconditional or every party
its commitment depends on performs. -/
def bindStep : Set V →o Set V where
  toFun X := {v | uncond v ∨ pred v ⊆ X}
  monotone' _ _ h _ hv := hv.imp id fun h' => h'.trans h

@[simp] theorem mem_bindStep {X : Set V} {v : V} :
    v ∈ bindStep pred uncond X ↔ uncond v ∨ pred v ⊆ X := Iff.rfl

/-- A consistent state: the set of performers is exactly the set of bound parties. -/
def NetConsistent (X : Set V) : Prop := bindStep pred uncond X = X

/-- A self-supporting group: non-empty, all conditional, each depending on someone in the group. -/
def SelfSupporting (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, ¬ uncond v ∧ ∃ u ∈ pred v, u ∈ S

/-- "Everyone performs" is always consistent. -/
theorem all_consistent : NetConsistent pred uncond Set.univ := by
  ext v; simp

/-- 66.THM1 (determinacy). In any network of conditional covenants, of any size, "everyone performs"
is the only consistent state iff there is no self-supporting group. -/
theorem determinate_iff :
    (∀ X, NetConsistent pred uncond X → X = Set.univ) ↔ ¬ ∃ S, SelfSupporting pred uncond S := by
  constructor
  · rintro hdet ⟨S, ⟨w, hw⟩, hS⟩
    have hle : bindStep pred uncond Sᶜ ≤ Sᶜ := by
      intro v hv hvS
      obtain ⟨hnu, u, hu, huS⟩ := hS v hvS
      rcases hv with h | h
      · exact hnu h
      · exact h hu huS
    have hfix := hdet _ (OrderHom.map_lfp (bindStep pred uncond))
    have := OrderHom.lfp_le (bindStep pred uncond) hle
    rw [hfix] at this
    exact this (Set.mem_univ w) hw
  · rintro hno X hX
    by_contra hne
    apply hno
    refine ⟨Xᶜ, ?_, fun v hv => ?_⟩
    · obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem X).1 hne
      exact ⟨w, hw⟩
    · have hv' : v ∉ bindStep pred uncond X := by rw [hX]; exact hv
      rw [mem_bindStep, not_or] at hv'
      refine ⟨hv'.1, ?_⟩
      obtain ⟨u, hu, huX⟩ := Set.not_subset.1 hv'.2
      exact ⟨u, hu, huX⟩

/-- 66.THM2 (what is forced). The least fixed point is consistent and is contained in every
consistent state: it is exactly the set of parties who perform in every consistent state. -/
theorem forced_performers :
    NetConsistent pred uncond (OrderHom.lfp (bindStep pred uncond)) ∧
      ∀ X, NetConsistent pred uncond X → OrderHom.lfp (bindStep pred uncond) ⊆ X :=
  ⟨OrderHom.map_lfp _, fun _ hX => OrderHom.lfp_le_fixed _ hX⟩

end Network

end Agree.Normative
