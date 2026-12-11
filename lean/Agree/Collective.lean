/-
Stage 89. (a) Collective covenant without individual attribution.
(b) Binding without prior acceptance: sources of legitimacy under T_S and T_N(obl).
-/
import Mathlib
import Agree.UnityLink

namespace Agree.Collective

open Agree.UnityLink

/-! ## A. Collective covenant (simultaneous "we match") -/

/-! ### A1. Individual vs collective capability -/

/-- A alone can guarantee `φ`: some own act secures it whatever B does. -/
def CanA (φ : Set J) : Prop := ∃ a : Bool, ∀ b : Bool, (a, b) ∈ φ

/-- B alone can guarantee `φ`. -/
def CanB (φ : Set J) : Prop := ∃ b : Bool, ∀ a : Bool, (a, b) ∈ φ

/-- The pair can realise `φ`: some joint act lies in it (the grand coalition, cf. 80.THM2). -/
def CanAB (φ : Set J) : Prop := ∃ x : J, x ∈ φ

theorem diag_collective_not_individual : CanAB diag ∧ ¬ CanA diag ∧ ¬ CanB diag := by
  refine ⟨⟨(true, true), rfl⟩, ?_, ?_⟩
  · rintro ⟨a, h⟩
    have := h (!a)
    cases a <;> simp [diag] at this
  · rintro ⟨b, h⟩
    have := h (!b)
    cases b <;> simp [diag] at this

/-- (f) Each capability criterion can hold and can fail. -/
theorem capability_f :
    CanA {x : J | x.1 = true} ∧ CanB {x : J | x.2 = true} ∧ ¬ CanAB (∅ : Set J) := by
  refine ⟨⟨true, fun _ => rfl⟩, ⟨true, fun _ => rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  exact hx

/-! ### A2. Individual vs collective commitment: who bears it -/

/-- Bearer of a commitment: one party, or the pair (the relationship). -/
inductive Bearer
  | A
  | B
  | AB

/-- The will of each bearer: role wills (I1) for A and B, the joint (linking) will for the pair. -/
def bearerWill (RA RB : Set Bool) (link : Set J) : Bearer → Set J
  | .A => roleWill RA
  | .B => {x | x.2 ∈ RB}
  | .AB => link

/-- 60.DEF1, indexed by bearer: committed to `φ` iff the bearer's will lies inside `φ`. -/
def CommittedTo (RA RB : Set Bool) (link : Set J) (β : Bearer) (φ : Set J) : Prop :=
  bearerWill RA RB link β ⊆ φ

/-- Only the pair can bear a commitment to "we match" (non-empty role wills). -/
theorem only_pair_commits (RA RB : Set Bool) (hA : RA.Nonempty) (hB : RB.Nonempty) :
    CommittedTo RA RB diag .AB diag ∧ ¬ CommittedTo RA RB diag .A diag ∧
      ¬ CommittedTo RA RB diag .B diag := by
  refine ⟨subset_rfl, no_role_commitment_to_link RA hA, ?_⟩
  obtain ⟨b, hb⟩ := hB
  intro h
  have := h (show (!b, b) ∈ bearerWill RA RB diag .B from hb)
  cases b <;> simp [diag] at this

/-- (f) The pair's commitment can fail (a joint will that is not linking). -/
theorem pair_commit_f : ¬ CommittedTo Set.univ Set.univ Set.univ .AB diag := by
  intro h
  have := h (Set.mem_univ ((true, false) : J))
  simp [diag] at this

/-! ### A3. Failure vs culpability; individual duties from a convention -/

/-- Collective failure: the joint outcome misses the covenanted content. -/
def Fails (φ : Set J) (x : J) : Prop := x ∉ φ

/-- An assignment of individual duties: each a set of the party's own acts (a rectangle). -/
structure Duties where
  dA : Set Bool
  dB : Set Bool

/-- The duties implement `φ`: both satisfiable, and joint compliance guarantees `φ`. -/
def Implements (φ : Set J) (D : Duties) : Prop :=
  D.dA.Nonempty ∧ D.dB.Nonempty ∧ ∀ a ∈ D.dA, ∀ b ∈ D.dB, ((a, b) : J) ∈ φ

/-- Individual culpability relative to an assignment of duties. -/
def CulpA (D : Duties) (x : J) : Prop := x.1 ∉ D.dA
def CulpB (D : Duties) (x : J) : Prop := x.2 ∉ D.dB

/-- The convention "both do v". -/
def conv (v : Bool) : Duties := ⟨{v}, {v}⟩

theorem conv_implements (v : Bool) : Implements diag (conv v) := by
  refine ⟨⟨v, rfl⟩, ⟨v, rfl⟩, ?_⟩
  rintro a rfl b rfl
  rfl

/-- Every implementation of "we match" without communication is a convention: it fixes one
matched outcome in advance (party-symmetric, not outcome-neutral). -/
theorem implements_diag_conv (D : Duties) (h : Implements diag D) : ∃ v, D = conv v := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hall⟩ := h
  have hab : a = b := hall a ha b hb
  subst hab
  refine ⟨a, ?_⟩
  have eA : D.dA = {a} := by
    ext a'
    refine ⟨fun h' => ?_, fun h' => by rw [Set.mem_singleton_iff.mp h']; exact ha⟩
    exact Set.mem_singleton_iff.mpr (hall a' h' a hb)
  have eB : D.dB = {a} := by
    ext b'
    refine ⟨fun h' => ?_, fun h' => by rw [Set.mem_singleton_iff.mp h']; exact hb⟩
    exact Set.mem_singleton_iff.mpr (hall a ha b' h').symm
  cases D
  simp only at eA eB
  rw [eA, eB]
  rfl

/-- Acts that some implementation of `φ` assigns to A: what the covenant alone can require of A. -/
def DerivA (φ : Set J) : Set Bool := {a | ∃ D, Implements φ D ∧ a ∈ D.dA}

/-- The covenant "we match" alone requires no particular act of A. -/
theorem derivA_diag : DerivA diag = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  exact ⟨conv a, conv_implements a, rfl⟩

/-- (f) For a covenant with a rectangular core the covenant alone does restrict A. -/
theorem derivA_point : DerivA {((true, true) : J)} = {true} := by
  ext a
  constructor
  · rintro ⟨D, ⟨_, ⟨b, hb⟩, hall⟩, ha⟩
    have := hall a ha b hb
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at this
    exact Set.mem_singleton_iff.mpr this.1
  · intro ha
    rw [Set.mem_singleton_iff.mp ha]
    refine ⟨⟨{true}, {true}⟩, ⟨⟨true, rfl⟩, ⟨true, rfl⟩, ?_⟩, rfl⟩
    rintro a rfl b rfl
    rfl

/-- If the duties implement `φ`, every failure is attributable to some violator. -/
theorem implements_attributable {φ : Set J} {D : Duties} (h : Implements φ D) {x : J}
    (hf : Fails φ x) : CulpA D x ∨ CulpB D x := by
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hc
  exact hf (h.2.2 x.1 (not_not.mp hA) x.2 (not_not.mp hB))

/-- Padoa: same covenant, same outcome; the culprit depends on which convention was adopted. -/
theorem culprit_padoa :
    Fails diag (true, false) ∧
      CulpB (conv true) (true, false) ∧ ¬ CulpA (conv true) (true, false) ∧
      CulpA (conv false) (true, false) ∧ ¬ CulpB (conv false) (true, false) := by
  simp [Fails, diag, CulpA, CulpB, conv]

/-- Failure without culpability: duties that only say "do something" (no convention). -/
theorem failure_without_culpability :
    Fails diag (true, false) ∧ ¬ CulpA ⟨Set.univ, Set.univ⟩ (true, false) ∧
      ¬ CulpB ⟨Set.univ, Set.univ⟩ (true, false) ∧ ¬ Implements diag ⟨Set.univ, Set.univ⟩ := by
  refine ⟨by simp [Fails, diag], by simp [CulpA], by simp [CulpB], ?_⟩
  intro h
  have := h.2.2 true trivial false trivial
  simp [diag] at this

/-- Violation without failure: both breach the convention "true", yet they match. -/
theorem violation_without_failure :
    ¬ Fails diag (false, false) ∧ CulpA (conv true) (false, false) ∧
      CulpB (conv true) (false, false) := by
  simp [Fails, diag, CulpA, CulpB, conv]

/-! ### A4. A communication stage -/

/-- A's strategy: an announcement (`none` = silence) and an act. -/
structure SA where
  ann : Option Bool
  act : Bool

/-- B's strategy: B sees the announcement, not A's act. -/
abbrev SB := Option Bool → Bool

def outC (s : SA) (t : SB) : J := (s.act, t s.ann)

/-- A's duty to announce. -/
def Announce (s : SA) : Prop := s.ann ≠ none
/-- A's duty not to deviate from the announcement. -/
def Honest (s : SA) : Prop := ∀ v, s.ann = some v → s.act = v
/-- B's duty to follow the announcement (the convention). -/
def Follow (t : SB) : Prop := ∀ v, t (some v) = v

/-- Satisfying all three individual duties guarantees the covenant. -/
theorem duties_guarantee (s : SA) (t : SB) (h1 : Announce s) (h2 : Honest s) (h3 : Follow t) :
    outC s t ∈ diag := by
  obtain ⟨ann, a⟩ := s
  cases ann with
  | none => exact absurd rfl h1
  | some v =>
    have := h2 v rfl
    simp only at this
    subst this
    show a = t (some a)
    exact (h3 a).symm

/-- Non-vacuity. -/
theorem duties_satisfiable : ∃ s t, Announce s ∧ Honest s ∧ Follow t :=
  ⟨⟨some true, true⟩, fun o => o.getD false, by simp [Announce], by simp [Honest],
    fun v => rfl⟩

/-- Each duty is needed: dropping any one, the others can all hold and the covenant fail. -/
theorem announce_needed :
    ¬ Announce ⟨none, true⟩ ∧ Honest ⟨none, true⟩ ∧ Follow (fun o => o.getD false) ∧
      outC ⟨none, true⟩ (fun o => o.getD false) ∉ diag := by
  simp [Announce, Honest, Follow, outC, diag]

theorem honest_needed :
    Announce ⟨some true, false⟩ ∧ ¬ Honest ⟨some true, false⟩ ∧ Follow (fun o => o.getD false) ∧
      outC ⟨some true, false⟩ (fun o => o.getD false) ∉ diag := by
  simp [Announce, Honest, Follow, outC, diag]

theorem follow_needed :
    Announce ⟨some true, true⟩ ∧ Honest ⟨some true, true⟩ ∧ ¬ Follow (fun _ => false) ∧
      outC ⟨some true, true⟩ (fun _ => false) ∉ diag := by
  simp [Announce, Honest, Follow, outC, diag]

/-- The duties are derived as a mutual guarantee: A's duties are exactly what secures the
covenant against every follower; B's duty is exactly what secures it against every honest
announcer. -/
theorem announcer_duties_iff (s : SA) :
    (Announce s ∧ Honest s) ↔ ∀ t, Follow t → outC s t ∈ diag := by
  constructor
  · rintro ⟨h1, h2⟩ t h3
    exact duties_guarantee s t h1 h2 h3
  · intro h
    obtain ⟨ann, a⟩ := s
    cases ann with
    | none =>
      exfalso
      have := h (fun o => o.getD (!a)) (fun v => rfl)
      cases a <;> simp [outC, diag] at this
    | some v =>
      refine ⟨by simp [Announce], fun w hw => ?_⟩
      simp only [Option.some.injEq] at hw
      subst hw
      have := h (fun o => o.getD false) (fun _ => rfl)
      simpa [outC, diag] using this

theorem follower_duty_iff (t : SB) :
    Follow t ↔ ∀ s, Announce s → Honest s → outC s t ∈ diag := by
  constructor
  · intro h3 s h1 h2
    exact duties_guarantee s t h1 h2 h3
  · intro h v
    have := h ⟨some v, v⟩ (by simp [Announce]) (by simp [Honest])
    simp only [outC, diag, Set.mem_ofPred_eq] at this
    exact this.symm

/-- Under the protocol, every failure names a violator. -/
theorem comm_attributable (s : SA) (t : SB) (hf : outC s t ∉ diag) :
    ¬ Announce s ∨ ¬ Honest s ∨ ¬ Follow t := by
  by_contra hc
  push Not at hc
  exact hf (duties_guarantee s t hc.1 hc.2.1 hc.2.2)

/-- Padoa: two profiles with the same mismatched outcome; in one only A violated, in the other
only B. The outcome record does not name the violator; the strategies do. -/
theorem comm_culprit_padoa :
    outC ⟨some false, true⟩ (fun o => o.getD false) = (true, false) ∧
      outC ⟨some true, true⟩ (fun _ => false) = (true, false) ∧
      ¬ Honest ⟨some false, true⟩ ∧ Follow (fun o => o.getD false) ∧
      Honest ⟨some true, true⟩ ∧ ¬ Follow (fun _ => false) := by
  simp [outC, Honest, Follow]

/-- The covenant alone still requires no particular strategy: every strategy of either party
is completed to a keeping profile by some strategy of the other. The protocol duties come from
the covenant **plus** the choice of protocol (who announces, follow the announcement). -/
theorem comm_every_strategy_completable :
    (∀ s : SA, ∃ t : SB, outC s t ∈ diag) ∧ (∀ t : SB, ∃ s : SA, outC s t ∈ diag) := by
  refine ⟨fun s => ⟨fun _ => s.act, rfl⟩, fun t => ⟨⟨some true, t (some true)⟩, rfl⟩⟩

/-- A second implementation without using the announcement (both "true"): protocols differ. -/
theorem comm_alt_implementation :
    ∀ s : SA, ∀ t : SB, s.act = true → (∀ o, t o = true) → outC s t ∈ diag := by
  intro s t hs ht
  show s.act = t s.ann
  rw [hs, ht]

/-! ## B. Sources of legitimacy under T_S and T_N(obl) -/

/-- Candidate sources of a claimed obligation of party i to content φ. -/
inductive Src
  | promise     -- i's own committing act to φ
  | procedure   -- i accepted a procedure, and φ is one of its in-scope outputs
  | joined      -- i entered by a committing act a relationship or membership whose terms include φ
  | indep       -- an independent obligation (T_N(obl)), e.g. of an unchosen relationship
  | othersWill  -- others share a will that i do φ
  | force       -- others enforce φ on i

inductive Theory
  | TS
  | TN

/-- Which sources confer binding authority. T_S: only sources traced to a committing act of the
bound party (67.THM1). T_N(obl): also independent obligations. This table is a definition. -/
def Legit : Theory → Src → Prop
  | .TS, s => s = .promise ∨ s = .procedure ∨ s = .joined
  | .TN, s => s = .promise ∨ s = .procedure ∨ s = .joined ∨ s = .indep

/-- A claimed obligation: which source-facts hold, and i's attitudes. -/
structure Rec where
  present : Src → Prop
  recognized : Prop   -- i believes it is bound
  accepted : Prop     -- i endorses this particular obligation (not itself a committing act)

/-- Existence of the obligation. -/
def Binding (T : Theory) (r : Rec) : Prop := ∃ s, Legit T s ∧ r.present s

/-- Imposition without legitimate source (coercion, in this sense). -/
def Imposed (T : Theory) (r : Rec) : Prop :=
  (r.present .othersWill ∨ r.present .force) ∧ ¬ Binding T r

theorem ts_le_tn (r : Rec) (h : Binding .TS r) : Binding .TN r := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, by simp only [Legit] at hs ⊢; tauto, hp⟩

/-- Under T_S, binding traces to a prior act of the bound party, not necessarily to acceptance of
this obligation. Immediate. -/
theorem ts_binding_traces (r : Rec) (h : Binding .TS r) :
    r.present .promise ∨ r.present .procedure ∨ r.present .joined := by
  obtain ⟨s, hs, hp⟩ := h
  rcases hs with rfl | rfl | rfl <;> tauto

/-- Others' will and force are legitimate under neither theory. By construction. -/
theorem others_will_never_source (T : Theory) : ¬ Legit T .othersWill ∧ ¬ Legit T .force := by
  cases T <;> simp [Legit]

/-- Existence, recognition and acceptance are independent: all eight combinations, under T_S. -/
theorem existence_recognition_acceptance (b c d : Prop) :
    ∃ r : Rec, (Binding .TS r ↔ b) ∧ (r.recognized ↔ c) ∧ (r.accepted ↔ d) := by
  refine ⟨⟨fun s => s = .procedure ∧ b, c, d⟩, ?_, Iff.rfl, Iff.rfl⟩
  constructor
  · rintro ⟨s, _, _, hb⟩; exact hb
  · intro hb; exact ⟨.procedure, by simp [Legit], rfl, hb⟩

def rIndep : Rec := ⟨fun s => s = .indep, False, False⟩
def rIndepForced : Rec := ⟨fun s => s = .indep ∨ s = .force, False, False⟩
def rOthers : Rec := ⟨fun s => s = .othersWill, True, False⟩

/-- T_N binds with no act of the party; T_S does not. -/
theorem tn_binds_without_act :
    Binding .TN rIndep ∧ ¬ Binding .TS rIndep ∧
      ¬ (rIndep.present .promise ∨ rIndep.present .procedure ∨ rIndep.present .joined) := by
  refine ⟨⟨.indep, by simp [Legit], rfl⟩, ?_, by simp [rIndep]⟩
  rintro ⟨s, hs, hp⟩
  simp only [rIndep] at hp
  subst hp
  simp [Legit] at hs

/-- The same enforced obligation is coercion under T_S and legitimate under T_N. -/
theorem classification_splits : Imposed .TS rIndepForced ∧ ¬ Imposed .TN rIndepForced := by
  refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun h => h.2 ⟨.indep, by simp [Legit], Or.inl rfl⟩⟩
  rintro ⟨s, hs, hp⟩
  simp only [rIndepForced] at hp
  rcases hp with rfl | rfl <;> simp [Legit] at hs

/-- Others' shared will alone is imposition under both theories, even when i recognises it. -/
theorem others_will_imposed : ∀ T, Imposed T rOthers := by
  intro T
  refine ⟨Or.inl rfl, ?_⟩
  rintro ⟨s, hs, hp⟩
  simp only [rOthers] at hp
  subst hp
  cases T <;> simp [Legit] at hs

/-! ### B2. Procedures: prior acceptance vs acceptance of each decision -/

/-- A procedure (constitution): a rule from votes to an output, and the scope accepted with it. -/
structure Proc (ι V C : Type*) where
  rule : (ι → V) → C
  scope : Set C

variable {ι V C : Type*}

/-- Bound by prior acceptance of the procedure (T_S source `procedure`). -/
def BoundPrior (accP : ι → Prop) (P : Proc ι V C) (v : ι → V) (i : ι) : Prop :=
  accP i ∧ P.rule v ∈ P.scope

/-- Bound by acceptance of each decision. -/
def BoundEach (acc : ι → C → Prop) (P : Proc ι V C) (v : ι → V) (i : ι) : Prop :=
  acc i (P.rule v)

/-- If accepting a decision is voting for it, per-decision binding of everyone is unanimity on
the output: the procedure adds nothing. Immediate. -/
theorem per_decision_is_unanimity (P : Proc ι C C) (v : ι → C) :
    (∀ i, BoundEach (fun i c => v i = c) P v i) ↔ ∀ i, v i = P.rule v := Iff.rfl

/-- Majority of three. -/
def maj (v : Fin 3 → Bool) : Bool := (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

def majP : Proc (Fin 3) Bool Bool := ⟨maj, Set.univ⟩
def votes : Fin 3 → Bool := ![true, true, false]

/-- Prior acceptance binds the dissenter (party 2 voted false; output true); per-decision
acceptance does not. -/
theorem prior_binds_dissenter :
    majP.rule votes = true ∧ votes 2 = false ∧
      BoundPrior (fun _ => True) majP votes 2 ∧
      ¬ BoundEach (fun i c => votes i = c) majP votes 2 := by
  refine ⟨rfl, rfl, ⟨trivial, Set.mem_univ _⟩, ?_⟩
  simp [BoundEach, majP, votes, maj]

/-- Scope: an output outside the accepted scope does not bind, even with acceptance (ultra vires);
an in-scope output binds without acceptance of it. -/
theorem scope_matters :
    ¬ BoundPrior (fun _ => True) (⟨maj, {false}⟩ : Proc (Fin 3) Bool Bool) votes 2 ∧
      BoundPrior (fun _ => True) (⟨maj, {true}⟩ : Proc (Fin 3) Bool Bool) votes 2 := by
  refine ⟨?_, ⟨trivial, ?_⟩⟩
  · rintro ⟨_, h⟩
    simp [votes, maj] at h
  · simp [votes, maj]

/-- (f) No acceptance of the procedure, no prior binding. -/
theorem prior_needs_acceptance : ¬ BoundPrior (fun _ => False) majP votes 2 := fun h => h.1

/-- Unity of binding without T_N: every member is bound to every in-scope output iff every member
accepted the procedure (given some in-scope output exists). -/
theorem unity_iff_all_accepted (accP : ι → Prop) (P : Proc ι V C)
    (hne : ∃ v, P.rule v ∈ P.scope) :
    (∀ v, P.rule v ∈ P.scope → ∀ i, BoundPrior accP P v i) ↔ ∀ i, accP i := by
  constructor
  · intro h i
    obtain ⟨v, hv⟩ := hne
    exact (h v hv i).1
  · intro h v hv i
    exact ⟨h i, hv⟩

/-- Authority (26.DEF1) is the procedure "whatever the leader votes". -/
def authority (leader : ι) : Proc ι V V := ⟨fun v => v leader, Set.univ⟩

theorem authority_binds (leader i : ι) (v : ι → V) :
    BoundPrior (fun _ => True) (authority leader) v i := ⟨trivial, Set.mem_univ _⟩

end Agree.Collective
