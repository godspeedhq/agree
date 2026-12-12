/-
Stage 109. The changing-parties matrix: the seven cases of stage 107 (join, leave, temporary
absence, ceasing to exist, split, merge, role change) against identity, agreement, authority,
knowledge, entitlement, obligation and commitment. Integration layer over `Membership`,
`AttitudeBond` and `Common`; no new primitive.

What is data and what is derived. The presence record `Pres`, the role assignment `Org.role`,
the succession relation `R` and the heir rules are free data; `MemberDuty` and `RoleAuth` are
defined from presence and role by construction. Results below are derived given those data.
"Ceasing to exist" is not a primitive either: `Dead` is the conjunction of permanent absence and
performing no further act, so anything proved about the dead holds for any permanently absent,
permanently silent party.

Tags in docstrings follow the notes: [immediate], [by construction], [elementary], [general],
[model].

Labels: the docstring labels MX.* below are internal to this file. The log's labels are 109.THM6–14
and 109.CEX4–10 (notes/109; cross-reference by theorem name in notes/110).
-/
import Mathlib
import Agree.Membership
import Agree.Common

namespace Agree.MembershipMatrix

open Set
open Agree.Membership
open Agree.WillOrders (within Will2)
open Agree.AttitudeBond (World Bound Mode PAct OutIn okV okV_ok Intends Fulfils Ext Creates
  promiser_cannot_exit bound_persist claim_iff_bound frameAt ext_terminates univ_not_within phi)

variable {ι X : Type*}

/-! ## 1. Agreement: present-set agreement reads only the present set and the present wills -/

/-- MX.THM1 [immediate; by construction]. Present-group agreement at t depends only on who is
present at t and on their wills at t. So for agreement at a time, ceasing to exist, leaving and
temporary absence are the same event: exit from the present set. -/
theorem jconAt_congr (Pres Pres' : ℕ → Set ι) (L L' : ι → ℕ → Set X) (t : ℕ)
    (hP : Pres t = Pres' t) (hL : ∀ i ∈ Pres t, L i t = L' i t) :
    JConAt Pres L t ↔ JConAt Pres' L' t := by
  unfold JConAt JCon
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i hi => ?_⟩
    rw [← hP] at hi
    show x ∈ L' i t
    rw [← hL i hi]
    exact hx i hi
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i hi => ?_⟩
    show x ∈ L i t
    rw [hL i hi]
    exact hx i (hP ▸ hi)

/-! ## 2. Ceasing to exist -/

/-- Ceasing to exist at t, as far as it is representable over a fixed universe: absent from t
on, and performing no act from t on. Not a primitive: a definition over `Pres` and the act
record. -/
def Dead (Pres : ℕ → Set ι) (w : World ι X) (i : ι) (t : ℕ) : Prop :=
  ∀ u, t ≤ u → i ∉ Pres u ∧ actor (w.h u) ≠ some i

/-- MX.THM2 [general; from 101.THM9]. The dead promiser's bond. Outside `cont`, a bond held by a
party that has ceased to exist persists for ever unless the promisee releases it or the content
is realised. No hypothesis on permitted revocation is needed: revocation is the promiser's act,
and the dead perform none. -/
theorem dead_promiser_bond (m : Mode) (hm : m ≠ .cont) (N : AttitudeBond.Norm ι)
    (Pres : ℕ → Set ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (hd : Dead Pres w x t) (hb : Bound m N w x y φ t)
    (hn : ∀ u, t ≤ u → w.h u ≠ .release y x φ ∧ ¬ OutIn w φ u) :
    ∀ k, Bound m N w x y φ (t + k) := fun k =>
  bound_persist m hm N w x y φ t hb k fun u h1 _ => by
    rintro (⟨h, -⟩ | ⟨-, h, -⟩ | h)
    · exact (hn u h1).1 h
    · exact (hd u h1).2 (by rw [h]; rfl)
    · exact (hn u h1).2 h

/-- Fulfilment by a promiser who is present at the time. -/
def FulfilsPresent (m : Mode) (N : AttitudeBond.Norm ι) (Pres : ℕ → Set ι) (w : World ι X)
    (x y : ι) (φ : Set X) (t : ℕ) : Prop :=
  Fulfils m N w x y φ t ∧ x ∈ Pres t

/-- MX.THM3 [immediate; by construction]. A dead promiser never fulfils as a present party. -/
theorem dead_never_fulfils_present (m : Mode) (N : AttitudeBond.Norm ι) (Pres : ℕ → Set ι)
    (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) (hd : Dead Pres w x t) :
    ∀ u, t ≤ u → ¬ FulfilsPresent m N Pres w x y φ u :=
  fun u hu h => (hd u hu).1 h.2

/-- Self-binding open to all; clean start; no revocation (two parties). -/
def nE2 : AttitudeBond.Norm (Fin 2) := ⟨fun _ => univ, False, False⟩

/-- Party 0 promises party 1 at time 0 and then ceases to exist; `true` is realised at time 2. -/
def wDie : World (Fin 2) Bool where
  L := fun _ _ => univ
  K := fun _ _ => ∅
  M := fun _ _ => ∅
  h := fun t => if t = 0 then .promise 0 1 {true} else .noop
  vd := fun _ => okV
  out := fun t => if t = 2 then some true else none

/-- Party 0 is present only at time 0. -/
def presDie : ℕ → Set (Fin 2) := fun t => if t = 0 then univ else {1}

theorem wDie_bound1 : Bound .ext nE2 wDie 0 1 {true} 1 :=
  Or.inl ⟨⟨by simp [wDie], okV_ok⟩, mem_univ _, fun h => absurd rfl h⟩

/-- MX.CEX1 [model]. The dead promiser's bond is discharged by the outcome. The promiser 0 has
ceased to exist from time 1; the bond persists to time 2, is fulfilled at time 2 by the
realisation of `true`, and is gone at time 3. Fulfilment in 101's model is an outcome, not an act
of the promiser, so a bond whose bearer no longer exists can still be fulfilled (by anyone who
brings the content about) though never by the bearer. -/
theorem dead_promiser_discharged :
    Dead presDie wDie 0 1 ∧ Bound .ext nE2 wDie 0 1 {true} 2 ∧
    Fulfils .ext nE2 wDie 0 1 {true} 2 ∧ (0 : Fin 2) ∉ presDie 2 ∧
    ¬ Bound .ext nE2 wDie 0 1 {true} 3 := by
  have hd : Dead presDie wDie 0 1 := fun u hu => by
    have : u ≠ 0 := by omega
    simp [presDie, wDie, this, actor]
  have hb2 : Bound .ext nE2 wDie 0 1 {true} 2 :=
    promiser_cannot_exit .ext (by decide) nE2 (fun h => h) wDie 0 1 {true} 1 1 wDie_bound1
      fun u h1 h2 => by
        obtain rfl : u = 1 := by omega
        exact ⟨by simp [wDie], by simp [OutIn, wDie]⟩
  have ho : OutIn wDie {true} 2 := ⟨true, by simp [wDie], rfl⟩
  refine ⟨hd, hb2, ⟨hb2, ho⟩, by simp [presDie], ?_⟩
  refine ext_terminates .ext nE2 wDie 0 1 {true} 2 (Or.inr (Or.inr ho)) ?_
  rintro ⟨⟨h, -⟩, -⟩
  simp [wDie] at h

/-- MX.THM4 [general; from 107.THM3]. The dead promisee's claim (Hohfeld correlative) persists
for ever outside `cont`, without permitted revocation and without realisation of the content. It
is a claim that nobody can release (the clause "nobody can release" holds by construction of
`Dead`, audit N20). -/
theorem dead_claim_persists (m : Mode) (hm : m ≠ .cont) (N : AttitudeBond.Norm ι) (hrv : ¬ N.rv)
    (Pres : ℕ → Set ι) (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ)
    (hd : Dead Pres w y t) (hb : Bound m N w x y φ t) (hno : ∀ u, t ≤ u → ¬ OutIn w φ u) :
    ∀ k, Hohfeld.Claim (frameAt m N w (t + k)) y x φ := fun k =>
  (claim_iff_bound m N w x y φ (t + k)).2
    (orphan_bond m hm N hrv w x y φ t hb (fun u h => (hd u h).2) hno k)

/-- Party 0 promises 1 at time 0; party 1, never present, releases at time 1. -/
def wRel : World (Fin 2) Bool where
  L := fun _ _ => univ
  K := fun _ _ => ∅
  M := fun _ _ => ∅
  h := fun t => if t = 0 then .promise 0 1 {true} else if t = 1 then .release 1 0 {true}
    else .noop
  vd := fun _ => okV
  out := fun _ => none

/-- Only party 0 is ever present. -/
def presOut : ℕ → Set (Fin 2) := fun _ => {0}

/-- MX.CEX2 [model]. Dead and gone differ for entitlement, not for agreement. Party 1 is never
present, yet it releases the bond at time 1 and the bond ends: acts are not gated by presence.
A dead party, by definition, could not. With the same presence record, present-group agreement
is the same whether 1 has left or has ceased to exist (`jconAt_congr`). -/
theorem dead_vs_left :
    (∀ u, (1 : Fin 2) ∉ presOut u) ∧ Bound .ext nE2 wRel 0 1 {true} 1 ∧
    ¬ Bound .ext nE2 wRel 0 1 {true} 2 ∧ ¬ Dead presOut wRel 1 0 := by
  refine ⟨fun u => by simp [presOut], Or.inl ⟨⟨by simp [wRel], okV_ok⟩, mem_univ _,
    fun h => absurd rfl h⟩, ?_, fun hd => (hd 1 (by omega)).2 (by simp [wRel, actor])⟩
  refine ext_terminates .ext nE2 wRel 0 1 {true} 1 (Or.inl ⟨by simp [wRel], okV_ok⟩) ?_
  rintro ⟨⟨h, -⟩, -⟩
  simp [wRel] at h

/-! ## 3. Authority: role authority reads presence and the role assignment -/

/-- MX.THM5 [immediate; by construction]. Leaving (or absence, or ceasing to exist) ends role
authority at once; a present party has the authority of a role exactly when it is assigned the
role. So joining into a role confers its authority on arrival. -/
theorem roleAuth_presence {R : Type*} (O : Org ι X R) (r : R) (i : ι) (t : ℕ) :
    (i ∉ O.pres t → ¬ RoleAuth O r i t) ∧
      (i ∈ O.pres t → (RoleAuth O r i t ↔ O.role t i = r)) :=
  ⟨fun h ha => h ha.1, fun h => ⟨fun ha => ha.2, fun hr => ⟨h, hr⟩⟩⟩

/-- MX.THM5b [immediate; by construction]. The dead hold no role authority. -/
theorem dead_no_roleAuth {R : Type*} (O : Org ι X R) (r : R) (i : ι) (t : ℕ)
    (hd : Dead O.pres O.w i t) : ∀ u, t ≤ u → ¬ RoleAuth O r i u :=
  fun u hu h => (hd u hu).1 h.1

/-- MX.THM5c [immediate; by construction]. One role per party at a time: `Org.role` is a
function. A merged holder cannot hold both predecessors' distinct roles in this model. -/
theorem roleAuth_unique {R : Type*} (O : Org ι X R) {r r' : R} {i : ι} {t : ℕ}
    (h : RoleAuth O r i t) (h' : RoleAuth O r' i t) : r = r' :=
  h.2.symm.trans h'.2

/-- The chair (party 0) is absent at time 1 only; the role assignment never changes. -/
def orgAbs : Org (Fin 3) Bool Bool :=
  ⟨fun t => if t = 1 then {1, 2} else univ, fun _ i => decide (i = 0), wDep⟩

/-- MX.CEX3 [model]. Temporary absence suspends role authority and leaves the role vacant: the
chair has authority at 0, nobody has it at 1, and the chair has it again at 2. That absence
suspends authority (rather than leaving it with the absent holder, or passing it to a deputy) is
fixed by `RoleAuth`'s presence clause, a definitional choice. -/
theorem absence_suspends_authority :
    RoleAuth orgAbs true 0 0 ∧ (¬ ∃ i, RoleAuth orgAbs true i 1) ∧ RoleAuth orgAbs true 0 2 := by
  refine ⟨by simp [RoleAuth, orgAbs], ?_, by simp [RoleAuth, orgAbs]⟩
  rintro ⟨i, hp, hr⟩
  fin_cases i <;> simp [orgAbs] at hp hr

/-! ## 4. Knowledge: common knowledge of a group, under joining and leaving -/

section Knowledge

variable {Ω D : Type*}

theorem E_subgroup (π : ι → Ω → D) {S T : Set ι} (h : T ⊆ S) {ψ ψ' : Set Ω} (hψ : ψ ⊆ ψ') :
    Common.E (fun i : S => π i) ψ ⊆ Common.E (fun i : T => π i) ψ' :=
  fun _ hω i ω' e => hψ (hω ⟨i, h i.2⟩ ω' e)

theorem eit_subgroup (π : ι → Ω → D) {S T : Set ι} (h : T ⊆ S) (φ : Set Ω) :
    ∀ n, Common.Eit (fun i : S => π i) φ n ⊆ Common.Eit (fun i : T => π i) φ n
  | 0 => E_subgroup π h subset_rfl
  | n + 1 => E_subgroup π h (eit_subgroup π h φ n)

/-- MX.THM6 [elementary]. Leaving (or absence, or death) cannot destroy common knowledge among
those who remain: common knowledge in a group implies common knowledge in every subgroup. -/
theorem ck_subgroup (π : ι → Ω → D) {S T : Set ι} (h : T ⊆ S) (φ : Set Ω) :
    Common.CK (fun i : S => π i) φ ⊆ Common.CK (fun i : T => π i) φ :=
  fun _ hω n => eit_subgroup π h φ n (hω n)

end Knowledge

/-- Party 0 sees the state; party 1 sees nothing. -/
def kpi : Fin 2 → Bool → Bool := fun i ω => if i = 0 then ω else false

/-- MX.CEX4 [model]. Joining can destroy common knowledge. With only party 0 present, `true` is
common knowledge at state `true`; once party 1, whose partition does not distinguish the states,
joins, it is not even mutual knowledge. Common knowledge of the present group is not monotone
under joining (107.ARG2, now proved). -/
theorem ck_join_fails :
    true ∈ Common.CK (fun i : ({0} : Set (Fin 2)) => kpi i) {true} ∧
    true ∉ Common.CK (fun i : (univ : Set (Fin 2)) => kpi i) {true} := by
  constructor
  · have hT : ({true} : Set Bool) ⊆ Common.E (fun i : ({0} : Set (Fin 2)) => kpi i) {true} := by
      intro ω hω i ω' e
      have hi : (i : Fin 2) = 0 := i.2
      simp [kpi, hi] at e
      rw [e]; exact hω
    exact (Common.transparent_iff_ck _ _).1 hT (mem_singleton true)
  · intro h
    have h0 : true ∈ Common.E (fun i : (univ : Set (Fin 2)) => kpi i) {true} := h 0
    have := h0 ⟨1, mem_univ _⟩ false (by simp [kpi])
    simp at this

/-! ## 5. Entitlement -/

/-- MX.THM7 [general; from 107.THM4]. Joining confers no claim. From a clean start, `y` holds a
claim against `x` to φ only if `x` itself promised `y`. Presence is not an input. -/
theorem no_claim_without_act (m : Mode) (N : AttitudeBond.Norm ι) (hpre : ¬ N.pre)
    (w : World ι X) (x y : ι) (φ : Set X) (hno : ∀ s, w.h s ≠ .promise x y φ) :
    ∀ t, ¬ Hohfeld.Claim (frameAt m N w t) y x φ := fun t h =>
  no_inheritance_without_act m N hpre w x y φ hno t ((claim_iff_bound m N w x y φ t).1 h)

/-- MX.THM7b [immediate; by construction]. Claims follow the party, not the role: two
organisations with the same act record give every party the same claims. -/
theorem claim_role_invariant {R : Type*} (m : Mode) (N : AttitudeBond.Norm ι) (O O' : Org ι X R)
    (hw : O.w = O'.w) (x y : ι) (φ : Set X) (t : ℕ) :
    Hohfeld.Claim (frameAt m N O.w t) y x φ ↔ Hohfeld.Claim (frameAt m N O'.w t) y x φ := by
  rw [hw]

/-- Release after promisee fission, read "by any carrier": some carrier of `y`'s claim releases. -/
def RelAny (H : ι → ι → Prop) (y : ι) (rel : ι → Prop) : Prop := ∃ j, H y j ∧ rel j

/-- Release read "by every carrier". -/
def RelAll (H : ι → ι → Prop) (y : ι) (rel : ι → Prop) : Prop := ∀ j, H y j → rel j

/-- MX.THM8 [elementary]. With exactly one carrier of the claim, the two release readings agree. -/
theorem relAny_iff_relAll_of_unique (H : ι → ι → Prop) (y : ι) (rel : ι → Prop)
    (hu : ∃! j, H y j) : RelAny H y rel ↔ RelAll H y rel := by
  obtain ⟨j, hj, hu⟩ := hu
  constructor
  · rintro ⟨k, hk, hr⟩ l hl
    rw [hu l hl, ← hu k hk]; exact hr
  · intro h; exact ⟨j, hj, h j hj⟩

/-- MX.CEX5 [model] (107.OPEN2, promisee fission). The promisee 0 splits into 1 and 2, and only 1
releases. Under duplication of the claim, release by any carrier holds and release by every
carrier fails, so whether the claim survives needs a further rule. Under designation the readings
agree (one releases, or nobody who carries does). Under extinction nobody holds the claim: "any"
fails and "every" holds vacuously. -/
theorem promisee_fission :
    SplitsAt splitR 0 ∧
    (RelAny splitR 0 (· = 1) ∧ ¬ RelAll splitR 0 (· = 1)) ∧
    (RelAny toOne 0 (· = 1) ∧ RelAll toOne 0 (· = 1)) ∧
    (¬ RelAny toTwo 0 (· = 1) ∧ ¬ RelAll toTwo 0 (· = 1)) ∧
    (¬ RelAny noHeir 0 (· = 1) ∧ RelAll noHeir 0 (· = 1)) := by
  refine ⟨(split_rules).1, ⟨⟨1, ⟨rfl, Or.inl rfl⟩, rfl⟩, fun h => ?_⟩,
    ⟨⟨1, ⟨rfl, rfl⟩, rfl⟩, fun j hj => hj.2⟩, ⟨?_, fun h => ?_⟩,
    ⟨fun ⟨_, h, _⟩ => h, fun _ h => h.elim⟩⟩
  · have := h 2 ⟨rfl, Or.inr rfl⟩; exact absurd this (by decide)
  · rintro ⟨j, ⟨-, rfl⟩, h⟩; exact absurd h (by decide)
  · have := h 2 ⟨rfl, rfl⟩; exact absurd this (by decide)

/-- Claims carried under heir rule `H`: every claim of every predecessor. -/
def HoldsClaimH {A : Type*} (H : ι → ι → Prop) (owed : ι → Set (Set A)) (j : ι) : Set (Set A) :=
  {ψ | ∃ i, H i j ∧ ψ ∈ owed i}

/-- Before the merger, 0 is owed `true` and 1 is owed `false` (by different debtors). -/
def owed3 : Fin 3 → Set (Set Bool) :=
  fun i => if i = 0 then {{true}} else if i = 1 then {{false}} else ∅

/-- MX.CEX6 [model; by construction of `HoldsClaimH`]. Under a merger, claims accumulate while
duties conflict. Every total heir rule within `mergeR` gives the merged holder both claims, to
`true` and to `false`, which is no incoherence (different debtors owe them), while the same
holder's carried duties (107.CEX6) are jointly unsatisfiable. -/
theorem merge_claims_accumulate :
    ∀ H, HeirRule mergeR H → TotalHeir mergeR H →
      {true} ∈ HoldsClaimH H owed3 2 ∧ {false} ∈ HoldsClaimH H owed3 2 ∧
        Carried H duty3 2 = ∅ := by
  intro H hH ht
  obtain ⟨he, hc⟩ := (merge_conflict).2.2.2 H hH ht
  subst he
  exact ⟨⟨0, ⟨Or.inl rfl, rfl⟩, by simp [owed3]⟩, ⟨1, ⟨Or.inr rfl, rfl⟩, by simp [owed3]⟩, hc⟩

/-! ## 6. Commitment as attitude -/

/-- Holder 0 intends `true` before the split; successor 1 keeps the intention, successor 2 does
not. -/
def wSplitK : World (Fin 3) Bool where
  L := fun _ _ => univ
  K := fun i _ => if i = 2 then univ else within phi
  M := fun _ _ => ∅
  h := fun _ => .noop
  vd := fun _ => okV
  out := fun _ => none

/-- MX.CEX7 [model] (107.ARG3, now proved for the attitude half). After a split, the
successors' second-order wills need not match each other or the predecessor's: the predecessor
intends `true`, one successor intends it and the other does not. Neither "the intention passes
to every successor" nor "it passes to none" holds in general; the attitude has no heir rule,
each holder has its own. -/
theorem split_attitudes_diverge :
    SplitsAt splitR 0 ∧ Intends wSplitK 0 phi 0 ∧ Intends wSplitK 1 phi 1 ∧
      ¬ Intends wSplitK 2 phi 1 := by
  refine ⟨(split_rules).1, by simp [Intends, wSplitK], by simp [Intends, wSplitK], fun h => ?_⟩
  have : (univ : Set Bool) ∈ within phi := h (by simp [wSplitK])
  exact univ_not_within this

/-- MX.THM9 [elementary]. Intending two contents is intending their intersection. -/
theorem intends_both_iff (w : World ι X) (j : ι) (φ ψ : Set X) (t : ℕ) :
    Intends w j φ t ∧ Intends w j ψ t ↔ Intends w j (φ ∩ ψ) t := by
  have : within (φ ∩ ψ) = within φ ∩ within ψ := by
    ext L; simp [within, subset_inter_iff]
  simp only [Intends, this, subset_inter_iff]

/-- MX.THM9b [elementary]. A merged holder that intends both of two disjoint duties (107.CEX6)
allows only the empty first-order will: it can hold both commitments as attitudes only by
willing no outcome at all. -/
theorem merged_intends_conflict (w : World ι Bool) (j : ι) (t : ℕ) :
    Intends w j {true} t ∧ Intends w j {false} t ↔ w.K j t ⊆ {∅} := by
  rw [intends_both_iff]
  have h1 : ({true} : Set Bool) ∩ {false} = ∅ := by ext b; cases b <;> simp
  have h2 : within (∅ : Set Bool) = {∅} := by
    ext L; simp [within, subset_empty_iff]
  simp only [Intends, h1, h2]

end Agree.MembershipMatrix
