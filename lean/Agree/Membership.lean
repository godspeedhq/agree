/-
Stage 107. Changing parties: joining, leaving, temporary absence, ceasing to exist, splitting,
merging and role change (81.OPEN1; the "fixed populations" scope boundary of CORE).

Setting.
* A fixed universe `ι` of possible parties and a time-indexed present set `Pres : ℕ → Set ι`.
  Agreement at t is joint consistency over the parties present at t (`JCon`). Joining is entering
  `Pres`, leaving is exiting it. No new primitive: `JCon S P` is 98's `JointConsistent` of the
  profile restricted to `S`, or of the profile with absent parties given the neutral will.
* Obligations are 101's `AttitudeBond.Bound`, which has no population argument: presence is not
  an input to the bond, and departure is not an extinguishing event.
* Splitting and merging need a succession relation `R : ι → ι → Prop` ("holder j at t+1
  continues holder i at t"), which is new identity structure. 81's re-identifications are the
  case where `R` is the graph of a permutation; join/leave without renaming is the case where `R`
  lies inside the identity. Which successors carry an obligation is a further choice, an *heir
  rule* `H ⊆ R`. Among total heir rules that choice is forced exactly when `R` has no splits;
  once extinction (a non-total rule) is allowed, carry vs extinguish is a choice at every
  nonempty `R` (stage 109, `heir_choice_iff_nonempty`).
* Role change: a time-indexed role assignment kept separate from the bond record.

Tags in docstrings follow the notes: [immediate], [by construction], [elementary], [general],
[model].
-/
import Mathlib
import Agree.AgreementLayers
import Agree.Persistence
import Agree.AttitudeBond

namespace Agree.Membership

open Set
open Agree.AttitudeBond (World Bound Mode PAct OutIn okV okV_ok promiser_cannot_exit
  bound_traces claim_iff_bound frameAt)

variable {ι X : Type*}

/-! ## 1. Agreement over the present parties -/

/-- Joint consistency of the parties in `S` (the present set at a time). -/
def JCon (S : Set ι) (P : Profile ι X) : Prop := ∃ x, ∀ i ∈ S, x ∈ P i

/-- M.THM1a [immediate]. With everyone present, `JCon` is 98's root. -/
theorem jcon_univ_iff (P : Profile ι X) : JCon univ P ↔ AgreementLayers.JointConsistent P := by
  rw [AgreementLayers.jc_iff_exists]; simp [JCon]

/-- M.THM1b [elementary]. `JCon S` is 98's root applied to the parties of `S` as an index type:
the present-set filter is the existing fixed-universe notion on a smaller universe. -/
theorem jcon_iff_subtype (S : Set ι) (P : Profile ι X) :
    JCon S P ↔ AgreementLayers.JointConsistent (fun i : S => P i) := by
  rw [AgreementLayers.jc_iff_exists]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, fun i => hx i i.2⟩
  · rintro ⟨x, hx⟩; exact ⟨x, fun i hi => hx ⟨i, hi⟩⟩

/-- Absent parties given the neutral will (every outcome accepted). -/
def fill (S : Set ι) (P : Profile ι X) : Profile ι X := fun i => {x | i ∈ S → x ∈ P i}

/-- M.THM1c [immediate]. `JCon S` is 98's root on the whole universe with absent parties made
neutral: at a time, joint consistency cannot tell absence from neutral presence (cf.
`abstention_is_neutrality`). -/
theorem jcon_iff_fill (S : Set ι) (P : Profile ι X) :
    JCon S P ↔ AgreementLayers.JointConsistent (fill S P) := by
  rw [AgreementLayers.jc_iff_exists]; simp [JCon, fill]

/-- M.THM1d [elementary]. Present-set agreement is persistence-free when the re-identification
carries presence with it. -/
theorem jcon_relabel (σ : Equiv.Perm ι) (S : Set ι) (P : Profile ι X) :
    JCon (σ ⁻¹' S) (fun i => P (σ i)) ↔ JCon S P := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun j hj => ?_⟩
    have := hx (σ.symm j) (by simpa using hj)
    simpa using this
  · rintro ⟨x, hx⟩; exact ⟨x, fun i hi => hx (σ i) hi⟩

/-- M.THM2a [elementary]. Leaving never destroys agreement among those who remain. -/
theorem jcon_anti {S T : Set ι} (h : T ⊆ S) {P : Profile ι X} (hS : JCon S P) : JCon T P := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨x, fun i hi => hx i (h hi)⟩

/-- Wills indexed by party and time. Present-set agreement at t. -/
def JConAt (Pres : ℕ → Set ι) (L : ι → ℕ → Set X) (t : ℕ) : Prop := JCon (Pres t) fun i => L i t

/-- Two constant, opposed wills. -/
def constW : Fin 2 → ℕ → Set Bool := fun i _ => if i = 0 then {true} else {false}

/-- Party 1 joins at time 1. -/
def presJoin : ℕ → Set (Fin 2) := fun t => if t = 0 then {0} else univ

/-- Party 1 leaves at time 1. -/
def presLeave : ℕ → Set (Fin 2) := fun t => if t = 0 then univ else {0}

theorem constW_not_univ (t : ℕ) : ¬ JCon (univ : Set (Fin 2)) fun i => constW i t := by
  rintro ⟨x, hx⟩
  have h0 := hx 0 (mem_univ _)
  have h1 := hx 1 (mem_univ _)
  simp [constW] at h0 h1
  rw [h0] at h1
  exact Bool.noConfusion h1

theorem constW_zero (t : ℕ) : JCon ({0} : Set (Fin 2)) fun i => constW i t :=
  ⟨true, fun i hi => by rw [mem_singleton_iff.1 hi]; simp [constW]⟩

/-- M.CEX1 [model]. With every will constant (nobody narrows or widens), a joiner ends agreement
and a leaver creates it. Joint consistency of the present group is not monotone in membership,
and 58.THM1's "agreement endures" and 58.THM2's converse fail once the population varies. -/
theorem join_ends_leave_creates :
    (∀ i t, constW i t = constW i (t + 1)) ∧
    (JConAt presJoin constW 0 ∧ ¬ JConAt presJoin constW 1) ∧
    (¬ JConAt presLeave constW 0 ∧ JConAt presLeave constW 1) := by
  refine ⟨fun _ _ => rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [JConAt, presJoin] using constW_zero 0
  · simpa [JConAt, presJoin] using constW_not_univ 1
  · simpa [JConAt, presLeave] using constW_not_univ 0
  · simpa [JConAt, presLeave] using constW_zero 1

/-- M.THM2b [general]. 58.THM1 for a variable population. If the stayers do not narrow and every
joiner accepts the agreed outcome `x` on arrival, `x` stays agreed by whoever is present.
Leavers need no condition. -/
theorem covenant_endures_pop (Pres : ℕ → Set ι) (L : ι → ℕ → Set X) {s : ℕ} {x : X}
    (hnn : ∀ t i, s ≤ t → i ∈ Pres t → i ∈ Pres (t + 1) → L i t ⊆ L i (t + 1))
    (hx : ∀ i ∈ Pres s, x ∈ L i s)
    (hjoin : ∀ t i, s ≤ t → i ∈ Pres (t + 1) → i ∉ Pres t → x ∈ L i (t + 1)) :
    ∀ t, s ≤ t → ∀ i ∈ Pres t, x ∈ L i t := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => exact hx
  | succ t hst ih =>
    intro i hi
    by_cases hp : i ∈ Pres t
    · exact hnn t i hst hp hi (ih i hp)
    · exact hjoin t i hst hi hp

/-- M.THM2c [general]. 58.THM2 for a variable population. If present-group agreement ends, some
party present afterwards either narrowed or has just joined. Leaving is never the cause. -/
theorem end_needs_narrowing_or_joining (Pres : ℕ → Set ι) (L : ι → ℕ → Set X) {t : ℕ}
    (ha : JConAt Pres L t) (hn : ¬ JConAt Pres L (t + 1)) :
    ∃ i ∈ Pres (t + 1), i ∉ Pres t ∨ ¬ L i t ⊆ L i (t + 1) := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := ha
  exact hn ⟨x, fun i hi => (h i hi).2 (hx i (h i hi).1)⟩

/-! ## 2. Temporary absence, leaving, ceasing to exist -/

/-- Party 1 is absent at time 1 and returns at time 2. -/
def absentPres : ℕ → Set (Fin 2) := fun t => if t = 1 then {0} else univ

/-- Party 1 leaves at time 1 for good. -/
def leftPres : ℕ → Set (Fin 2) := fun t => if t = 0 then univ else {0}

/-- The present sets up to time n (nothing recorded afterwards). -/
def upTo (n : ℕ) (Pres : ℕ → Set ι) : ℕ → Set ι := fun u => if u ≤ n then Pres u else ∅

/-- M.CEX2 [model]. Temporary absence and leaving have the same presence record up to the time of
absence; they differ only in the future. -/
theorem absence_leaving_same_record :
    upTo 1 absentPres = upTo 1 leftPres ∧ (1 : Fin 2) ∈ absentPres 2 ∧
      ∀ u, 1 ≤ u → (1 : Fin 2) ∉ leftPres u := by
  refine ⟨?_, by simp [absentPres], fun u hu => ?_⟩
  · funext u
    rcases u with _ | _ | u <;> simp [upTo, absentPres, leftPres]
  · have : u ≠ 0 := by omega
    simp [leftPres, this]

/-- M.CEX2' [model; Padoa]. "Party 1 will return" is not a function of the presence record up to
the time of absence. So absence vs leaving, if it must be settled at the time (for example to
decide whether membership duties continue), needs a further datum: an act (resignation, leave of
absence) or a status. -/
theorem absence_vs_leaving_padoa :
    ¬ ∃ F : (ℕ → Set (Fin 2)) → Prop,
      ∀ Pres, (F (upTo 1 Pres) ↔ ∃ u, 1 < u ∧ (1 : Fin 2) ∈ Pres u) := by
  rintro ⟨F, hF⟩
  obtain ⟨he, h2, hl⟩ := absence_leaving_same_record
  have ha := (hF absentPres).2 ⟨2, by norm_num, h2⟩
  rw [he] at ha
  obtain ⟨u, hu, hmem⟩ := (hF leftPres).1 ha
  exact hl u (by omega) hmem

/-- The party performing an act. -/
def actor : PAct ι X → Option ι
  | .noop => none
  | .promise x _ _ => some x
  | .release y _ _ => some y
  | .revoke x _ _ => some x

/-- M.THM3 [general; from 101.THM14]. Orphaned bonds. If the promisee performs no act from t on
(it has ceased to exist, or never acts again), revocation is not permitted and the content is not
realised, the bond persists for ever (modes `ext`, `sinc`). Ceasing to exist is not an
extinguishing event for the bond; without a succession rule nobody can release it. -/
theorem orphan_bond (m : Mode) (hm : m ≠ .cont) (N : AttitudeBond.Norm ι) (hrv : ¬ N.rv)
    (w : World ι X) (x y : ι) (φ : Set X) (t : ℕ) (hb : Bound m N w x y φ t)
    (hgone : ∀ u, t ≤ u → actor (w.h u) ≠ some y) (hno : ∀ u, t ≤ u → ¬ OutIn w φ u) :
    ∀ k, Bound m N w x y φ (t + k) := fun k =>
  promiser_cannot_exit m hm N hrv w x y φ t k hb fun u h1 _ =>
    ⟨fun h => hgone u h1 (by rw [h]; rfl), hno u h1⟩

/-! ## 3. Departure and joining: what bonds do and do not follow membership -/

/-- Everyone may bind themselves; clean start; no revocation. -/
def nE : AttitudeBond.Norm (Fin 3) := ⟨fun _ => univ, False, False⟩

/-- Member 1 promises outsider 2 at time 0. -/
def wDep : World (Fin 3) Bool where
  L := fun _ _ => univ
  K := fun _ _ => ∅
  M := fun _ _ => ∅
  h := fun t => if t = 0 then .promise 1 2 {true} else .noop
  vd := fun _ => okV
  out := fun _ => none

/-- Members 0 and 1 until time 1; member 1 leaves at time 2. Party 2 is never a member. -/
def presDep : ℕ → Set (Fin 3) := fun t => if t ≤ 1 then {0, 1} else {0}

/-- A membership-attached duty ("members pay dues"): held exactly while present. -/
def MemberDuty (Pres : ℕ → Set ι) (i : ι) (t : ℕ) : Prop := i ∈ Pres t

theorem wDep_bound (k : ℕ) : Bound .ext nE wDep 1 2 {true} (1 + k) := by
  have h1 : Bound .ext nE wDep 1 2 {true} 1 :=
    Or.inl ⟨⟨by simp [wDep], okV_ok⟩, mem_univ _, fun h => absurd rfl h⟩
  refine promiser_cannot_exit .ext (by decide) nE (fun h => h) wDep 1 2 {true} 1 k h1
    fun u hu _ => ⟨?_, ?_⟩
  · have : u ≠ 0 := by omega
    simp [wDep, this]
  · simp [OutIn, wDep]

/-- M.CEX3 [model]. Departure, both ways. Member 1 leaves at time 2: its membership duty ends,
its bond to the outsider 2 persists, and so does the outsider's claim (Hohfeld correlative),
though 2 is never present. Departure changes participation; it extinguishes only what was held
through membership. -/
theorem departure_two_ways :
    MemberDuty presDep 1 1 ∧ (∀ u, 2 ≤ u → ¬ MemberDuty presDep 1 u) ∧
    (∀ u, (2 : Fin 3) ∉ presDep u) ∧
    (∀ u, 1 ≤ u → Bound .ext nE wDep 1 2 {true} u) ∧
    (∀ u, 1 ≤ u → Hohfeld.Claim (frameAt .ext nE wDep u) 2 1 {true}) := by
  refine ⟨by simp [MemberDuty, presDep], fun u hu => ?_, fun u => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · have : ¬ u ≤ 1 := by omega
    simp [MemberDuty, presDep, this]
  · by_cases h : u ≤ 1 <;> simp [presDep, h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu; exact wDep_bound k
  · rw [claim_iff_bound]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu; exact wDep_bound k

/-- M.THM4 [general; from 101.THM4]. No automatic inheritance. From a clean start, a party is
never bound to `y` to see to `φ` unless it itself performs the promise. Joining, or any other
change of presence, is not an input to the bond. -/
theorem no_inheritance_without_act (m : Mode) (N : AttitudeBond.Norm ι) (hpre : ¬ N.pre)
    (w : World ι X) (j y : ι) (φ : Set X) (hno : ∀ s, w.h s ≠ .promise j y φ) :
    ∀ t, ¬ Bound m N w j y φ t := by
  intro t hb
  obtain ⟨s, -, hc⟩ := bound_traces m N w j y φ hpre t hb
  exact hno s hc.1.1

/-- Member 0 promised outsider 2 at time 0; newcomer 1 joins at time 1 without an act. -/
def wPlain : World (Fin 3) Bool where
  L := fun _ _ => univ
  K := fun _ _ => ∅
  M := fun _ _ => ∅
  h := fun t => if t = 0 then .promise 0 2 {true} else .noop
  vd := fun _ => okV
  out := fun _ => none

/-- As `wPlain`, but the newcomer joins with assumption: it promises the same at time 1. -/
def wAssume : World (Fin 3) Bool where
  L := fun _ _ => univ
  K := fun _ _ => ∅
  M := fun _ _ => ∅
  h := fun t => if t = 0 then .promise 0 2 {true} else if t = 1 then .promise 1 2 {true} else .noop
  vd := fun _ => okV
  out := fun _ => none

/-- Newcomer 1 present from time 1. -/
def presNew : ℕ → Set (Fin 3) := fun t => if t = 0 then {0} else {0, 1}

/-- M.CEX4 [model]. Inheritance needs an act. Party 1 joins at time 1 (absent at 0, present at
1; one presence record `presNew` serves both worlds, since `Pres` is not part of `World`). Same
wills, same existing commitment of member 0: the newcomer is bound only where it joins with
assumption, while a membership-attached duty passes to it automatically on joining (that half is
[by construction]: `MemberDuty` is presence). Stage 109 replaced a tautological first conjunct
by the joining statement. -/
theorem inheritance_needs_assumption :
    ((1 : Fin 3) ∉ presNew 0 ∧ (1 : Fin 3) ∈ presNew 1) ∧ wPlain.L = wAssume.L ∧
    MemberDuty presNew 1 1 ∧
    (∀ t, ¬ Bound .ext nE wPlain 1 2 {true} t) ∧
    (∀ k, Bound .ext nE wAssume 1 2 {true} (2 + k)) := by
  refine ⟨by simp [presNew], rfl, by simp [MemberDuty, presNew], ?_, fun k => ?_⟩
  · refine no_inheritance_without_act .ext nE (fun h => h) wPlain 1 2 {true} fun s => ?_
    by_cases hs : s = 0 <;> simp [wPlain, hs]
  · have h2 : Bound .ext nE wAssume 1 2 {true} 2 :=
      Or.inl ⟨⟨by simp [wAssume], okV_ok⟩, mem_univ _, fun h => absurd rfl h⟩
    refine promiser_cannot_exit .ext (by decide) nE (fun h => h) wAssume 1 2 {true} 2 k h2
      fun u hu _ => ⟨?_, ?_⟩
    · have h0 : u ≠ 0 := by omega
      have h1 : u ≠ 1 := by omega
      simp [wAssume, h0, h1]
    · simp [OutIn, wAssume]

/-! ## 4. Succession: splitting and merging -/

/-- `R i j`: holder `j` at t+1 continues holder `i` at t. -/
def FunRel (R : ι → ι → Prop) : Prop := ∀ i j j', R i j → R i j' → j = j'
def CoFunRel (R : ι → ι → Prop) : Prop := ∀ i i' j, R i j → R i' j → i = i'
/-- A partial injection: no splits, no merges. -/
def PInj (R : ι → ι → Prop) : Prop := FunRel R ∧ CoFunRel R
def SplitsAt (R : ι → ι → Prop) (i : ι) : Prop := ∃ j j', R i j ∧ R i j' ∧ j ≠ j'
def MergesAt (R : ι → ι → Prop) (j : ι) : Prop := ∃ i i', R i j ∧ R i' j ∧ i ≠ i'

theorem funRel_iff (R : ι → ι → Prop) : FunRel R ↔ ∀ i, ¬ SplitsAt R i := by
  constructor
  · rintro hf i ⟨j, j', h1, h2, hne⟩; exact hne (hf i j j' h1 h2)
  · intro hs i j j' h1 h2
    by_contra hne; exact hs i ⟨j, j', h1, h2, hne⟩

/-- M.THM5a [immediate]. Partial injection = no split and no merge. -/
theorem pInj_iff (R : ι → ι → Prop) : PInj R ↔ (∀ i, ¬ SplitsAt R i) ∧ ∀ j, ¬ MergesAt R j := by
  rw [PInj, funRel_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro hc j ⟨i, i', h1, h2, hne⟩; exact hne (hc i i' j h1 h2)
  · intro hm i i' j h1 h2
    by_contra hne; exact hm j ⟨i, i', h1, h2, hne⟩

/-- Join/leave without renaming: those present at both times continue themselves. -/
def stay (S T : Set ι) : ι → ι → Prop := fun i j => i = j ∧ i ∈ S ∧ j ∈ T

/-- M.THM5b [elementary]. Join/leave is a partial injection; its domain is the stayers, so the
leavers are `S \ T` (no successor) and the joiners `T \ S` (no predecessor). -/
theorem stay_pInj (S T : Set ι) : PInj (stay S T) ∧
    ∀ i, ((∃ j, stay S T i j) ↔ i ∈ S ∩ T) ∧ ((∃ k, stay S T k i) ↔ i ∈ S ∩ T) := by
  refine ⟨⟨fun i j j' h1 h2 => h1.1.symm.trans h2.1, fun i i' j h1 h2 => h1.1.trans h2.1.symm⟩,
    fun i => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨j, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨i, rfl, h1, h2⟩
  · rintro ⟨k, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨i, rfl, h1, h2⟩

/-- M.THM5c [elementary]. Decomposition: every succession relation inside the identity is a
join/leave relation, with its own domain as the earlier and later present sets. -/
theorem sub_id_eq_stay (R : ι → ι → Prop) (hR : ∀ i j, R i j → i = j) :
    R = stay {i | R i i} {j | R j j} := by
  funext i j
  apply propext
  constructor
  · intro h
    obtain rfl := hR i j h
    exact ⟨rfl, h, h⟩
  · rintro ⟨rfl, h, -⟩; exact h

/-- M.THM5e [immediate] (stage 109, audit N18). The succession relation of a join/leave step
forgets the movers: `stay S T` depends only on the stayers `S ∩ T`. So the relation does not
record who joined or who left; joiners and leavers are read from the presence record, not from
the succession relation. -/
theorem stay_forgets_movers (S T : Set ι) : stay S T = stay (S ∩ T) (S ∩ T) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, ⟨h1, h2⟩, ⟨h1, h2⟩⟩
  · rintro ⟨rfl, ⟨h1, -⟩, ⟨-, h2⟩⟩; exact ⟨rfl, h1, h2⟩

/-- M.CEX5e [model] (stage 109). Two join/leave steps with different joiners have the same
succession relation: on two parties, "0 stays and 1 joins" and "0 stays, nobody joins" give one
relation. -/
theorem stay_movers_not_recoverable :
    stay ({0} : Set (Fin 2)) univ = stay {0} {0} ∧
      (univ \ ({0} : Set (Fin 2))) ≠ ({0} : Set (Fin 2)) \ {0} := by
  refine ⟨by rw [stay_forgets_movers, stay_forgets_movers]; simp, fun h => ?_⟩
  have : (1 : Fin 2) ∈ (univ \ ({0} : Set (Fin 2))) := by simp
  rw [h] at this
  simp at this

/-- 81's re-identification as a succession relation. -/
def permGraph (σ : Equiv.Perm ι) : ι → ι → Prop := fun i j => j = σ i

/-- M.THM5d [elementary]. A permutation graph is a total, surjective partial injection. -/
theorem permGraph_pInj (σ : Equiv.Perm ι) :
    PInj (permGraph σ) ∧ (∀ i, ∃ j, permGraph σ i j) ∧ ∀ j, ∃ i, permGraph σ i j :=
  ⟨⟨fun i j j' h1 h2 => h1.trans h2.symm, fun i i' j h1 h2 => σ.injective (h1.symm.trans h2)⟩,
    fun i => ⟨σ i, rfl⟩, fun j => ⟨σ.symm j, by simp [permGraph]⟩⟩

/-- An heir rule: which successors carry an earlier holder's obligations. -/
def HeirRule (R H : ι → ι → Prop) : Prop := ∀ i j, H i j → R i j

/-- The rule leaves no holder with successors orphaned. -/
def TotalHeir (R H : ι → ι → Prop) : Prop := ∀ i j, R i j → ∃ j', H i j'

/-- M.THM6a [elementary]. Without splits, the heir rule is forced: every total rule within `R`
is `R` itself. Merges create no choice. -/
theorem heir_unique (R H : ι → ι → Prop) (hf : FunRel R) (hH : HeirRule R H)
    (ht : TotalHeir R H) : H = R := by
  funext i j
  apply propext
  constructor
  · exact hH i j
  · intro h
    obtain ⟨j', hj'⟩ := ht i j h
    rw [hf i j j' h (hH i j' hj')]
    exact hj'

/-- M.THM6b [elementary]. A choice of heir rule arises exactly at splits: `R` has a split iff two
different total heir rules lie within it. -/
theorem split_iff_rule_choice (R : ι → ι → Prop) :
    (∃ i, SplitsAt R i) ↔
      ∃ H H', HeirRule R H ∧ TotalHeir R H ∧ HeirRule R H' ∧ TotalHeir R H' ∧ H ≠ H' := by
  constructor
  · rintro ⟨i, j, j', h1, h2, hne⟩
    refine ⟨R, fun k l => R k l ∧ ¬ (k = i ∧ l = j'), fun _ _ h => h,
      fun k l h => ⟨l, h⟩, fun _ _ h => h.1, fun k l hkl => ?_, fun heq => ?_⟩
    · by_cases hk : k = i
      · subst hk; exact ⟨j, h1, fun h => hne h.2⟩
      · exact ⟨l, hkl, fun h => hk h.1⟩
    · have h3 := congrFun (congrFun heq i) j'
      have h4 : R i j' ∧ ¬ (i = i ∧ j' = j') := cast h3 h2
      exact h4.2 ⟨rfl, rfl⟩
  · rintro ⟨H, H', hH, ht, hH', ht', hne⟩
    by_contra hs
    push Not at hs
    have hf := (funRel_iff R).2 hs
    exact hne ((heir_unique R H hf hH ht).trans (heir_unique R H' hf hH' ht').symm)

/-- Breach relative to an heir rule: some carrier of an earlier commitment acts outside it. -/
def BreachH {A : Type*} (H : ι → ι → Prop) (will0 : ι → Set A) (act1 : ι → A) : Prop :=
  ∃ i j, H i j ∧ act1 j ∉ will0 i

/-- M.THM7a [elementary]. On a permutation graph, breach is 81's breach under that
re-identification. -/
theorem breachH_permGraph {A : Type*} (σ : Equiv.Perm ι) (will0 : ι → Set A) (act1 : ι → A) :
    BreachH (permGraph σ) will0 act1 ↔ ∃ i, act1 (σ i) ∉ will0 i := by
  constructor
  · rintro ⟨i, j, rfl, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨i, σ i, rfl, h⟩

/-- M.THM7b [recovery]. 81.CEX2 is the bijective case: on 81's model, breach under the identity
graph holds and under the swap graph fails, and these graphs are the only total heir rules. -/
theorem breachH_recovers_81 :
    BreachH (permGraph 1) Persistence.will0 Persistence.act1 ∧
    ¬ BreachH (permGraph (Equiv.swap 0 1)) Persistence.will0 Persistence.act1 ∧
    (∀ σ : Equiv.Perm (Fin 2), ∀ H, HeirRule (permGraph σ) H → TotalHeir (permGraph σ) H →
      H = permGraph σ) := by
  obtain ⟨-, -, hb, hnb, -, -⟩ := Persistence.disclosure_breaks_criteria
  refine ⟨(breachH_permGraph _ _ _).2 hb, fun h => hnb ((breachH_permGraph _ _ _).1 h),
    fun σ H hH ht => heir_unique _ H (permGraph_pInj σ).1.1 hH ht⟩

/-- Holder 0 splits into holders 1 and 2. -/
def splitR : Fin 3 → Fin 3 → Prop := fun i j => i = 0 ∧ (j = 1 ∨ j = 2)

/-- Holder 0 had committed to `true`. -/
def promised : Fin 3 → Set Bool := fun i => if i = 0 then {true} else univ

/-- After the split, successor 1 acts `true` and successor 2 acts `false`. -/
def actS : Fin 3 → Bool := fun j => decide (j = 1)

def toOne : Fin 3 → Fin 3 → Prop := fun i j => i = 0 ∧ j = 1
def toTwo : Fin 3 → Fin 3 → Prop := fun i j => i = 0 ∧ j = 2
def noHeir : Fin 3 → Fin 3 → Prop := fun _ _ => False

theorem toOne_no_breach : ¬ BreachH toOne promised actS := by
  rintro ⟨i, j, hij, h⟩
  obtain ⟨rfl, rfl⟩ := hij
  simp [actS, promised] at h

/-- M.CEX5 [model]. Splitting. Four heir rules within the same split: duplication (both
successors carry the commitment), designation of either successor, and extinction. The first
three are total. Duplication is neither forced (designation is total) nor excluded. Breach holds
under duplication and under designation of 2, fails under designation of 1 and under extinction
(which leaves the commitment with no carrier). -/
theorem split_rules :
    SplitsAt splitR 0 ∧
    HeirRule splitR splitR ∧ HeirRule splitR toOne ∧ HeirRule splitR toTwo ∧
      HeirRule splitR noHeir ∧
    TotalHeir splitR splitR ∧ TotalHeir splitR toOne ∧ TotalHeir splitR toTwo ∧
      ¬ TotalHeir splitR noHeir ∧
    (splitR 0 1 ∧ splitR 0 2) ∧ (toOne 0 1 ∧ ¬ toOne 0 2) ∧
    BreachH splitR promised actS ∧ ¬ BreachH toOne promised actS ∧
      BreachH toTwo promised actS ∧ ¬ BreachH noHeir promised actS := by
  refine ⟨⟨1, 2, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩, by decide⟩,
    fun _ _ h => h, fun _ _ h => ⟨h.1, Or.inl h.2⟩, fun _ _ h => ⟨h.1, Or.inr h.2⟩,
    fun _ _ h => h.elim,
    fun i j h => ⟨j, h⟩, fun i j h => ⟨1, h.1, rfl⟩, fun i j h => ⟨2, h.1, rfl⟩,
    fun h => (h 0 1 ⟨rfl, Or.inl rfl⟩).elim (fun _ h => h),
    ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩⟩, ⟨⟨rfl, rfl⟩, fun h => absurd h.2 (by decide)⟩,
    ⟨0, 2, ⟨rfl, Or.inr rfl⟩, by simp [actS, promised]⟩, toOne_no_breach,
    ⟨0, 2, ⟨rfl, rfl⟩, by simp [actS, promised]⟩, fun ⟨_, _, h, _⟩ => h⟩

/-- M.CEX5' [model; Padoa]. What replaces breach (81.OPEN1). Breach after a split is not a
function of the succession relation together with the earlier commitments and later acts: two
total heir rules within the same relation disagree on it. -/
theorem breach_needs_rule :
    ¬ ∃ F : (Fin 3 → Fin 3 → Prop) → (Fin 3 → Set Bool) → (Fin 3 → Bool) → Prop,
      ∀ H, HeirRule splitR H → TotalHeir splitR H →
        (BreachH H promised actS ↔ F splitR promised actS) := by
  rintro ⟨F, hF⟩
  obtain ⟨-, -, h1, h2, -, -, t1, t2, -, -, -, -, b1, b2, -⟩ := split_rules
  exact b1 ((hF toOne h1 t1).2 ((hF toTwo h2 t2).1 b2))

/-- Holders 0 and 1 merge into holder 2. -/
def mergeR : Fin 3 → Fin 3 → Prop := fun i j => (i = 0 ∨ i = 1) ∧ j = 2

/-- Duties before the merger: 0 owes `true`, 1 owes `false`. -/
def duty3 : Fin 3 → Set Bool := fun i => if i = 0 then {true} else if i = 1 then {false} else univ

/-- What the carrier `j` must see to under heir rule `H`: everything any predecessor owed. -/
def Carried {A : Type*} (H : ι → ι → Prop) (duty : ι → Set A) (j : ι) : Set A :=
  {a | ∀ i, H i j → a ∈ duty i}

/-- M.CEX6 [model]. Merging. No rule choice arises (every total heir rule is the merger
relation), and the merged holder carries both duties. Each was satisfiable by its own holder;
the merged holder's duties are jointly unsatisfiable. A conflict between two parties becomes an
incoherence of one (cf. 81.THM5 `agr_two_iff_merged`). -/
theorem merge_conflict :
    MergesAt mergeR 2 ∧ (duty3 0).Nonempty ∧ (duty3 1).Nonempty ∧
    ∀ H, HeirRule mergeR H → TotalHeir mergeR H → H = mergeR ∧ Carried H duty3 2 = ∅ := by
  refine ⟨⟨0, 1, ⟨Or.inl rfl, rfl⟩, ⟨Or.inr rfl, rfl⟩, by decide⟩,
    ⟨true, by simp [duty3]⟩, ⟨false, by simp [duty3]⟩, fun H hH ht => ?_⟩
  have hf : FunRel mergeR := fun i j j' h1 h2 => h1.2.trans h2.2.symm
  have he := heir_unique mergeR H hf hH ht
  refine ⟨he, ?_⟩
  subst he
  ext a
  refine ⟨fun h => ?_, fun h => h.elim⟩
  have h : ∀ i, mergeR i 2 → a ∈ duty3 i := h
  have h0 := h 0 ⟨Or.inl rfl, rfl⟩
  have h1 := h 1 ⟨Or.inr rfl, rfl⟩
  simp [duty3] at h0 h1
  rw [h0] at h1
  exact Bool.noConfusion h1

/-- M.THM8 [general]. 58.THM1 along a succession relation. If agreement held among the earlier
holders, and every later holder has some predecessor whose will it does not narrow, agreement
holds among the later holders. Splits and merges are allowed; a joiner (no predecessor) is
exactly what the hypothesis excludes. -/
theorem covenant_step_succ (S T : Set ι) (R : ι → ι → Prop) (L0 L1 : ι → Set X)
    (hR : ∀ i j, R i j → i ∈ S) (hcov : ∀ j ∈ T, ∃ i, R i j ∧ L0 i ⊆ L1 j)
    (ha : JCon S L0) : JCon T L1 := by
  obtain ⟨x, hx⟩ := ha
  refine ⟨x, fun j hj => ?_⟩
  obtain ⟨i, hij, hsub⟩ := hcov j hj
  exact hsub (hx i (hR i j hij))

/-- M.THM8' [recovery]. The bijective case is 81.THM-B's step: a permutation graph over a fixed
population carries joint consistency when nobody narrows along it. -/
theorem covenant_step_permGraph (σ : Equiv.Perm ι) (L0 L1 : ι → Set X)
    (hnn : ∀ i, L0 i ⊆ L1 (σ i)) (ha : AgreementLayers.JointConsistent L0) :
    AgreementLayers.JointConsistent L1 := by
  rw [← jcon_univ_iff] at ha ⊢
  exact covenant_step_succ univ univ (permGraph σ) L0 L1 (fun _ _ _ => mem_univ _)
    (fun j _ => ⟨σ.symm j, by simp [permGraph], by simpa using hnn (σ.symm j)⟩) ha

/-! ### Stage 109 (audit B5): carry or extinguish, once non-total rules are allowed -/

/-- The extinction rule: no successor carries anything. -/
def extinct : ι → ι → Prop := fun _ _ => False

/-- M.THM6c [elementary] (stage 109). Among all heir rules (total or not), a choice exists iff the
succession relation is nonempty: `R` itself ("carry") and extinction are both heir rules within
`R`, and they differ as soon as `R` relates anything. Contrast `split_iff_rule_choice`: among
total heir rules a choice exists iff there is a split. -/
theorem heir_choice_iff_nonempty (R : ι → ι → Prop) :
    (∃ H H', HeirRule R H ∧ HeirRule R H' ∧ H ≠ H') ↔ ∃ i j, R i j := by
  constructor
  · rintro ⟨H, H', hH, hH', hne⟩
    by_contra h0
    push Not at h0
    apply hne
    funext i j
    exact propext ⟨fun h => (h0 i j (hH i j h)).elim, fun h => (h0 i j (hH' i j h)).elim⟩
  · rintro ⟨i, j, hij⟩
    refine ⟨R, extinct, fun _ _ h => h, fun _ _ h => h.elim, fun heq => ?_⟩
    have : extinct i j := heq ▸ hij
    exact this

/-- Extinction is an heir rule within every `R`, and it is total only when `R` is empty. -/
theorem extinct_total_iff (R : ι → ι → Prop) :
    HeirRule R extinct ∧ (TotalHeir R extinct ↔ ∀ i j, ¬ R i j) :=
  ⟨fun _ _ h => h.elim, ⟨fun ht i j h => (ht i j h).elim fun _ h => h,
    fun h0 i j h => (h0 i j h).elim⟩⟩

/-- M.CEX6b [model] (stage 109). A carry-or-extinguish choice without any split: on a permutation
graph over a nonempty universe (81's bijective case) and on the merger `mergeR`, there is no split,
yet carrying (`R` itself) and extinction are two different heir rules within `R`. -/
theorem choice_without_split [Nonempty ι] (σ : Equiv.Perm ι) :
    (¬ ∃ i, SplitsAt (permGraph σ) i) ∧ HeirRule (permGraph σ) (permGraph σ) ∧
      HeirRule (permGraph σ) extinct ∧ permGraph σ ≠ extinct ∧
    (¬ ∃ i, SplitsAt mergeR i) ∧ HeirRule mergeR extinct ∧ mergeR ≠ extinct := by
  have hp := (pInj_iff (permGraph σ)).1 (permGraph_pInj σ).1
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨fun ⟨k, hk⟩ => hp.1 k hk, fun _ _ h => h, fun _ _ h => h.elim, fun heq => ?_,
    fun ⟨k, j, j', h1, h2, hne⟩ => hne (h1.2.trans h2.2.symm), fun _ _ h => h.elim,
    fun heq => ?_⟩
  · have : extinct i (σ i) := heq ▸ (rfl : permGraph σ i (σ i))
    exact this
  · have : extinct (0 : Fin 3) 2 := heq ▸ (⟨Or.inl rfl, rfl⟩ : mergeR 0 2)
    exact this

/-! ## 5. Collective identity without a fixed membership set -/

/-- Gradual replacement: at time t the members are t and t+1. -/
def ship : ℕ → Set ℕ := fun t => {t, t + 1}

/-- Chain continuity: membership overlaps at each step from s to t. -/
def Chain (Pres : ℕ → Set ι) (s t : ℕ) : Prop :=
  ∀ u, s ≤ u → u < t → (Pres u ∩ Pres (u + 1)).Nonempty

/-- M.THM9 [model]. Under gradual replacement, identity by membership set fails at every step and
no original member remains from time 2, while chain continuity holds throughout; and an
agreement persists with no original member, provided each newcomer accepts the agreed outcome on
arrival. -/
theorem ship_identity (L : ℕ → ℕ → Set X) (x : X) (hnn : ∀ i t, L i t ⊆ L i (t + 1))
    (h0 : x ∈ L 0 0 ∧ x ∈ L 1 0) (hj : ∀ t, x ∈ L (t + 2) (t + 1)) :
    (∀ t, ship t ≠ ship (t + 1)) ∧ (∀ t, 2 ≤ t → ship 0 ∩ ship t = ∅) ∧
    (∀ s t, Chain ship s t) ∧ ∀ t, JConAt ship L t := by
  refine ⟨fun t h => ?_, fun t ht => ?_, fun s t u _ _ => ⟨u + 1, by simp [ship]⟩, fun t => ?_⟩
  · have : t ∈ ship (t + 1) := h ▸ (by simp [ship])
    simp [ship] at this; omega
  · ext i; simp [ship]; omega
  · refine ⟨x, covenant_endures_pop ship L (fun t i _ _ _ => hnn i t) ?_ ?_ t (Nat.zero_le t)⟩
    · intro i hi
      simp only [ship, mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · exact h0.1
      · exact h0.2
    · intro t i _ hi hp
      simp only [ship, mem_insert_iff, mem_singleton_iff] at hi hp
      have : i = t + 2 := by omega
      subst this; exact hj t

/-- Constitution continuity: the same structure of roles is filled. -/
def SameConst {R : Type*} (ρ : ℕ → ι → R) (Pres : ℕ → Set ι) (s t : ℕ) : Prop :=
  ρ s '' Pres s = ρ t '' Pres t

/-- Total turnover in one step. -/
def turnPres : ℕ → Set (Fin 2) := fun t => if t = 0 then {0} else {1}
/-- Constant constitution: every member holds role `true`. -/
def constRole : ℕ → Fin 2 → Bool := fun _ _ => true
/-- Same single member throughout. -/
def samePres : ℕ → Set (Fin 2) := fun _ => {0}
/-- Refounding: the role structure changes at time 1. -/
def refound : ℕ → Fin 2 → Bool := fun t _ => decide (t = 0)

/-- M.CEX7 [model]. Continuity criteria for a collective are not unique. Total turnover under a
constant constitution: the constitution criterion says "same", the chain criterion "different".
Refounding with the same member: the chain says "same", the constitution "different". -/
theorem continuity_criteria_differ :
    (SameConst constRole turnPres 0 1 ∧ ¬ Chain turnPres 0 1) ∧
    (Chain samePres 0 1 ∧ ¬ SameConst refound samePres 0 1) := by
  refine ⟨⟨by simp [SameConst, constRole, turnPres], fun h => ?_⟩,
    ⟨fun u _ _ => ⟨0, by simp [samePres]⟩, fun h => ?_⟩⟩
  · obtain ⟨x, hx0, hx1⟩ := h 0 le_rfl one_pos
    simp [turnPres] at hx0 hx1
    rw [hx0] at hx1
    exact absurd hx1 (by decide)
  · simp [SameConst, refound, samePres] at h

/-- Two collectives continuing one: a club that divides. -/
def clubA : ℕ → Set (Fin 2) := fun t => if t = 0 then univ else {0}
def clubB : ℕ → Set (Fin 2) := fun t => if t = 0 then univ else {1}

/-- M.CEX8 [model]. Collective fission. Two trajectories share their time-0 membership, each is
chain-continuous with it, and at time 1 they are disjoint. Chain continuity is therefore not
identity (identity would make the two time-1 collectives one), the collective-level analogue of
81's fission problem. -/
theorem collective_fission :
    clubA 0 = clubB 0 ∧ Chain clubA 0 1 ∧ Chain clubB 0 1 ∧ clubA 1 ∩ clubB 1 = ∅ := by
  refine ⟨rfl, fun u _ hu => ?_, fun u _ hu => ?_, ?_⟩
  · obtain rfl : u = 0 := by omega
    exact ⟨0, by simp [clubA]⟩
  · obtain rfl : u = 0 := by omega
    exact ⟨1, by simp [clubB]⟩
  · ext i; fin_cases i <;> simp [clubA, clubB]

/-! ## 6. Role change without identity change -/

/-- An organisation: who is present, who holds which role, and the act and bond record. -/
structure Org (ι X R : Type*) where
  pres : ℕ → Set ι
  role : ℕ → ι → R
  w : World ι X

/-- Authority held through a role. -/
def RoleAuth {R : Type*} (O : Org ι X R) (r : R) (i : ι) (t : ℕ) : Prop :=
  i ∈ O.pres t ∧ O.role t i = r

/-- M.THM10 [immediate; by construction]. Bonds attach to identity: two organisations with the
same act record have the same bonds whatever their role assignments and populations. -/
theorem bond_role_invariant {R : Type*} (m : Mode) (N : AttitudeBond.Norm ι) (O O' : Org ι X R)
    (hw : O.w = O'.w) (x y : ι) (φ : Set X) (t : ℕ) :
    Bound m N O.w x y φ t ↔ Bound m N O'.w x y φ t := by rw [hw]

/-- Chair (`true`) passes from 0 to 1 at time 1 in `orgSwap`; `orgKeep` keeps 0 as chair. -/
def orgKeep : Org (Fin 3) Bool Bool := ⟨fun _ => univ, fun _ i => decide (i = 0), wDep⟩
def orgSwap : Org (Fin 3) Bool Bool :=
  ⟨fun _ => univ, fun t i => if t = 0 then decide (i = 0) else decide (i = 1), wDep⟩

/-- M.CEX9 [model]. Role change without identity change. Same people, same record: member 1's
bond to the outsider is the same in both, while the chair's authority moves from 0 to 1 in one
and stays with 0 in the other. Role-attached facts track the role; identity-attached facts track
the party. -/
theorem role_change :
    (∀ u, 1 ≤ u → Bound .ext nE orgKeep.w 1 2 {true} u ∧ Bound .ext nE orgSwap.w 1 2 {true} u) ∧
    RoleAuth orgKeep true 0 1 ∧ ¬ RoleAuth orgKeep true 1 1 ∧
    ¬ RoleAuth orgSwap true 0 1 ∧ RoleAuth orgSwap true 1 1 ∧
    RoleAuth orgSwap true 0 0 := by
  refine ⟨fun u hu => ?_, by simp [RoleAuth, orgKeep], by simp [RoleAuth, orgKeep],
    by simp [RoleAuth, orgSwap], by simp [RoleAuth, orgSwap], by simp [RoleAuth, orgSwap]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  exact ⟨wDep_bound k, wDep_bound k⟩

end Agree.Membership
