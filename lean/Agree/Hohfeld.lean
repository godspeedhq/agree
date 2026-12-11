/-
Stage 90. Hohfeld's eight positions from one directed relation; entitlement re-examined;
one bond structure for direction under T_S and T_N; invalid promises over time.
-/
import Mathlib
import Agree.Obligation
import Agree.Directed

namespace Agree.Hohfeld

open Set

/-! ## A. One directed relation, eight positions -/

inductive Kind | duty | power
  deriving DecidableEq

/-- `R x y φ k`: x stands to y in kind k with content φ. `duty`: x owes y that φ.
`power`: x can alter y's positions in the way α. -/
structure Frame (B K : Type*) where
  R : B → B → K → Kind → Prop

section Positions

variable {B K : Type*} [BooleanAlgebra K] (F : Frame B K)

def Duty (x y : B) (φ : K) : Prop := F.R x y φ .duty
def Claim (y x : B) (φ : K) : Prop := F.R x y φ .duty
/-- x is at liberty, as against y, to φ: x owes y no duty to refrain (content φᶜ). -/
def Liberty (x y : B) (φ : K) : Prop := ¬ F.R x y φᶜ .duty
def NoClaim (y x : B) (φ : K) : Prop := ¬ Claim F y x φ
def Power (x y : B) (α : K) : Prop := F.R x y α .power
def Liability (y x : B) (α : K) : Prop := F.R x y α .power
def Disability (x y : B) (α : K) : Prop := ¬ Power F x y α
def Immunity (y x : B) (α : K) : Prop := ¬ Liability F y x α

/-- Correlatives. By construction. -/
theorem correlatives (x y : B) (φ α : K) :
    (Claim F y x φ ↔ Duty F x y φ) ∧ (Liberty F x y φ ↔ NoClaim F y x φᶜ) ∧
      (Power F x y α ↔ Liability F y x α) ∧ (Immunity F y x α ↔ Disability F x y α) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Opposites. By construction (classical for the double negations). -/
theorem opposites (x y : B) (φ α : K) :
    (Claim F y x φ ↔ ¬ NoClaim F y x φ) ∧ (Liberty F x y φ ↔ ¬ Duty F x y φᶜ) ∧
      (Power F x y α ↔ ¬ Disability F x y α) ∧ (Immunity F y x α ↔ ¬ Liability F y x α) :=
  ⟨not_not.symm, Iff.rfl, not_not.symm, Iff.rfl⟩

/-- Hohfeld's privilege-to-enter / duty-to-stay-off: liberty to φᶜ is the opposite of the duty
to φ. Uses the involution of complement. -/
theorem liberty_compl_iff (x y : B) (φ : K) : Liberty F x y φᶜ ↔ ¬ Duty F x y φ := by
  simp [Liberty, Duty]

end Positions

/-- Eight independently given relations (the free alternative). -/
structure Eight (B K : Type*) where
  claim : B → B → K → Prop
  duty : B → B → K → Prop
  liberty : B → B → K → Prop
  noclaim : B → B → K → Prop
  power : B → B → K → Prop
  liability : B → B → K → Prop
  disability : B → B → K → Prop
  immunity : B → B → K → Prop

section EightSec

variable {B K : Type*} [BooleanAlgebra K]

def toEight (F : Frame B K) : Eight B K :=
  ⟨Claim F, Duty F, Liberty F, NoClaim F, Power F, Liability F, Disability F, Immunity F⟩

/-- The four correlative and four opposite laws, as a property of free relations. -/
def Laws (E : Eight B K) : Prop :=
  (∀ x y φ, E.claim y x φ ↔ E.duty x y φ) ∧ (∀ x y φ, E.liberty x y φ ↔ E.noclaim y x φᶜ) ∧
    (∀ x y α, E.liability y x α ↔ E.power x y α) ∧
    (∀ x y α, E.immunity y x α ↔ E.disability x y α) ∧
    (∀ x y φ, E.noclaim y x φ ↔ ¬ E.claim y x φ) ∧ (∀ x y φ, E.liberty x y φ ↔ ¬ E.duty x y φᶜ) ∧
    (∀ x y α, E.disability x y α ↔ ¬ E.power x y α) ∧
    (∀ x y α, E.immunity y x α ↔ ¬ E.liability y x α)

/-- Free relations satisfy the eight laws iff they come from one frame (duty and power only).
So the single directed relation loses nothing, and the laws are its whole content. -/
theorem laws_iff_frame (E : Eight B K) : Laws E ↔ ∃ F : Frame B K, E = toEight F := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨fun x y φ k => match k with | .duty => E.duty x y φ | .power => E.power x y φ⟩, ?_⟩
    obtain ⟨c, d, l, n, p, li, di, im⟩ := E
    simp only [toEight, Eight.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext a b φ <;> apply propext
    · exact h1 b a φ
    · exact Iff.rfl
    · exact h6 a b φ
    · exact (h5 b a φ).trans (not_congr (h1 b a φ))
    · exact Iff.rfl
    · exact h3 b a φ
    · exact h7 a b φ
    · exact (h8 b a φ).trans (not_congr (h3 b a φ))
  · rintro ⟨F, rfl⟩
    refine ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl⟩

/-- The frame is recovered from its eight positions. -/
theorem toEight_injective : Function.Injective (toEight : Frame B K → Eight B K) := by
  rintro ⟨R₁⟩ ⟨R₂⟩ h
  simp only [toEight, Eight.mk.injEq] at h
  obtain ⟨_, hd, _, _, hp, _⟩ := h
  congr
  funext x y φ k
  cases k
  · exact congrFun (congrFun (congrFun hd x) y) φ
  · exact congrFun (congrFun (congrFun hp x) y) φ

end EightSec

/-- (f): the laws can fail for free relations (a claim with no duty). -/
theorem laws_can_fail : ∃ E : Eight Bool (Set Bool), ¬ Laws E := by
  refine ⟨⟨fun _ _ _ => True, fun _ _ _ => False, fun _ _ _ => True, fun _ _ _ => True,
    fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩, ?_⟩
  rintro ⟨h1, _⟩
  exact (h1 true true ∅).1 trivial

/-! ## B. Entitlements that carry no duty: liberty, power, immunity -/

/-- Agents `true` (x) and `false` (y). In a frame with no duties at all, y has a liberty against x,
a power over x, and an immunity against x's powers: three "entitlements" of y, none matched by any
duty of anyone. -/
def libFrame : Frame Bool (Set Bool) := ⟨fun a b _ k => k = .power ∧ a = false ∧ b = true⟩

theorem entitlements_without_duty :
    (∀ a b φ, ¬ Duty libFrame a b φ) ∧ Liberty libFrame false true univ ∧
      Power libFrame false true univ ∧ Immunity libFrame false true univ ∧
      ¬ Immunity libFrame true false univ := by
  refine ⟨fun a b φ h => ?_, fun h => ?_, ⟨rfl, rfl, rfl⟩, fun h => ?_, fun h => h ⟨rfl, rfl, rfl⟩⟩
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.2.1 (by decide)

/-! ## C. Collective obligors -/

/-- Bearers and counterparties are groups (sets of three agents). `coll` switches on a duty of
the pair {0,1}, owed to {2}, that neither member bears individually. -/
def collFrame (coll : Prop) : Frame (Set (Fin 3)) (Set Bool) :=
  ⟨fun x y φ k => coll ∧ k = .duty ∧ x = {0, 1} ∧ y = {2} ∧ φ = univ⟩

theorem singleton_ne_pair (a : Fin 3) : ({a} : Set (Fin 3)) ≠ {0, 1} := by
  intro h
  have h0 : (0 : Fin 3) ∈ ({a} : Set (Fin 3)) := by rw [h]; simp
  have h1 : (1 : Fin 3) ∈ ({a} : Set (Fin 3)) := by rw [h]; simp
  simp at h0 h1
  rw [← h0] at h1
  exact absurd h1 (by decide)

/-- Padoa pair: the same individual duties (none), different collective duty. In the first, {2}
has a claim against {0,1} although no member owes it. So a claim with no individual obligor need
not lack an obligor: it can be a collective's. -/
theorem collective_padoa :
    (∀ (a : Fin 3) y φ, (Duty (collFrame True) {a} y φ ↔ Duty (collFrame False) {a} y φ)) ∧
      Claim (collFrame True) {2} {0, 1} univ ∧
      (∀ a : Fin 3, ¬ Duty (collFrame True) {a} {2} univ) ∧
      ∀ x y φ, ¬ Claim (collFrame False) y x φ := by
  refine ⟨fun a y φ => ⟨fun h => absurd h.2.2.1 (singleton_ne_pair a), fun h => h.1.elim⟩,
    ⟨trivial, rfl, rfl, rfl, rfl⟩, fun a h => singleton_ne_pair a h.2.2.1, fun _ _ _ h => h.1⟩

/-! ## D. Dissolving 87.CEX4 -/

section Dissolve

variable {Ag H : Type*}

open Agree.Directed

/-- General frame for an `EntModel` with obligor i: bearers `true` (= i) and `false` (some other
party, possibly collective, not modelled by 87); counterparties `Option Ag` (`none`: owed to no
one). -/
def dissolveFrame (E : EntModel Ag H) : Bool → Option Ag → Set H → Prop
  | true, some j, φ => Owed E.toDirModel j φ
  | true, none, φ => φ ∈ obl E.toDirModel ∧ ∀ j, ¬ Owed E.toDirModel j φ
  | false, some j, φ => φ ∈ E.ent j ∧ ¬ Owed E.toDirModel j φ
  | false, none, _ => False

/-- 90.THM: if every directed obligation of i is an entitlement (half-correlativity, Owed ⊆ ent),
then the free `ent` is exactly the claim correlative of a general duty relation: i's duties keep
their direction, and every surplus entitlement is a duty of a further bearer. No new kind is
needed; what is new is a bearer. -/
theorem ent_dissolves (E : EntModel Ag H) (hsub : ∀ j φ, Owed E.toDirModel j φ → φ ∈ E.ent j) :
    (∀ j φ, (dissolveFrame E true (some j) φ ↔ Owed E.toDirModel j φ)) ∧
      (∀ φ, (φ ∈ obl E.toDirModel ↔ ∃ c, dissolveFrame E true c φ)) ∧
      ∀ j φ, (φ ∈ E.ent j ↔ ∃ b, dissolveFrame E b (some j) φ) := by
  refine ⟨fun _ _ => Iff.rfl, fun φ => ⟨fun h => ?_, ?_⟩, fun j φ => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hj : ∃ j, Owed E.toDirModel j φ
    · obtain ⟨j, hj⟩ := hj
      exact ⟨some j, hj⟩
    · exact ⟨none, h, fun j hj' => hj ⟨j, hj'⟩⟩
  · rintro ⟨c, hc⟩
    cases c with
    | none => exact hc.1
    | some j => exact owed_is_obligation _ _ _ hc
  · by_cases ho : Owed E.toDirModel j φ
    · exact ⟨true, ho⟩
    · exact ⟨false, h, ho⟩
  · rintro ⟨b, hb⟩
    cases b with
    | true => exact hsub j φ hb
    | false => exact hb.1

/-- Conversely, the hypothesis is necessary: a duty of i to j that j is not entitled to cannot be
represented with correlativity while keeping its direction. That this is the only residue of
non-correlativity (91.REV17: argued, not proved) is suggested by 87.CEX5 (`priority_gap`), handled in F below. -/
theorem dissolve_needs_sub (E : EntModel Ag H)
    (D : Bool → Option Ag → Set H → Prop)
    (hkeep : ∀ j φ, D true (some j) φ ↔ Owed E.toDirModel j φ)
    (hcorr : ∀ j φ, φ ∈ E.ent j ↔ ∃ b, D b (some j) φ) :
    ∀ j φ, Owed E.toDirModel j φ → φ ∈ E.ent j :=
  fun j φ h => (hcorr j φ).2 ⟨true, (hkeep j φ).2 h⟩

/-- 87.CEX4's non-correlative model satisfies the hypothesis, so its stray entitlement dissolves:
it is a duty of a bearer other than i. -/
theorem cex4_dissolves :
    ∃ E : EntModel Bool Bool, ¬ Correlative E ∧ (∀ j φ, Owed E.toDirModel j φ → φ ∈ E.ent j) ∧
      dissolveFrame E false (some true) {false} := by
  refine ⟨⟨tn (some true), fun _ => ({{false}, {true}} : Set (Set Bool))⟩, ?_, ?_, ?_⟩
  · intro h
    have := owed_is_obligation _ _ _ ((h true {false}).1 (by simp))
    rcases this with ⟨hf, _⟩ | hi
    · exact hf
    · simp [toNorm, tn] at hi
  · rintro j φ (⟨h, _⟩ | ⟨hi, _⟩)
    · exact absurd h id
    · simp only [tn] at hi
      simp at hi
      simp [hi]
  · refine ⟨by simp, ?_⟩
    rintro (⟨h, _⟩ | ⟨hi, _⟩)
    · exact h
    · simp [tn] at hi

end Dissolve

/-! ## E. Orphan claims, persistence, conditions -/

section Orphan

variable {B K : Type*} [BooleanAlgebra K]

/-- y holds some claim to φ: some bearer owes it. -/
def Claimed (F : Frame B K) (y : B) (φ : K) : Prop := ∃ x, Duty F x y φ

/-- Rename bearers (81's re-identification, applied to obligors). -/
def relabel (F : Frame B K) (π : Equiv.Perm B) : Frame B K := ⟨fun x y φ k => F.R (π.symm x) y φ k⟩

omit [BooleanAlgebra K] in
/-- That y is claimed-for is invariant under re-identifying obligors; against whom is not (below). -/
theorem claimed_relabel (F : Frame B K) (π : Equiv.Perm B) (y : B) (φ : K) :
    Claimed (relabel F π) y φ ↔ Claimed F y φ := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨π.symm x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨π x, by simpa [Duty, relabel] using hx⟩

end Orphan

/-- Time-indexed duties of three agents: 0 = obligor i, 1 = successor s, 2 = claimant j.
At time 0, i owes j. At time 1, i has ceased; in the successor model s owes j, in the orphan
model no one does. -/
def timeF (succ : Bool) (t : ℕ) : Frame (Fin 3) (Set Bool) :=
  ⟨fun x y φ k => k = .duty ∧ y = 2 ∧ φ = univ ∧ ((t = 0 ∧ x = 0) ∨ (succ ∧ t = 1 ∧ x = 1))⟩

def alive (t : ℕ) : Set (Fin 3) := if t = 0 then univ else {1, 2}

theorem persistence_after_obligor :
    (∀ b t x y φ, Duty (timeF b t) x y φ → x ∈ alive t) ∧
      Claimed (timeF true 0) 2 univ ∧ Claimed (timeF true 1) 2 univ ∧
      (0 : Fin 3) ∉ alive 1 ∧ ¬ Duty (timeF true 1) 0 2 univ ∧
      ¬ Claimed (timeF false 1) 2 univ ∧
      Duty (relabel (timeF true 1) (Equiv.swap 0 1)) 0 2 univ := by
  refine ⟨?_, ⟨0, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩,
    by simp [alive], ?_, ?_, ?_⟩
  · rintro b t x y φ ⟨_, _, _, (⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩)⟩ <;> simp [alive]
  · rintro ⟨_, _, _, (⟨h, _⟩ | ⟨_, _, h⟩)⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro ⟨x, _, _, _, (⟨h, _⟩ | ⟨h, _⟩)⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · refine ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    decide

/-- Conditional duties: a duty under a condition κ (a set of states) is active at s iff s ∈ κ.
A conditional claim is the correlative of the conditional duty, at the same level. -/
structure CFrame (S B K : Type*) where
  CD : Set S → B → B → K → Prop

def ActiveDuty {S B K : Type*} (F : CFrame S B K) (s : S) (x y : B) (φ : K) : Prop :=
  ∃ κ, s ∈ κ ∧ F.CD κ x y φ

def CondClaim {S B K : Type*} (F : CFrame S B K) (y x : B) (κ : Set S) (φ : K) : Prop :=
  F.CD κ x y φ

/-- An entitlement now with no obligation now: a conditional claim whose condition does not hold.
It has an obligor at the conditional level (different temporal condition, same relation). -/
theorem conditional_entitlement :
    let F : CFrame Bool Bool (Set Bool) := ⟨fun κ x y φ => κ = {true} ∧ x = true ∧ y = false ∧
      φ = univ⟩
    CondClaim F false true {true} univ ∧ (∀ x y φ, ¬ ActiveDuty F false x y φ) ∧
      ActiveDuty F true true false univ := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ⟨{true}, rfl, rfl, rfl, rfl, rfl⟩⟩
  rintro x y φ ⟨κ, hs, rfl, -⟩
  simp at hs

/-! ## F. Direction: one bond structure for T_S and T_N -/

inductive Source (Act N : Type*)
  | commit : Act → Source Act N
  | indep : N → Source Act N

/-- One normative bond: bearer, party owed to (or none), beneficiaries, source, content. -/
structure Bond (Ag Act N K : Type*) where
  bearer : Ag
  owedTo : Option Ag
  ben : Set Ag
  source : Source Act N
  content : K

section Bonds

variable {Ag Act N K : Type*}

def BDuty (S : Set (Bond Ag Act N K)) (b c : Ag) (φ : K) : Prop :=
  ∃ x ∈ S, x.bearer = b ∧ x.owedTo = some c ∧ x.content = φ

def BClaim (S : Set (Bond Ag Act N K)) (c b : Ag) (φ : K) : Prop := BDuty S b c φ

/-- T_S coherence: a bond from a committing act is owed to that act's addressee. A constraint on
the one direction field, not a second mechanism. -/
def CommitCoherent (addr : Act → Option Ag) (S : Set (Bond Ag Act N K)) : Prop :=
  ∀ x ∈ S, ∀ a, x.source = .commit a → x.owedTo = addr a

def AllCommit (S : Set (Bond Ag Act N K)) : Prop := ∀ x ∈ S, ∃ a, x.source = .commit a

/-- Bonds as a frame: the claim/duty correlatives of A hold by construction. -/
def toFrame [BooleanAlgebra K] (S : Set (Bond Ag Act N K)) : Frame Ag K :=
  ⟨fun b c φ k => k = .duty ∧ BDuty S b c φ⟩

end Bonds

section Embed

variable {Ag H : Type*}

open Agree.Directed

/-- 87's `DirModel` (obligor i) as a set of bonds. Commitment bonds get the act's addressee;
independent bonds get `dirN`. -/
def toBonds (i : Ag) (M : DirModel Ag H) : Set (Bond Ag Unit (Set H) (Set H)) :=
  {x | (M.promised ∧ x = ⟨i, M.addr, M.ben M.content, .commit (), M.content⟩) ∨
    ∃ ψ ∈ M.indep, x = ⟨i, M.dirN ψ, M.ben ψ, .indep ψ, ψ⟩}

/-- 87's `Owed` is the bond duty: the same direction mechanism serves both sources. -/
theorem owed_iff_bduty (i : Ag) (M : DirModel Ag H) (j : Ag) (φ : Set H) :
    Owed M j φ ↔ BDuty (toBonds i M) i j φ := by
  constructor
  · rintro (⟨hp, rfl, ha⟩ | ⟨hi, hd⟩)
    · exact ⟨_, Or.inl ⟨hp, rfl⟩, rfl, ha, rfl⟩
    · exact ⟨_, Or.inr ⟨φ, hi, rfl⟩, rfl, hd, rfl⟩
  · rintro ⟨x, (⟨hp, rfl⟩ | ⟨ψ, hψ, rfl⟩), -, ho, hc⟩
    · exact Or.inl ⟨hp, hc.symm, ho⟩
    · subst hc
      exact Or.inr ⟨hψ, ho⟩

theorem toBonds_coherent (i : Ag) (M : DirModel Ag H) :
    CommitCoherent (fun _ => M.addr) (toBonds i M) := by
  rintro x (⟨_, rfl⟩ | ⟨ψ, _, rfl⟩) a ha
  · rfl
  · cases ha

theorem toBonds_ts (i : Ag) (M : DirModel Ag H) (h : TS M) : AllCommit (toBonds i M) := by
  rintro x (⟨_, rfl⟩ | ⟨ψ, hψ, rfl⟩)
  · exact ⟨(), rfl⟩
  · rw [TS] at h
    rw [h] at hψ
    exact absurd hψ (Set.notMem_empty _)

end Embed

/-- The five fields are distinguishable and may coincide. Agents Fin 4. `b1`: bearer 0, owed to 1,
beneficiary 2, source a committing act addressed to 1, content. `b2`: an independent bond of 0
owed to itself, for its own benefit (coincidence allowed). `b3`: same as `b2` except owed to 3:
under T_N, owed-to is not fixed by bearer, beneficiary, source or content. -/
def b1 : Bond (Fin 4) Unit Unit (Set Bool) := ⟨0, some 1, {2}, .commit (), {true}⟩
def b2 : Bond (Fin 4) Unit Unit (Set Bool) := ⟨0, some 0, {0}, .indep (), {true}⟩
def b3 : Bond (Fin 4) Unit Unit (Set Bool) := ⟨0, some 3, {0}, .indep (), {true}⟩

theorem fields_distinct :
    CommitCoherent (fun _ => some 1) ({b1} : Set _) ∧ b1.owedTo ≠ some b1.bearer ∧
      (∀ a ∈ b1.ben, b1.owedTo ≠ some a) ∧
      b2.owedTo = some b2.bearer ∧ b2.ben = {b2.bearer} ∧
      b2.bearer = b3.bearer ∧ b2.ben = b3.ben ∧ b2.source = b3.source ∧
      b2.content = b3.content ∧ b2.owedTo ≠ b3.owedTo ∧
      CommitCoherent (fun _ => some 1) ({b1, b2, b3} : Set _) := by
  refine ⟨?_, by decide, ?_, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_⟩
  · rintro x rfl a _
    rfl
  · intro a ha
    simp [b1] at ha
    subst ha
    decide
  · rintro x hx a ha
    rcases hx with rfl | rfl | rfl
    · rfl
    · cases ha
    · cases ha

/-! ## G. Invalid promises over time -/

open Agree.Obligation

/-- A promise made at `t0` with fixed `content`; available acts and independent obligations vary
with time. -/
structure Timed (H : Type*) where
  t0 : ℕ
  content : Set H
  acts : ℕ → Set (Set H)
  indep : ℕ → Set (Set H)

section TimedSec

variable {H : Type*} (P : Timed H)

/-- No obstacle at t: some act keeps the promise and meets every independent obligation. -/
def Clear (t : ℕ) : Prop := ∃ a ∈ P.acts t, Satisfies a P.content ∧ ∀ ψ ∈ P.indep t, Satisfies a ψ

/-- `Clear` is 67's `Valid` of the snapshot. -/
theorem clear_iff_valid (t : ℕ) : Clear P t ↔ Valid ⟨P.acts t, True, P.content, P.indep t⟩ := by
  simp [Clear, Valid]

def ValidAtInception : Prop := Clear P P.t0

/-- Override reading: the obligation stands from a valid inception; it is active whenever clear,
in abeyance when blocked, and revives. -/
def Standing (t : ℕ) : Prop := P.t0 ≤ t ∧ ValidAtInception P
def ActiveO (t : ℕ) : Prop := Standing P t ∧ Clear P t

/-- Extinction reading: active only while every moment since inception was clear. -/
def ActiveE (t : ℕ) : Prop := P.t0 ≤ t ∧ ∀ s, P.t0 ≤ s → s ≤ t → Clear P s

/-- Secondary informational duty (structural only): from inception, whenever the primary is not
active. It never has the prohibited content as its content. -/
def SecInform (Act : ℕ → Prop) (t : ℕ) : Prop := P.t0 ≤ t ∧ ¬ Act t

theorem extinguish_le_override (t : ℕ) (h : ActiveE P t) : ActiveO P t :=
  ⟨⟨h.1, h.2 _ le_rfl h.1⟩, h.2 t h.1 le_rfl⟩

/-- Invalid from inception: neither reading ever activates it, whatever happens later. -/
theorem inception_invalid (h : ¬ ValidAtInception P) (t : ℕ) : ¬ ActiveO P t ∧ ¬ ActiveE P t :=
  ⟨fun hO => h hO.1.2, fun hE => h (hE.2 _ le_rfl hE.1)⟩

/-- 90.THM (revival). The two readings agree at every time iff, after a valid inception, an
obstacle once present never clears. So they differ exactly when an obstacle disappears. -/
theorem override_eq_extinguish_iff :
    (∀ t, ActiveO P t ↔ ActiveE P t) ↔
      (ValidAtInception P → ∀ s t, P.t0 ≤ s → s ≤ t → ¬ Clear P s → ¬ Clear P t) := by
  constructor
  · intro h hv s t hs hst hns hct
    have hE := (h t).1 ⟨⟨hs.trans hst, hv⟩, hct⟩
    exact hns (hE.2 s hs hst)
  · intro h t
    refine ⟨fun hO => ⟨hO.1.1, fun s hs hst => ?_⟩, extinguish_le_override P t⟩
    by_contra hns
    exact h hO.1.2 s t hs hst hns hO.2

/-- At least one of primary-active and secondary-inform holds (excluded middle; 91.REV2) after inception (by construction). -/
theorem primary_or_secondary (Act : ℕ → Prop) (t : ℕ) (ht : P.t0 ≤ t) :
    Act t ∨ SecInform P Act t := by
  by_cases h : Act t
  · exact Or.inl h
  · exact Or.inr ⟨ht, h⟩

/-- Correlativity at each layer. Claim layer mismatch (standing duty, active claim) is the gap. -/
def ClaimO {α : Type*} (addr : Option α) (j : α) (t : ℕ) : Prop := ActiveO P t ∧ addr = some j
def StandingClaim {α : Type*} (addr : Option α) (j : α) (t : ℕ) : Prop := Standing P t ∧ addr = some j

end TimedSec

/-- Witness: promise at 0 of {true}; at time 1 an independent obligation {false} blocks it; at 2
it is gone. -/
def revP : Timed Bool :=
  ⟨0, {true}, fun _ => {{true}, {false}}, fun t => if t = 1 then {{false}} else ∅⟩

theorem revP_clear (t : ℕ) : Clear revP t ↔ t ≠ 1 := by
  constructor
  · rintro ⟨a, ha, hc, hall⟩ rfl
    simp only [revP] at ha hc hall
    rcases ha with rfl | rfl
    · have := hall {false} (by simp)
      exact absurd (this rfl) (by simp)
    · exact absurd (hc rfl) (by simp)
  · intro ht
    refine ⟨{true}, by simp [revP], fun _ h => h, ?_⟩
    simp [revP, ht]

theorem revive_vs_extinguish :
    ValidAtInception revP ∧ ¬ Clear revP 1 ∧
      ActiveO revP 2 ∧ ¬ ActiveE revP 2 ∧ (∀ t ≤ 1, (ActiveO revP t ↔ ActiveE revP t)) ∧
      Standing revP 1 ∧ ¬ ActiveO revP 1 ∧
      SecInform revP (ActiveE revP) 2 ∧ ¬ SecInform revP (ActiveO revP) 2 := by
  have c0 : Clear revP 0 := (revP_clear 0).2 (by decide)
  have c1 : ¬ Clear revP 1 := fun h => (revP_clear 1).1 h rfl
  have c2 : Clear revP 2 := (revP_clear 2).2 (by decide)
  have nE2 : ¬ ActiveE revP 2 := fun h => c1 (h.2 1 (by simp [revP]) (by decide))
  refine ⟨c0, c1, ⟨⟨by simp [revP], c0⟩, c2⟩, nE2, fun t ht => ?_, ⟨by simp [revP], c0⟩,
    fun h => c1 h.2, ⟨by simp [revP], nE2⟩, fun h => h.2 ⟨⟨by simp [revP], c0⟩, c2⟩⟩
  interval_cases t
  · refine ⟨fun h => ⟨h.1.1, fun s hs hst => ?_⟩, extinguish_le_override _ 0⟩
    have : s = 0 := by omega
    subst this
    exact c0
  · exact ⟨fun h => absurd h.2 c1, fun h => absurd (h.2 1 (by simp [revP]) le_rfl) c1⟩

/-- At a single moment (t = t0) override, extinction and voiding coincide: the difference needs
time. -/
theorem single_moment_collapse {H : Type*} (P : Timed H) :
    (ActiveO P P.t0 ↔ Clear P P.t0) ∧ (ActiveE P P.t0 ↔ Clear P P.t0) := by
  refine ⟨⟨fun h => h.2, fun h => ⟨⟨le_rfl, h⟩, h⟩⟩, ⟨fun h => h.2 _ le_rfl le_rfl,
    fun h => ⟨le_rfl, fun s hs hst => ?_⟩⟩⟩
  have : s = P.t0 := le_antisymm hst hs
  subst this
  exact h

/-- The layer mismatch at time 1: i stands bound (in abeyance) while j has no active claim; but j
has the correlative standing claim. -/
theorem abeyance_gap_is_layer_mismatch :
    Standing revP 1 ∧ ¬ ClaimO revP (some ()) () 1 ∧ StandingClaim revP (some ()) () 1 := by
  obtain ⟨c0, c1, -, -, -, hs, -⟩ := revive_vs_extinguish
  exact ⟨hs, fun h => c1 h.1.2, hs, rfl⟩

/-! ### Fixing 87.CEX5 at one moment -/

section Fix

variable {H : Type*}

/-- Void reading: the commitment-derived obligation is present only if the promise is valid. -/
def oblCV (M : NormModel H) : Set (Set H) := {φ | Valid M ∧ φ = M.content}

/-- Void reading: commitment-derived obligation iff entitlement (validity). Correlative. -/
theorem void_correlative (M : NormModel H) : M.content ∈ oblCV M ↔ Valid M :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- Dilemma reading: obligation and entitlement are both the bare promise. Correlative. -/
theorem dilemma_correlative (M : NormModel H) : M.content ∈ oblC M ↔ M.promised :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- 87's gap was the mixture: dilemma obligation with priority entitlement. On 67's witness the void
reading removes the obligation. -/
theorem priority_gap_closed :
    ∃ M : NormModel Bool, M.content ∈ oblC M ∧ ¬ Valid M ∧ M.content ∉ oblCV M ∧
      M.content ∉ M.indep := by
  have hnv : ¬ Valid (⟨{{true}, {false}}, True, {true}, {{false}}⟩ : NormModel Bool) := by
    rintro ⟨_, a, ha, hc, hall⟩
    have hf := hall {false} (Set.mem_singleton _)
    rcases ha with rfl | rfl
    · exact absurd (hf rfl) (by simp)
    · exact absurd (hc rfl) (by simp)
  refine ⟨⟨{{true}, {false}}, True, {true}, {{false}}⟩, ⟨trivial, rfl⟩, hnv, fun h => hnv h.1, ?_⟩
  intro h
  have := congrArg (fun s : Set Bool => true ∈ s) (Set.mem_singleton_iff.1 h)
  simp at this

end Fix

end Agree.Hohfeld
