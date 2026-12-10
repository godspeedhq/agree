/-
Stage 81. Persistence (P6): is "the same party over time" a primitive? (25.OPEN1, 14.OPEN3, 08.OPEN7)

Setting. A *trajectory model* gives, for each name `i : ι` and time `t`, the slice data `L i t` of a
choice-holder (will, information, acts ...). The names carry persistence: "`i` at `t` is `i` at
`t+1`". A *re-identification* `π : ℕ → Equiv.Perm ι` renames holders separately at each time.
`Relabel L π` has exactly the same holders at every time (same slices, same multiplicities); only the
cross-time identification differs. A notion is *persistence-free* if it is invariant under every
re-identification. Separations of the form "this notion is not persistence-free" are Padoa pairs.
-/
import Agree.Commitment
import Agree.Primitives
import Mathlib.Tactic

namespace Agree.Persistence

open Agree Agree.Commitment Agree.Moment

variable {ι α D : Type*}

/-- Rename the holders at each time separately. -/
def Relabel (L : ι → ℕ → D) (π : ℕ → Equiv.Perm ι) : ι → ℕ → D := fun i t => L (π t i) t

/-- The holders present at time `t`, without identification across time (as a set of slices). -/
def Slices (L : ι → ℕ → D) (t : ℕ) : Set D := Set.range fun i => L i t

/-- Re-identification preserves the slices at every time. -/
theorem slices_relabel (L : ι → ℕ → D) (π : ℕ → Equiv.Perm ι) :
    Slices (Relabel L π) = Slices L := by
  funext t; ext d
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨π t i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨(π t).symm i, by simp [Relabel]⟩

/-! ## 1. What persistence is idle for -/

/-- THM-A (agreement at a time is persistence-free). Immediate: agreement quantifies over all
holders present. -/
theorem agr_relabel (L : ι → ℕ → Finset α) (π : ℕ → Equiv.Perm ι) (t : ℕ) :
    (Agr fun i => Relabel L π i t) ↔ Agr fun i => L i t := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, fun i => by simpa [Relabel] using hx ((π t).symm i)⟩
  · rintro ⟨x, hx⟩; exact ⟨x, fun i => hx (π t i)⟩

/-- THM-B (58.THM1 needs only *some* identification). If there is any way of identifying holders
across time under which every party is non-narrowing, agreement once reached endures. The conclusion
is persistence-free; the hypothesis is an existence claim over identifications, not a fact about a
given one. -/
theorem covenant_endures_some_identification (L : ι → ℕ → Finset α)
    (hπ : ∃ π : ℕ → Equiv.Perm ι, ∀ i, NonNarrowing (Relabel L π i)) {s : ℕ}
    (ha : Agr fun i => L i s) : ∀ t, s ≤ t → Agr fun i => L i t := by
  obtain ⟨π, hπ⟩ := hπ
  intro t hst
  have := covenant_endures (Relabel L π) hπ ((agr_relabel L π s).2 ha) t hst
  exact (agr_relabel L π t).1 this

/-- THM-C (58.THM2 holds under every identification). If agreement ends, then however holders are
identified across time, some holder narrowed. *Who* narrowed is not fixed (CEX-1). -/
theorem end_needs_narrowing_every (L : ι → ℕ → Finset α) {t : ℕ} (ha : Agr fun i => L i t)
    (hn : ¬ Agr fun i => L i (t + 1)) (π : ℕ → Equiv.Perm ι) :
    ∃ i, ¬ Relabel L π i t ⊆ Relabel L π i (t + 1) :=
  end_needs_narrowing (Relabel L π) ((agr_relabel L π t).2 ha)
    (fun h => hn ((agr_relabel L π (t + 1)).1 h))

/-! ## 2. What persistence is load-bearing for -/

/-- Two holders with constant wills `{0}` and `{1}`. -/
def fixedWills : Fin 2 → ℕ → Finset (Fin 2) := fun i _ => {i}

/-- Swap the two names from time 1 on. -/
def swapLater : ℕ → Equiv.Perm (Fin 2) := fun t => if t = 0 then 1 else Equiv.swap 0 1

/-- CEX-1 (keeping a commitment is not definable from the slices). Same holders at every time;
under the given identification nobody ever narrows, under the swapped one both narrow at step 0. -/
theorem nonNarrowing_not_persistence_free :
    Slices (Relabel fixedWills swapLater) = Slices fixedWills ∧
    (∀ i, NonNarrowing (fixedWills i)) ∧
    (∀ i, ¬ Relabel fixedWills swapLater i 0 ⊆ Relabel fixedWills swapLater i 1) := by
  refine ⟨slices_relabel _ _, fun i t => le_refl _, fun i => ?_⟩
  fin_cases i <;> decide

/-- Padoa form of CEX-1: "everyone kept a non-narrowing commitment" is not a function of the
slices at each time. -/
theorem kept_not_definable_from_slices :
    ¬ ∃ F : (ℕ → Set (Finset (Fin 2))) → Prop,
      ∀ L : Fin 2 → ℕ → Finset (Fin 2), (∀ i, NonNarrowing (L i)) = F (Slices L) := by
  rintro ⟨F, hF⟩
  obtain ⟨hs, hk, hb⟩ := nonNarrowing_not_persistence_free
  have h1 := hF fixedWills
  have h2 := hF (Relabel fixedWills swapLater)
  rw [hs, ← h1] at h2
  have : ∀ i, NonNarrowing (Relabel fixedWills swapLater i) := h2 ▸ hk
  exact hb 0 (this 0 0)

/-! ## 3. The four candidate criteria hold for both identifications

Two times. Histories `Ω = Bool × Bool` record the two time-0 holders' choices (an IA product).
Slice data of a holder: information (a cell map on Ω), available act types, will over acts, and
the act performed. A *criterion* is a relation between a time-0 holder and a time-1 holder computed
from slice data (and the tree). An identification is admissible if it satisfies the criterion. -/

/-- Information of the time-0 holders: each knows its own choice. -/
def info0 : Fin 2 → Bool × Bool → Bool := fun i ω => if i = 0 then ω.1 else ω.2

/-- After full disclosure, every time-1 holder knows the whole profile. -/
def info1Public : Fin 2 → Bool × Bool → Bool × Bool := fun _ ω => ω

/-- Without disclosure, each time-1 holder recalls one coordinate. -/
def info1Private : Fin 2 → Bool × Bool → Bool := fun i ω => if i = 0 then ω.1 else ω.2

/-- (a) Lockean memory: the later holder's information refines the earlier holder's. -/
def Memory {K₁ : Type*} (info1 : Fin 2 → Bool × Bool → K₁) (i j : Fin 2) : Prop :=
  KerLe (info1 j) (info0 i)

/-- (b) Act-type continuity: the same act types are available. Every holder has `{false, true}`. -/
def acts0 : Fin 2 → Set Bool := fun _ => Set.univ
def acts1 : Fin 2 → Set Bool := fun _ => Set.univ
def ActTypes (i j : Fin 2) : Prop := acts0 i = acts1 j

/-- (c) Causal continuity: the moment at which the later holder acts depends on the earlier
holder's choice. In the tree the time-1 moment is the profile `ω` itself, common to all time-1
holders, so `j` plays no role. -/
def node : Bool × Bool → Bool × Bool := id
def Causal (i _j : Fin 2) : Prop :=
  ∃ ω ω' : Bool × Bool, info0 (1 - i) ω = info0 (1 - i) ω' ∧ info0 i ω ≠ info0 i ω' ∧
    node ω ≠ node ω'

/-- Wills: at time 0, holder 0 commits to act `false`, holder 1 is open; at time 1 both are open. -/
def will0 : Fin 2 → Set Bool := fun i => if i = 0 then {false} else Set.univ
def will1 : Fin 2 → Set Bool := fun _ => Set.univ

/-- (d) Will continuity: non-narrowing commitment (58). -/
def WillCont (i j : Fin 2) : Prop := will0 i ⊆ will1 j

/-- Acts performed at time 1. -/
def act1 : Fin 2 → Bool := fun j => decide (j = 0)

/-- All four candidates together. -/
def AllCriteria {K₁ : Type*} (info1 : Fin 2 → Bool × Bool → K₁) (σ : Equiv.Perm (Fin 2)) : Prop :=
  ∀ i, Memory info1 i (σ i) ∧ ActTypes i (σ i) ∧ Causal i (σ i) ∧ WillCont i (σ i)

/-- Breach (13.DEF2, 60): some holder's later self acts outside what it committed to earlier. -/
def SomeBreach (σ : Equiv.Perm (Fin 2)) : Prop := ∃ i, act1 (σ i) ∉ will0 i

theorem causal_all (i j : Fin 2) : Causal i j := by
  fin_cases i
  · exact ⟨(false, false), (true, false), by simp [info0], by simp [info0], by simp [node]⟩
  · exact ⟨(false, false), (false, true), by simp [info0], by simp [info0], by simp [node]⟩

/-- CEX-2 (main Padoa pair). With public information, both the given identification and the swap
satisfy memory, act-type, causal and will continuity, and the slices are the same; yet under one
there is a breach and under the other there is none. So none of (a)–(d), nor all together, fixes
persistence, and persistence decides whether a commitment was broken. -/
theorem criteria_admit_both_breach_differs :
    AllCriteria info1Public 1 ∧ AllCriteria info1Public (Equiv.swap 0 1) ∧
    SomeBreach 1 ∧ ¬ SomeBreach (Equiv.swap 0 1) := by
  refine ⟨fun i => ⟨?_, rfl, causal_all _ _, ?_⟩, fun i => ⟨?_, rfl, causal_all _ _, ?_⟩, ?_, ?_⟩
  · intro a b h; simp [info1Public] at h; rw [h]
  · intro x _; simp [will1]
  · intro a b h; simp [info1Public] at h; rw [h]
  · intro x _; simp [will1]
  · exact ⟨0, by simp [act1, will0]⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [act1, will0] at hi

/-- THM-D (private memory does fix persistence here). Without disclosure, only the given
identification satisfies Lockean memory; the swap violates it. -/
theorem private_memory_unique :
    (∀ i, Memory info1Private i i) ∧ ¬ ∀ i, Memory info1Private i (Equiv.swap 0 1 i) := by
  refine ⟨fun i a b h => by simpa [info0, info1Private] using h, fun h => ?_⟩
  have := h 0 (false, false) (true, false) (by simp [info1Private])
  simp [info0] at this

/-- THM-E (disclosure erases Lockean tracking). With public information at time 1, memory relates
every earlier holder to every later holder. -/
theorem public_memory_total (i j : Fin 2) : Memory info1Public i j := by
  intro a b h; simp [info1Public] at h; rw [h]

/-- (c') Causal continuity read through the later holder (83.REV1): the later holder's information
varies with the earlier holder's choice alone. Unlike `Causal`, this depends on `j`. -/
def CausalInfo {K₁ : Type*} (info1 : Fin 2 → Bool × Bool → K₁) (i j : Fin 2) : Prop :=
  ∃ ω ω' : Bool × Bool, info0 (1 - i) ω = info0 (1 - i) ω' ∧ info0 i ω ≠ info0 i ω' ∧
    info1 j ω ≠ info1 j ω'

/-- (c') discriminates without disclosure: each later holder is causally linked to its own earlier
holder only. -/
theorem causalInfo_private_discriminates :
    (∀ i, CausalInfo info1Private i i) ∧ ¬ CausalInfo info1Private 0 1 ∧
      ¬ CausalInfo info1Private 1 0 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨(false, false), (true, false), by simp [info0], by simp [info0], by simp [info1Private]⟩
    · exact ⟨(false, false), (false, true), by simp [info0], by simp [info0], by simp [info1Private]⟩
  · rintro ⟨ω, ω', h1, _, h3⟩
    simp [info0, info1Private] at h1 h3
    exact h3 h1
  · rintro ⟨ω, ω', h1, _, h3⟩
    simp [info0, info1Private] at h1 h3
    exact h3 h1

/-- (c') does not discriminate after disclosure: every later holder's information varies with
every earlier holder's choice. -/
theorem causalInfo_public_all (i j : Fin 2) : CausalInfo info1Public i j := by
  fin_cases i
  · exact ⟨(false, false), (true, false), by simp [info0], by simp [info0], by simp [info1Public]⟩
  · exact ⟨(false, false), (false, true), by simp [info0], by simp [info0], by simp [info1Public]⟩

/-- CEX-2, strengthened (83.REV1): with public information, memory and the discriminating causal
criterion (c') hold for both identifications, which differ on whether a breach occurred. Without
disclosure, the same two criteria allow only the given identification. -/
theorem disclosure_breaks_criteria :
    (∀ i, Memory info1Public i i ∧ CausalInfo info1Public i i) ∧
    (∀ i, Memory info1Public i (Equiv.swap 0 1 i) ∧ CausalInfo info1Public i (Equiv.swap 0 1 i)) ∧
    SomeBreach 1 ∧ ¬ SomeBreach (Equiv.swap 0 1) ∧
    ¬ (∀ i, Memory info1Private i (Equiv.swap 0 1 i)) ∧
    ¬ (∀ i, CausalInfo info1Private i (Equiv.swap 0 1 i)) := by
  obtain ⟨-, -, hb, hnb⟩ := criteria_admit_both_breach_differs
  refine ⟨fun i => ⟨public_memory_total i i, causalInfo_public_all i i⟩,
    fun i => ⟨public_memory_total i _, causalInfo_public_all i _⟩, hb, hnb,
    private_memory_unique.2, fun h => causalInfo_private_discriminates.2.1 ?_⟩
  simpa using h 0

/-! ## 4. When a criterion determines persistence: an injective immutable core (08.OPEN7) -/

/-- THM-F. If a slice feature `κ` is preserved along persistence and distinguishes the holders at
the later time, at most one identification is admissible. -/
theorem core_determines {K : Type*} (κ0 κ1 : ι → K) (hinj : Function.Injective κ1)
    (σ σ' : Equiv.Perm ι) (hσ : ∀ i, κ1 (σ i) = κ0 i) (hσ' : ∀ i, κ1 (σ' i) = κ0 i) : σ = σ' :=
  Equiv.ext fun i => hinj ((hσ i).trans (hσ' i).symm)

/-- THM-G (no slice criterion separates twins). If two later holders have identical slices, any
criterion computed from slices relates them to the same earlier holders, so it admits an
identification and its swap equally. -/
theorem twins_not_separated {D₀ D₁ : Type*} (R : D₀ → D₁ → Prop) (s0 : ι → D₀) (s1 : ι → D₁)
    [DecidableEq ι] {a b : ι} (hab : s1 a = s1 b) (σ : Equiv.Perm ι)
    (hσ : ∀ i, R (s0 i) (s1 (σ i))) : ∀ i, R (s0 i) (s1 ((σ.trans (Equiv.swap a b)) i)) := by
  intro i
  have h := hσ i
  simp only [Equiv.trans_apply]
  rcases eq_or_ne (σ i) a with h1 | h1
  · rw [h1, Equiv.swap_apply_left, ← hab]; rwa [h1] at h
  · rcases eq_or_ne (σ i) b with h2 | h2
    · rw [h2, Equiv.swap_apply_right, hab]; rwa [h2] at h
    · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ## 5. Plurality: the number of agents is not fixed by the joint choice structure -/

/-- Two agents choosing coordinates of `Bool × Bool`. -/
def two : Fin 2 → Bool × Bool → Bool := fun i h => if i = 0 then h.1 else h.2
/-- The same tree described with one agent whose cell is the whole profile. -/
def one : Fin 1 → Bool × Bool → Bool × Bool := fun _ h => h
/-- A different factorisation of the same tree: the second agent chooses the parity. -/
def twoXor : Fin 2 → Bool × Bool → Bool := fun i h => if i = 0 then h.1 else xor h.1 h.2

/-- THM-H (same joint partition, different numbers of agents, IA in each). -/
theorem plurality_underdetermined :
    IA (C := fun _ => Bool) two ∧ IA (C := fun _ => Bool × Bool) one ∧
    IA (C := fun _ => Bool) twoXor ∧
    (∀ h h', cells (C := fun _ => Bool) two h = cells (C := fun _ => Bool) two h' ↔
      cells (C := fun _ => Bool × Bool) one h = cells (C := fun _ => Bool × Bool) one h') ∧
    (∀ h h', cells (C := fun _ => Bool) two h = cells (C := fun _ => Bool) two h' ↔
      cells (C := fun _ => Bool) twoXor h = cells (C := fun _ => Bool) twoXor h') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact ⟨(k 0, k 1), funext fun i => by fin_cases i <;> rfl⟩
  · intro k; exact ⟨k 0, funext fun i => by fin_cases i; rfl⟩
  · intro k; refine ⟨(k 0, xor (k 0) (k 1)), funext fun i => ?_⟩
    fin_cases i
    · rfl
    · simp [cells, twoXor]
  · rintro ⟨a, b⟩ ⟨c, d⟩
    constructor
    · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [cells, two] at h0 h1; funext i; simp [cells, one, h0, h1]
    · intro h; have := congrFun h 0; simp [cells, one] at this
      obtain ⟨rfl, rfl⟩ := this; rfl
  · rintro ⟨a, b⟩ ⟨c, d⟩
    constructor
    · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [cells, two] at h0 h1; subst h0; subst h1; rfl
    · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [cells, twoXor] at h0 h1; subst h0
      funext i; fin_cases i
      · rfl
      · simp [cells, two]; cases a <;> simpa using h1

/-- THM-I (what one party can guarantee depends on the description). "The second coordinate is
`true`" is guaranteed by agent 1 alone in `two`, by no single agent in `twoXor`, and by the sole
agent in `one`. -/
theorem guarantee_depends_on_description :
    Guarantees (C := fun _ => Bool) two 1 true (fun h => h.2 = true) ∧
    (∀ i K, ¬ Guarantees (C := fun _ => Bool) twoXor i K (fun h => h.2 = true)) ∧
    Guarantees (C := fun _ => Bool × Bool) one 0 (false, true) (fun h => h.2 = true) := by
  refine ⟨fun h hh => by simpa [two] using hh, fun i K hK => ?_, fun h hh => by simp [one] at hh; simp [hh]⟩
  fin_cases i
  · have := hK (K, false) (by simp [twoXor]); simp at this
  · have := hK (K, false) (by simp [twoXor]); simp at this

/-- THM-J (IA depends on the count). Two perfectly correlated agents violate IA; described as one
agent, the same tree satisfies it. -/
theorem ia_depends_on_count :
    ¬ IA (C := fun _ => Bool) (fun (_ : Fin 2) (h : Bool) => h) ∧
    IA (C := fun _ => Bool) (fun (_ : Fin 1) (h : Bool) => h) := by
  refine ⟨(butFor_undefined_without_ia).1, fun k => ⟨k 0, funext fun i => by fin_cases i; rfl⟩⟩

/-- THM-K (agreement of several = coherence of one). Two wills agree iff their intersection,
taken as one merged will, is non-empty. The truth value of agreement survives merging; the
classification of failure (disagreement between parties vs incoherence of one) does not. -/
theorem agr_two_iff_merged [DecidableEq α] (W : Fin 2 → Finset α) :
    Agr W ↔ (W 0 ∩ W 1).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, Finset.mem_inter.2 ⟨hx 0, hx 1⟩⟩
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, fun i => by fin_cases i; exacts [hx.1, hx.2]⟩

end Agree.Persistence
