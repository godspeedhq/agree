/-
Agree.Consolidate: repairs for the Lean audit (F5, F6, F12, F13, F14).

(a) Machine-checked Padoa pairs for P1a (branching), P1b (time), P2 (choice vs nature),
    P2 (cross-time act types), P3 (information), and also P5 (proposition assignment), following
    25.THM1. All of them live in one record `Prim` that carries a datum for every primitive, so
    "agree on every other primitive" is an equality of one projection.
    STATUS: every pair here is BY CONSTRUCTION. `Prim` is a free product: each field can be varied
    with the others fixed, so non-definability holds as soon as the separated notion actually reads
    the varied field. What the pairs check is (i) that the notion is stated with the existing
    definitions (`Moment.Guarantees`, `Knows`), (ii) that it really depends on the target field, and
    (iii) that the pair is the one the paper describes. No law linking primitives is imposed, so the
    pairs say nothing about independence under extra laws.

(b) Bridges: Limits/Infinite vs Chains (and Tree), Reconceive vs Trust (63), Powers vs Hohfeld.
-/
import Agree.Primitives
import Agree.Tree
import Agree.Knowledge
import Agree.Chains
import Agree.Limits
import Agree.Infinite
import Agree.Trust
import Agree.Reconceive
import Agree.Powers
import Agree.Hohfeld

namespace Agree.Consolidate

open Set

/-! ## (a) Padoa pairs for P1a, P1b, P2, P3 (and P5) -/

/-- One small model carrying a datum for each primitive. Histories through the present moment are
`Bool`; agents are `Fin 2` (`0` = i, `1` = j); rounds are `ℕ` (round 0 = the present moment).
* `poss` (P1a, branching): which histories through the present moment are possible.
* `actual` (linear time): which history is actual.
* `course` (P1b, time): i's performance at each round, round 0 being the present.
* `ch` (P2, choice): each agent's cell of each history at the present moment.
* `ty` (P2, act types): the act type of a cell at round `t` (cross-time identification).
* `info` (P3, information): each agent's information about the history (its `π`, 27.DEF1).
* `will` (P4a): each agent's will, as a function of the history (so it can be unknown to others).
* `eval` (P4b): each agent's evaluation.
* `val` (P5): which proposition each sentence (`Bool`) expresses. -/
structure Prim where
  poss : Set Bool
  actual : Bool
  course : ℕ → Bool
  ch : Fin 2 → Bool → Bool
  ty : ℕ → Bool → Bool
  info : Fin 2 → Bool → Bool
  will : Fin 2 → Bool → Set Bool
  eval : Fin 2 → Bool → ℕ
  val : Bool → Set Bool

/-- The base model: both histories possible; the actual one is `true`; i always performs; i's cell
is the history (i chooses the branch), j has one cell; act types are labelled by the cell at every
round; both agents see the history; i's will is "the history as it is" (so it varies with the
history), j's will is `{true}`; flat evaluations; sentence `true` expresses `{true}`. -/
def base : Prim where
  poss := univ
  actual := true
  course := fun _ => true
  ch := fun i h => if i = 0 then h else false
  ty := fun _ c => c
  info := fun _ h => h
  will := fun i h => if i = 0 then {h} else {true}
  eval := fun _ _ => 0
  val := fun s => if s then {true} else univ

theorem prop_ne {P Q : Prop} (hP : P) (hQ : ¬ Q) : P ≠ Q := fun h => hQ (h ▸ hP)

/-! ### P1a: branching (keep linear time) -/

/-- Everything except branching: actual history, course, choices, act types, information, wills,
evaluations, proposition assignment. -/
def restP1a (m : Prim) := (m.actual, m.course, m.ch, m.ty, m.info, m.will, m.eval, m.val)

/-- Necessity of agreement (23.THM6): every possible history lies in every agent's actual will. -/
def NecessaryAgr (m : Prim) : Prop := ∀ h ∈ m.poss, ∀ i, h ∈ m.will i m.actual

/-- Agreement holds on the actual history. -/
def ActualAgr (m : Prim) : Prop := ∀ i, m.actual ∈ m.will i m.actual

/-- The linear model: only the actual history is possible. -/
def linearP1a : Prim := { base with poss := {true} }

/-- P1a Padoa pair (25.THM1, row "P1, branching") [by construction]. Held equal: `actual`,
`course`, `ch`, `ty`, `info`, `will`, `eval`, `val`. Varied: `poss` (`{true}` vs `univ`).
In both models the parties agree on the actual history; in the linear one the agreement is
necessary, in the branching one it is contingent. So necessity of agreement is not definable
without branching. -/
theorem p1a_padoa :
    restP1a linearP1a = restP1a base ∧ ActualAgr linearP1a ∧ ActualAgr base ∧
      NecessaryAgr linearP1a ∧ ¬ NecessaryAgr base ∧
      ¬ ∃ F : _ → Prop, ∀ m, NecessaryAgr m = F (restP1a m) := by
  have h1 : NecessaryAgr linearP1a := by
    intro h hh i
    simp only [linearP1a, base, mem_singleton_iff] at hh ⊢
    subst hh; fin_cases i <;> simp
  have h2 : ¬ NecessaryAgr base := by
    intro h
    have := h false (mem_univ _) 1
    simp [base] at this
  refine ⟨rfl, ?_, ?_, h1, h2, ?_⟩
  · intro i; fin_cases i <;> simp [linearP1a, base]
  · intro i; fin_cases i <;> simp [base]
  · exact not_definable_of_pair restP1a NecessaryAgr linearP1a base rfl (prop_ne h1 h2)

/-! ### P1b: time (keep a single moment) -/

/-- Everything except time: all other fields, and of `course` only its present value. -/
def restP1b (m : Prim) :=
  (m.poss, m.actual, m.course 0, m.ch, m.ty, m.info, m.will, m.eval, m.val)

/-- i keeps (performs at every later round). -/
def Kept (m : Prim) : Prop := ∀ t, 1 ≤ t → m.course t = true

/-- The broken model: i performs at the present round only. -/
def brokenP1b : Prim := { base with course := fun t => decide (t = 0) }

/-- P1b Padoa pair (25.THM1, row "P1, time") [by construction]. Held equal: `poss`, `actual`,
`course 0` (the one-moment data), `ch`, `ty`, `info`, `will`, `eval`, `val`. Varied: `course` at
rounds `≥ 1`. The kept and the broken promise have the same one-moment model; keeping vs breach is
not definable without time. -/
theorem p1b_padoa :
    restP1b base = restP1b brokenP1b ∧ Kept base ∧ ¬ Kept brokenP1b ∧
      ¬ ∃ F : _ → Prop, ∀ m, Kept m = F (restP1b m) := by
  have h1 : Kept base := fun _ _ => rfl
  have h2 : ¬ Kept brokenP1b := fun h => by simpa [brokenP1b] using h 1 le_rfl
  exact ⟨rfl, h1, h2, not_definable_of_pair restP1b Kept base brokenP1b rfl (prop_ne h1 h2)⟩

/-! ### P2: choice (agent vs nature) -/

/-- Everything except the choice partitions. -/
def restP2 (m : Prim) := (m.poss, m.actual, m.course, m.ty, m.info, m.will, m.eval, m.val)

/-- i can ensure the actual-type outcome `true` by a real cell (14.THM5's `Guarantees`, with `K`
required to be a cell that some history falls in). The basis of difference-making and dstit. -/
def CanEnsure (m : Prim) : Prop :=
  ∃ h₀, Moment.Guarantees (C := fun _ => Bool) m.ch 0 (m.ch 0 h₀) (fun h => h = true)

/-- Nature's model: i has one cell, so the branch is nature's. -/
def natureP2 : Prim := { base with ch := fun _ _ => false }

/-- P2 Padoa pair (25.THM1, row "P2, choice") [by construction]. Held equal: `poss`, `actual`,
`course`, `ty`, `info`, `will`, `eval`, `val` (same tree, same attitudes). Varied: `ch 0`
(identity vs constant). In one model the branch is i's choice and i can ensure `true`; in the other
it is nature's and i cannot. -/
theorem p2_choice_padoa :
    restP2 base = restP2 natureP2 ∧ CanEnsure base ∧ ¬ CanEnsure natureP2 ∧
      ¬ ∃ F : _ → Prop, ∀ m, CanEnsure m = F (restP2 m) := by
  have h1 : CanEnsure base := ⟨true, fun h hh => by simpa [base] using hh⟩
  have h2 : ¬ CanEnsure natureP2 := by
    rintro ⟨h₀, hg⟩
    have := hg false (by simp [natureP2])
    simp at this
  exact ⟨rfl, h1, h2, not_definable_of_pair restP2 CanEnsure base natureP2 rfl (prop_ne h1 h2)⟩

/-! ### P2: act types across time (one agent, two rounds) -/

/-- Everything except the cross-time identification of act types (partitions included). -/
def restP2t (m : Prim) := (m.poss, m.actual, m.course, m.ch, m.info, m.will, m.eval, m.val)

/-- "Doing it again" (14.REV3): the act i performs on the actual history, at round 1, is of the same
type as at round 0. -/
def Again (m : Prim) : Prop := m.ty 1 (m.ch 0 m.actual) = m.ty 0 (m.ch 0 m.actual)

/-- The swapped identification: at rounds `≥ 1` the cell labels are exchanged. -/
def swappedP2t : Prim := { base with ty := fun t c => if t = 0 then c else !c }

/-- P2 cross-time act-type Padoa pair (25.THM1, row "P2, act types"; answers F6) [by construction].
Held equal: `poss`, `actual`, `course`, `ch` (same partitions), `info`, `will`, `eval`, `val`.
Varied: `ty` at round 1. Same agent, same cells; whether i "does the same act again" differs.
Unlike `Directed.identification_padoa` (cross-agent), this identifies one agent's acts across
moments. Caveat: the partition at each round is the fixed cell type `Bool`; `ch` is given only at
the present moment. -/
theorem p2_types_padoa :
    restP2t base = restP2t swappedP2t ∧ Again base ∧ ¬ Again swappedP2t ∧
      ¬ ∃ F : _ → Prop, ∀ m, Again m = F (restP2t m) := by
  have h1 : Again base := rfl
  have h2 : ¬ Again swappedP2t := by simp [Again, swappedP2t, base]
  exact ⟨rfl, h1, h2, not_definable_of_pair restP2t Again base swappedP2t rfl (prop_ne h1 h2)⟩

/-! ### P3: information -/

/-- Everything except information. -/
def restP3 (m : Prim) := (m.poss, m.actual, m.course, m.ch, m.ty, m.will, m.eval, m.val)

/-- j knows i's will (27.DEF1 `Knows`, with the proposition "i's will is what it actually is"). -/
def KnowsWill (m : Prim) : Prop :=
  Knows (m.info 1) {h | m.will 0 h = m.will 0 m.actual} m.actual

/-- The blind model: j cannot tell the histories apart. -/
def blindP3 : Prim := { base with info := fun i h => if i = 0 then h else false }

/-- P3 Padoa pair (25.THM1, row "P3, ~ᵢ") [by construction]. Held equal: `poss`, `actual`,
`course`, `ch`, `ty`, `will`, `eval`, `val` (same tree, choices, attitudes). Varied: `info 1`
(j's information; i's is unchanged). In one model j can tell i's will, in the other it cannot. -/
theorem p3_padoa :
    restP3 base = restP3 blindP3 ∧ KnowsWill base ∧ ¬ KnowsWill blindP3 ∧
      ¬ ∃ F : _ → Prop, ∀ m, KnowsWill m = F (restP3 m) := by
  have h1 : KnowsWill base := fun ω hω => by simp_all [base]
  have h2 : ¬ KnowsWill blindP3 := by
    intro h
    have := h false (by simp [blindP3])
    simp [blindP3, base] at this
  exact ⟨rfl, h1, h2, not_definable_of_pair restP3 KnowsWill base blindP3 rfl (prop_ne h1 h2)⟩

/-! ### P5: proposition assignment (25.THM1's P5 row; the existing `hyper_padoa` is different) -/

/-- Everything except the sentence-to-proposition assignment. -/
def restP5 (m : Prim) := (m.poss, m.actual, m.course, m.ch, m.ty, m.info, m.will, m.eval)

/-- Agreement that sentence `true` holds: every actual will lies inside its proposition. -/
def AgreeThat (m : Prim) : Prop := ∀ i, m.will i m.actual ⊆ m.val true

def reassignedP5 : Prim := { base with val := fun s => if s then {false} else univ }

/-- P5 Padoa pair (25.THM1, row "P5") [by construction]. Held equal: all attitudes and every
other field. Varied: `val true`. Same attitudes on outcomes; agreement-that differs. -/
theorem p5_padoa :
    restP5 base = restP5 reassignedP5 ∧ AgreeThat base ∧ ¬ AgreeThat reassignedP5 ∧
      ¬ ∃ F : _ → Prop, ∀ m, AgreeThat m = F (restP5 m) := by
  have h1 : AgreeThat base := by intro i; fin_cases i <;> simp [base]
  have h2 : ¬ AgreeThat reassignedP5 := by
    intro h
    have := h 1
    simp [reassignedP5, base] at this
  exact ⟨rfl, h1, h2, not_definable_of_pair restP5 AgreeThat base reassignedP5 rfl (prop_ne h1 h2)⟩

/-! ## (b1) Branching time: Limits and Infinite vs Chains -/

section LimitsChains

variable {M : Type*} [PartialOrder M]

/-- `Limits.Undivided` is `Chains.Undivided` [immediate: same body]. -/
theorem undivided_iff (h h' : Set M) (m : M) :
    Limits.Undivided h h' m ↔ Chains.Undivided h h' m := Iff.rfl

/-- `Limits.NC` implies `Chains.NC` (cell types constant) [immediate]. `Limits.NC` quantifies over
all sets of moments; `Chains.NC` only over histories (maximal chains). -/
theorem limits_nc_chains {ι C : Type*} (ch : ι → M → Set M → C) (hNC : Limits.NC ch) :
    Chains.NC (C := fun _ _ => C) ch :=
  fun i m h h' _ _ hm hm' hu => hNC i m h h' hm hm' hu

/-- In a linear order the only history is `univ`. -/
theorem history_univ {L : Type*} [LinearOrder L] {h : Set L} (hh : Chains.IsHistory h) :
    h = univ :=
  hh.2 (fun a _ b _ _ => le_total a b) (subset_univ h)

/-- The converse fails [substance, small]. On the three-moment line `0 < 1 < 2`, the cell "does
the set contain 2?" is constant on histories (there is one, `univ`), so `Chains.NC` holds; but it
separates `univ` from the non-maximal chain `{0, 1}`, undivided at `0`, so `Limits.NC` fails. -/
theorem chains_nc_not_limits :
    ∃ ch : Unit → Fin 3 → Set (Fin 3) → Prop,
      Chains.NC (C := fun _ _ => Prop) ch ∧ ¬ Limits.NC ch := by
  refine ⟨fun _ _ s => (2 : Fin 3) ∈ s, ?_, ?_⟩
  · intro i m h h' hh hh' _ _ _
    simp only [history_univ hh, history_univ hh']
  · intro hNC
    have := hNC () 0 univ {0, 1} (mem_univ _) (by simp) ⟨1, by decide, mem_univ _, by simp⟩
    simp at this

/-- L.THM1 holds for `Chains.NC` on histories [substance, small]: Limits' stronger NC is not
needed for it. -/
theorem chains_nc_inseparable {ι : Type*} {C : ι → M → Type*} {ch : ∀ i m, Set M → C i m}
    (hNC : Chains.NC ch) {h h' : Set M} (hh : Chains.IsHistory h) (hh' : Chains.IsHistory h')
    (hD : Limits.NoMax (h ∩ h')) : ∀ i, ∀ m ∈ h ∩ h', ch i m h = ch i m h' := by
  intro i m hm
  obtain ⟨m', hm', hlt⟩ := hD m hm
  exact hNC i m h h' hh hh' hm.1 hm.2 ⟨m', hlt, hm'.1, hm'.2⟩

/-- L.THM2 for Chains histories [substance, small]: the chain and downward-closure hypotheses of
`Limits.no_limit_split_of_lub` are discharged by `IsHistory` plus no backward branching. -/
theorem histories_no_limit_split (hT : Chains.NoBackBranch M) {h h' : Set M}
    (hh : Chains.IsHistory h) (hh' : Chains.IsHistory h') (a b : M) (ha : a ∈ h) (ha' : a ∉ h')
    (hb : b ∈ h') (hb' : b ∉ h) (ℓ : M) (hub : ∀ d ∈ h ∩ h', d ≤ ℓ)
    (hlub : ∀ u, (∀ d ∈ h ∩ h', d ≤ u) → ℓ ≤ u) :
    ℓ ∈ h ∩ h' ∧ ∀ d ∈ h ∩ h', d ≤ ℓ :=
  Limits.no_limit_split_of_lub h h' hh.1 hh'.1
    (fun _ _ hxy hy => Chains.history_down hT hh hy hxy)
    (fun _ _ hxy hy => Chains.history_down hT hh' hy hxy) a b ha ha' hb hb' ℓ hub hlub

/-- `Chains.IA` at `m` is one-moment IA (`Tree.Moment.IA`) on the histories through `m`
[immediate, via `Moment.ia_iff`]. -/
theorem chains_ia_iff_moment {ι : Type*} {C : ι → M → Type*} (ch : ∀ i m, Set M → C i m) (m : M) :
    Chains.IA ch m ↔
      Moment.IA (H := {h : Set M // Chains.IsHistory h ∧ m ∈ h}) (fun i h => ch i m h.1) := by
  rw [Moment.ia_iff]
  constructor
  · rintro hIA k
    obtain ⟨h, hh, hm, hk⟩ := hIA k
    exact ⟨⟨h, hh, hm⟩, hk⟩
  · rintro hIA k
    obtain ⟨⟨h, hh, hm⟩, hk⟩ := hIA k
    exact ⟨h, hh, hm, hk⟩

end LimitsChains

section InfiniteChains

variable {ι M : Type*} (Succ : M → Type*) (C : ι → M → Type*) (cell : ∀ i m, Succ m → C i m)

/-- `Infinite.IA` at `m` is one-moment IA on the successors of `m` [immediate]. -/
theorem infinite_ia_iff_moment (m : M) :
    Infinite.IA Succ C cell m ↔ Moment.IA (H := Succ m) (fun i => cell i m) :=
  (Moment.ia_iff _).symm

/-- Bridge `Infinite.IA ↔ Chains.IA` at one moment [substance, small]. Given a partial order `P`
of moments, a moment `p` corresponding to `m`, and a map `next` sending each history through `p`
to the successor of `m` it passes through, such that every successor is reached (`hsurj`) and the
Chains cells factor through it (`hfac`, which is NC at `p`, cf. `Tree.Moment.nc_iff_factors`),
the two IA notions agree. No embedding of a whole `Infinite` structure into `Chains` is built. -/
theorem infinite_ia_iff_chains {P : Type*} [PartialOrder P] (m₀ : M)
    (chP : ∀ i (_ : P), Set P → C i m₀) (p : P) (next : {h : Set P // Chains.IsHistory h ∧ p ∈ h} → Succ m₀)
    (hsurj : Function.Surjective next) (hfac : ∀ i h, chP i p h.1 = cell i m₀ (next h)) :
    Chains.IA (C := fun i _ => C i m₀) chP p ↔ Infinite.IA Succ C cell m₀ := by
  constructor
  · intro hIA k
    obtain ⟨h, hh, hp, hk⟩ := hIA k
    exact ⟨next ⟨h, hh, hp⟩, fun i => (hfac i ⟨h, hh, hp⟩).symm.trans (hk i)⟩
  · intro hIA k
    obtain ⟨s, hs⟩ := hIA k
    obtain ⟨⟨h, hh, hp⟩, rfl⟩ := hsurj s
    exact ⟨h, hh, hp, fun i => (hfac i ⟨h, hh, hp⟩).trans (hs i)⟩

end InfiniteChains

/-! ## (b2) Reconceive (85) vs Trust (63) -/

section Reconceive

variable {Θ : Type*} (pred : Θ → ℕ → Bool) (rank : Θ → ℕ) (rec : ℕ → Bool) (n : ℕ)

/-- 85's `Fits` is 63's `Fits` as a set [immediate: same body]. -/
theorem fits_eq : Reconceive.Fits pred rec n = {θ | Trust.Fits pred rec n θ} := rfl

/-- With awareness `univ`, 85's filtered belief is 63's `Believed` [immediate]. -/
theorem believed_iff (θ : Θ) :
    Reconceive.BelA univ rank (Reconceive.Fits pred rec n) θ ↔
      Trust.Believed pred rank rec n θ :=
  ⟨fun h => ⟨h.2.1, fun θ' h' => h.2.2 θ' trivial h'⟩,
   fun h => ⟨trivial, h.1, fun θ' _ h' => h.2 θ' h'⟩⟩

/-- With awareness `univ`, 85's `ExpectsA` is 63's `Expects` [immediate]. -/
theorem expects_iff :
    Reconceive.ExpectsA pred univ rank rec n ↔ Trust.Expects pred rank rec n := by
  simp only [Reconceive.ExpectsA, Trust.Expects, believed_iff]

/-- 63.THM1 recovered from 85's aware version [immediate]: the claim "63.THM1 survives" is now a
derivation, not a docstring. -/
theorem restore_from_reconceive {t : ℕ} (ht : t < n) (hbreach : rec t = false)
    (he : Trust.Expects pred rank rec n) : ∃ θ, pred θ t = false ∧ pred θ n = true := by
  obtain ⟨θ, -, h⟩ := Reconceive.restore_needs_aware_fallible pred univ rank rec ht hbreach
    ((expects_iff pred rank rec n).2 he)
  exact ⟨θ, h⟩

end Reconceive

/-! ## (b3) Powers (92) into Hohfeld (90)

What is kept: bearer, the party owed to (as `some`), content, and the source label
(`self ↦ commit none`, `proc p ↦ commit (some p)`, `indep ↦ indep ()`); duties as Hohfeld duties;
`pow` as Hohfeld powers.
What is lost: (1) Powers has no beneficiary field: `ben := ∅`. (2) Powers' power is content-free,
so the Hohfeld power holds for every content `α` or none (`power_content_free`). (3) `ent`
(entrenchment) and `acc` (acceptance attitudes) have no image in the frame (`toFrame_forgets`).
(4) The frame's duty position forgets the source (`self`/`proc`/`indep`); `bondsOf` keeps it. -/

section PowersHohfeld

variable {ι K : Type*}

def srcMap : Powers.Src ι → Hohfeld.Source (Option ι) Unit
  | .self => .commit none
  | .proc p => .commit (some p)
  | .indep => .indep ()

theorem srcMap_injective : Function.Injective (srcMap (ι := ι)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [srcMap]

/-- A Powers bond as a Hohfeld bond (no beneficiaries). -/
def toHBond (b : Powers.Bond ι K) : Hohfeld.Bond ι (Option ι) Unit K :=
  ⟨b.bearer, some b.owedTo, ∅, srcMap b.src, b.content⟩

/-- No Powers information is lost on bonds [substance, small]. -/
theorem toHBond_injective : Function.Injective (toHBond (ι := ι) (K := K)) := by
  rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
  simp only [toHBond, Hohfeld.Bond.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl, -, hs, rfl⟩ := h
  rw [srcMap_injective hs]

def bondsOf (s : Powers.St ι K) : Set (Hohfeld.Bond ι (Option ι) Unit K) := toHBond '' s.duty

/-- Duties are preserved and reflected [immediate]. -/
theorem bduty_iff (s : Powers.St ι K) (x y : ι) (φ : K) :
    Hohfeld.BDuty (bondsOf s) x y φ ↔
      ∃ b ∈ s.duty, b.bearer = x ∧ b.owedTo = y ∧ b.content = φ := by
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h1, h2, h3⟩
    exact ⟨b, hb, h1, Option.some.inj h2, h3⟩
  · rintro ⟨b, hb, h1, h2, h3⟩
    exact ⟨toHBond b, ⟨b, hb, rfl⟩, h1, by simp [toHBond, h2], h3⟩

/-- A Powers state as a Hohfeld frame: duties from the bonds, `power` from `pow`
(`(p, x) ∈ pow`: p can alter x's positions). -/
def toFrame (s : Powers.St ι K) : Hohfeld.Frame ι K :=
  ⟨fun x y φ k => match k with
    | .duty => Hohfeld.BDuty (bondsOf s) x y φ
    | .power => (x, y) ∈ s.pow⟩



/-- Duty in the frame is a Powers duty [immediate]. -/
theorem toFrame_duty (s : Powers.St ι K) (x y : ι) (φ : K) :
    Hohfeld.Duty (toFrame s) x y φ ↔
      ∃ b ∈ s.duty, b.bearer = x ∧ b.owedTo = y ∧ b.content = φ :=
  bduty_iff s x y φ

/-- The duty part agrees with Hohfeld's own `toFrame` of the bond set [immediate]. -/
theorem toFrame_duty_hohfeld [BooleanAlgebra K] (s : Powers.St ι K) (x y : ι) (φ : K) :
    Hohfeld.Duty (toFrame s) x y φ ↔ Hohfeld.Duty (Hohfeld.toFrame (bondsOf s)) x y φ :=
  ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- Powers' `pow` is Hohfeld's power [by construction]. -/
theorem toFrame_power (s : Powers.St ι K) (p x : ι) (α : K) :
    Hohfeld.Power (toFrame s) p x α ↔ (p, x) ∈ s.pow := Iff.rfl

/-- Lost: content-relativity. A Powers power is a power for every content or none [immediate]. -/
theorem power_content_free (s : Powers.St ι K) (p x : ι) (α β : K) :
    Hohfeld.Power (toFrame s) p x α ↔ Hohfeld.Power (toFrame s) p x β := Iff.rfl

/-- Lost: entrenchment and acceptance attitudes [immediate]. -/
theorem toFrame_forgets (s : Powers.St ι K) (e : Set (ι × ι)) (a : Set (ι × K)) :
    toFrame { s with ent := e, acc := a } = toFrame s := rfl

/-- The image satisfies Hohfeld's eight laws [immediate, via `laws_iff_frame`]. -/
theorem toFrame_laws [BooleanAlgebra K] (s : Powers.St ι K) : Hohfeld.Laws (Hohfeld.toEight (toFrame s)) :=
  (Hohfeld.laws_iff_frame _).2 ⟨_, rfl⟩

/-- Operational meaning (92 → 90): a promise creates the Hohfeld duty [substance, small]. -/
theorem promise_duty (ac : Bool) (s : Powers.St ι K) (x y : ι) (φ : K) :
    Hohfeld.Duty (toFrame (Powers.step ac s (.promise x y φ))) x y φ := by
  rw [toFrame_duty]
  refine ⟨⟨x, y, φ, .self⟩, ?_, rfl, rfl, rfl⟩
  simp [Powers.step, Powers.Can, Powers.eff]

/-- Accepting a procedure confers the Hohfeld power on its holder [substance, small]. -/
theorem accept_power (ac : Bool) (s : Powers.St ι K) (x p : ι) (e : Bool) (α : K) :
    Hohfeld.Power (toFrame (Powers.step ac s (.accept x p e))) p x α := by
  rw [toFrame_power]
  simp [Powers.step, Powers.Can, Powers.eff]

/-- Revoking a non-entrenched power leaves x immune (Hohfeld) to p [substance, small]. -/
theorem revoke_immunity (ac : Bool) (s : Powers.St ι K) (x p : ι) (hne : (p, x) ∉ s.ent)
    (α : K) : Hohfeld.Immunity (toFrame (Powers.step ac s (.revoke x p))) x p α := by
  show ¬ (p, x) ∈ (Powers.step ac s (.revoke x p)).pow
  by_cases hp : (p, x) ∈ s.pow
  · simp [Powers.step, Powers.Can, Powers.eff, hp, hne]
  · simp [Powers.step, Powers.Can, hp]

/-- An entrenched power survives an attempted revocation [substance, small]: entrenchment is
x's disability (as to revoking), which the frame does not record but the dynamics enforce. -/
theorem entrenched_power (ac : Bool) (s : Powers.St ι K) (x p : ι) (hp : (p, x) ∈ s.pow)
    (he : (p, x) ∈ s.ent) (α : K) :
    Hohfeld.Power (toFrame (Powers.step ac s (.revoke x p))) p x α := by
  show (p, x) ∈ (Powers.step ac s (.revoke x p)).pow
  simp [Powers.step, Powers.Can, he, hp]

end PowersHohfeld

end Agree.Consolidate
