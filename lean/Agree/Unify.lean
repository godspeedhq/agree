/-
Agree.Unify (scratch, not in the repo). Bridges for the core-decomposition review.

(a) Three T_S notions: TS67 (`Obligation.TS`, no independent obligations), TS90
    (`Hohfeld.AllCommit`), TS92 (`Powers`: every power and duty along the run traces to an act of
    the subject or bearer; equivalently, R_0 has no duties and no powers). Translations,
    implications, and the separating counterexample (92.CEX2 as TS67 ∧ TS90 ∧ ¬TS92).
(b) Vows: `Powers` instantiated at `Option ι` (owedTo = none is a vow); 92.THM1-2 survive.
(c) Acceptance of a *procedure* as a kept fork `accP : Bool` (distinct from 92's `ac`, which is
    acceptance of a *decision*); 89.THM15 restated conditionally; Padoa pairs.
(d) A time bridge (58.OPEN1, partial): ℕ-clocks transported along an order isomorphism onto a
    history; per-history attitudes glued to moment-indexed attitudes under compatibility.
(e) `Belief.Cg` with the knowledge operator is `Common.CK`; `JointWill.ov` is `agreementSet`.

Every fork (T_S/T_N, `ac`, `accP`, natural powers) stays a separate parameter: nothing here
chooses a branch.
-/
import Mathlib
import Agree.Obligation
import Agree.Directed
import Agree.Hohfeld
import Agree.Powers
import Agree.Collective
import Agree.Belief
import Agree.Common
import Agree.JointWill
import Agree.Profiles
import Agree.Commitment
import Agree.Chains

namespace Agree.Unify

open Set

/-! ## A. Three T_S notions -/

section TS67and90

variable {H Ag : Type*}

/-- T_S67: 67's "no independent obligations" (one party, one moment). -/
def TS67 (M : Obligation.NormModel H) : Prop := Obligation.TS M

/-- T_S90: 90's "every bond is commitment-sourced". -/
def TS90 {Ag Act N K : Type*} (S : Set (Hohfeld.Bond Ag Act N K)) : Prop := Hohfeld.AllCommit S

/-- 67's model as an 87 `DirModel` (no addressee, no direction, no beneficiaries). -/
def liftDir (M : Obligation.NormModel H) : Directed.DirModel Ag H :=
  ⟨M.acts, M.promised, M.content, none, M.indep, fun _ => none, fun _ => ∅, ∅, fun _ => univ⟩

/-- 87's `Directed.TS` is 67's `TS` on the lift. [Immediate.] -/
theorem directed_ts_iff (M : Obligation.NormModel H) :
    Directed.TS (liftDir (Ag := Ag) M) ↔ TS67 M := Iff.rfl

/-- U.A1 (67 ⇔ 90 along 90's own embedding). T_S67 holds iff the bonds of the lifted model are
all commitment-sourced. (⇒ is 90's `toBonds_ts`; ⇐ is new.) -/
theorem ts67_iff_ts90 (i : Ag) (M : Obligation.NormModel H) :
    TS67 M ↔ TS90 (Hohfeld.toBonds i (liftDir (Ag := Ag) M)) := by
  constructor
  · intro h
    exact Hohfeld.toBonds_ts i (liftDir M) h
  · intro h
    show M.indep = ∅
    refine eq_empty_iff_forall_notMem.2 fun ψ hψ => ?_
    obtain ⟨a, ha⟩ := h _ (Or.inr ⟨ψ, hψ, rfl⟩)
    cases ha

/-- 90's bonds, read back as one 67 model per bearer: the independent part of bearer i. -/
def normOf {Act N : Type*} (S : Set (Hohfeld.Bond Ag Act N (Set H))) (i : Ag) :
    Obligation.NormModel H :=
  ⟨∅, ∃ x ∈ S, x.bearer = i ∧ ∃ a, x.source = .commit a, ∅,
    {φ | ∃ x ∈ S, x.bearer = i ∧ (∃ n, x.source = .indep n) ∧ x.content = φ}⟩

/-- U.A2 (90 ⇔ 67 for every bearer). A bond set is T_S90 iff every bearer's 67 model is T_S67.
For a single bearer, T_S67 is weaker (it says nothing about other bearers). -/
theorem ts90_iff_ts67_all {Act N : Type*} (S : Set (Hohfeld.Bond Ag Act N (Set H))) :
    TS90 S ↔ ∀ i, TS67 (normOf S i) := by
  constructor
  · intro h i
    show {φ | _} = ∅
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro φ ⟨x, hx, -, ⟨n, hn⟩, -⟩
    obtain ⟨a, ha⟩ := h x hx
    rw [hn] at ha
    cases ha
  · intro h x hx
    rcases hs : x.source with a | n
    · exact ⟨a, rfl⟩
    · have hm : x.content ∈ (normOf S x.bearer).indep := ⟨x, hx, rfl, ⟨n, hs⟩, rfl⟩
      have h0 : (normOf S x.bearer).indep = ∅ := h x.bearer
      rw [h0] at hm
      exact absurd hm (notMem_empty _)

end TS67and90

section TS92

variable {ι K : Type*}

open Powers

/-- 92's source tags as 90's: own act and procedure both count as `commit` (the act is a promise
or acceptance by the bearer); `indep` stays independent. -/
def srcTo : Src ι → Hohfeld.Source (Option ι) Unit
  | .self => .commit none
  | .proc p => .commit (some p)
  | .indep => .indep ()

/-- A 92 bond as a 90 bond (owed-to made optional, no beneficiaries). -/
def bondTo (b : Bond ι K) : Hohfeld.Bond ι (Option ι) Unit K :=
  ⟨b.bearer, some b.owedTo, ∅, srcTo b.src, b.content⟩

/-- The 90 bond set of a 92 state. -/
def stBonds (s : St ι K) : Set (Hohfeld.Bond ι (Option ι) Unit K) := bondTo '' s.duty

theorem ts90_stBonds_iff (s : St ι K) : TS90 (stBonds s) ↔ ∀ b ∈ s.duty, b.src ≠ .indep := by
  constructor
  · intro h b hb hi
    obtain ⟨a, ha⟩ := h _ ⟨b, hb, rfl⟩
    simp [bondTo, srcTo, hi] at ha
  · rintro h _ ⟨b, hb, rfl⟩
    have := h b hb
    rcases hs : b.src with _ | p | _
    · exact ⟨none, by simp [bondTo, srcTo, hs]⟩
    · exact ⟨some p, by simp [bondTo, srcTo, hs]⟩
    · exact absurd hs this

/-- The conclusion of 92.THM1 at one time: powers trace to the subject's acceptance, duties to an
act of the bearer. -/
def TracedAt (ac : Bool) (h : ℕ → Act ι K) (t : ℕ) (s : St ι K) : Prop :=
  (∀ q ∈ s.pow, ∃ r < t, ∃ e, h r = .accept q.2 q.1 e) ∧ ∀ b ∈ s.duty, Traced ac h t b

/-- T_S92 of a trajectory (R_0, h): every state along the run is traced. This is a property of
the trajectory, not of a state (see `tnPower_reachable`). -/
def TS92 (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) : Prop :=
  ∀ t, TracedAt ac h t (run ac R0 h t)

/-- T_S92 as "reachable from empty": the state at t is produced from `empty` by the same acts. -/
def ReachEmpty (ac : Bool) (s : St ι K) : Prop := ∃ (h : ℕ → Act ι K) (t : ℕ), run ac empty h t = s

/-- 92.THM1 generalised: the proof of `ts_traced` uses only that R_0 has no duties and no powers;
entrenchments and acceptance attitudes in R_0 are irrelevant. -/
theorem traced_of_clean (ac : Bool) (R0 : St ι K) (hd : R0.duty = ∅) (hp : R0.pow = ∅)
    (h : ℕ → Act ι K) : ∀ t, TracedAt ac h t (run ac R0 h t)
  | 0 => by
    refine ⟨fun q hq => ?_, fun b hb => ?_⟩
    · simp [run, hp] at hq
    · simp [run, hd] at hb
  | t + 1 => by
    obtain ⟨ihp, ihd⟩ := traced_of_clean ac R0 hd hp h t
    have monop : ∀ q ∈ (run ac R0 h t).pow, ∃ s < t + 1, ∃ e, h s = .accept q.2 q.1 e := by
      intro q hq; obtain ⟨s, hs, e, he⟩ := ihp q hq; exact ⟨s, by omega, e, he⟩
    have monod : ∀ b ∈ (run ac R0 h t).duty, Traced ac h (t + 1) b :=
      fun b hb => traced_mono (ihd b hb)
    simp only [TracedAt, run, step]
    split_ifs with hc
    · cases ha : h t with
      | noop => rw [ha] at hc; exact ⟨monop, monod⟩
      | promise x y φ =>
        refine ⟨monop, fun b hb => ?_⟩
        simp only [eff, mem_insert_iff] at hb
        rcases hb with rfl | hb
        · exact Or.inl ⟨rfl, t, by omega, Or.inl ha⟩
        · exact monod b hb
      | accept x p e =>
        refine ⟨fun q hq => ?_, monod⟩
        simp only [eff, mem_insert_iff] at hq
        rcases hq with rfl | hq
        · exact ⟨t, by omega, e, ha⟩
        · exact monop q hq
      | decide p x y φ =>
        rw [ha] at hc
        refine ⟨monop, fun b hb => ?_⟩
        simp only [eff, mem_insert_iff] at hb
        rcases hb with rfl | hb
        · obtain ⟨s, hs, e, he⟩ := ihp (p, x) hc
          exact Or.inr ⟨p, rfl, s, by omega, e, he⟩
        · exact monod b hb
      | revoke x p =>
        exact ⟨fun q hq => monop q (by simp only [eff, mem_sdiff] at hq; exact hq.1), monod⟩
      | annul x p =>
        refine ⟨fun q hq => monop q (by simp only [eff, mem_sdiff] at hq; exact hq.1),
          fun b hb => monod b ?_⟩
        simp only [eff, mem_ofPred_eq] at hb; exact hb.1
      | acceptDec x p φ =>
        refine ⟨monop, fun b hb => ?_⟩
        simp only [eff] at hb
        split_ifs at hb with hac
        · rcases (mem_insert_iff.1 hb) with rfl | hb
          · exact Or.inl ⟨rfl, t, by omega, Or.inr ⟨hac, ha⟩⟩
          · exact monod b hb
        · exact monod b hb
    · exact ⟨monop, monod⟩

/-- U.A3 (characterisation of T_S92 by R_0). T_S92 holds for every act history iff R_0 has no
duties and no powers. (⇐ generalises 92.THM1; ⇒ reads t = 0.) -/
theorem ts92_iff_clean (ac : Bool) (R0 : St ι K) :
    (∀ h, TS92 ac R0 h) ↔ R0.duty = ∅ ∧ R0.pow = ∅ := by
  constructor
  · intro H
    obtain ⟨hp, hd⟩ := H (fun _ => .noop) 0
    refine ⟨eq_empty_iff_forall_notMem.2 fun b hb => ?_,
      eq_empty_iff_forall_notMem.2 fun q hq => ?_⟩
    · rcases hd b hb with ⟨-, s, hs, -⟩ | ⟨-, -, s, hs, -⟩ <;> omega
    · obtain ⟨s, hs, -⟩ := hp q hq; omega
  · rintro ⟨hd, hp⟩ h
    exact traced_of_clean ac R0 hd hp h

/-- 92.THM1 is the case R_0 = empty. [Immediate.] -/
theorem ts92_empty (ac : Bool) (h : ℕ → Act ι K) : TS92 ac empty h :=
  traced_of_clean ac empty rfl rfl h

/-- No step creates an independent bond. -/
theorem step_no_new_indep (ac : Bool) (s : St ι K) (a : Act ι K) (b : Bond ι K)
    (hb : b ∈ (step ac s a).duty) (hi : b.src = .indep) : b ∈ s.duty := by
  unfold step at hb
  split_ifs at hb
  · cases a with
    | noop => exact hb
    | promise x y φ =>
      simp only [eff, mem_insert_iff] at hb
      rcases hb with rfl | hb
      · cases hi
      · exact hb
    | accept => exact hb
    | decide p x y φ =>
      simp only [eff, mem_insert_iff] at hb
      rcases hb with rfl | hb
      · cases hi
      · exact hb
    | revoke => exact hb
    | annul => simp only [eff, mem_ofPred_eq] at hb; exact hb.1
    | acceptDec x p φ =>
      simp only [eff] at hb
      split_ifs at hb
      · rcases mem_insert_iff.1 hb with rfl | hb
        · cases hi
        · exact hb
      · exact hb
  · exact hb

/-- If R_0 has no independent bond, no state along any run has one: T_S90 (hence T_S67 for every
bearer) is preserved. -/
theorem ts90_run (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) (h0 : TS90 (stBonds R0)) :
    ∀ t, TS90 (stBonds (run ac R0 h t)) := by
  rw [ts90_stBonds_iff] at h0
  intro t
  rw [ts90_stBonds_iff]
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro b hb hi
    exact ih b (step_no_new_indep ac _ _ b hb hi) hi

/-- U.A4 (92 ⇒ 90). A T_S92 trajectory has only non-independent bonds at every time. -/
theorem ts92_to_ts90 (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) (H : TS92 ac R0 h) :
    ∀ t, TS90 (stBonds (run ac R0 h t)) := fun t =>
  (ts90_stBonds_iff _).2 fun _ hb => traced_not_indep ((H t).2 _ hb)

/-- U.A5 (92 ⇒ 67, for every bearer). -/
theorem ts92_to_ts67 {H : Type*} (ac : Bool) (R0 : St ι (Set H)) (h : ℕ → Act ι (Set H))
    (Hs : TS92 ac R0 h) : ∀ t i, TS67 (normOf (stBonds (run ac R0 h t)) i) := fun t =>
  (ts90_iff_ts67_all _).1 (ts92_to_ts90 ac R0 h Hs t)

/-- 92.CEX2 with set contents: a natural power, no duties. -/
def natPow : St Bool (Set Bool) := ⟨∅, {(true, false)}, ∅, ∅⟩

def hDec : ℕ → Act Bool (Set Bool) := fun _ => .decide true false true {true}

/-- U.CEX1 (92.CEX2 restated: T_S67 ∧ T_S90 ∧ ¬T_S92). Along the run from a natural power, every
state satisfies T_S90 and every bearer's T_S67, yet the trajectory is not T_S92: at 1 a duty of
`false` traces to no act of `false`. So T_S67/T_S90 (state-wise) are strictly weaker than T_S92. -/
theorem ts67_not_ts92 (ac : Bool) :
    (∀ t i, TS67 (normOf (stBonds (run ac natPow hDec t)) i)) ∧
      (∀ t, TS90 (stBonds (run ac natPow hDec t))) ∧ ¬ TS92 ac natPow hDec := by
  have h90 : ∀ t, TS90 (stBonds (run ac natPow hDec t)) :=
    ts90_run ac natPow hDec ((ts90_stBonds_iff _).2 fun b hb => by simp [natPow] at hb)
  refine ⟨fun t => (ts90_iff_ts67_all _).1 (h90 t), h90, fun H => ?_⟩
  have hb : (⟨false, true, {true}, .proc true⟩ : Bond Bool (Set Bool)) ∈
      (run ac natPow hDec 1).duty := by
    simp [hDec, run, step, Can, eff, natPow]
  rcases (H 1).2 _ hb with ⟨h1, -⟩ | ⟨p, -, s, -, e, he⟩
  · cases h1
  · simp [hDec] at he

/-- U.CEX2 (state-level reachability is not T_S). 92's natural-power state `tnPower` is itself
reachable from `empty` (by an acceptance), though the trajectory starting at it violates T_S92
(92.CEX2). So "reachable from empty" must be read of trajectories (R_0 = empty), not of states. -/
theorem tnPower_reachable (ac : Bool) :
    ReachEmpty ac tnPower ∧
      ¬ TS92 ac tnPower (fun _ => .decide true false true true) := by
  refine ⟨⟨fun _ => .accept false true false, 1, ?_⟩, fun H => ?_⟩
  · simp [run, step, Can, eff, empty, tnPower]
  · obtain ⟨-, hb, hn⟩ := tn_natural_power ac
    exact hn ((H 1).2 _ hb)

end TS92

/-! ## B. Vows: owed-to optional -/

section Vows

variable {ι K : Type*}

open Powers

/-- A bond whose bearer is an agent and whose addressee is optional (`none`: a vow, owed to no
one). -/
structure VBond (ι K : Type*) where
  bearer : ι
  owedTo : Option ι
  content : K
  src : Src ι

def srcMap : Src ι → Src (Option ι)
  | .self => .self
  | .proc p => .proc (some p)
  | .indep => .indep

/-- Vow bonds inside 92's model at agent type `Option ι` (`none` = no one). -/
def VBond.toP (b : VBond ι K) : Bond (Option ι) K := ⟨some b.bearer, b.owedTo, b.content, srcMap b.src⟩

theorem srcMap_injective : Function.Injective (srcMap (ι := ι)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [srcMap]

theorem toP_injective : Function.Injective (VBond.toP (ι := ι) (K := K)) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [VBond.toP, Bond.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl, rfl, h4⟩ := h
  rw [srcMap_injective h4]

/-- Admissible acts: "no one" never acts and is never a procedure; it may only be an addressee. -/
def Adm : Act (Option ι) K → Prop
  | .noop => True
  | .promise x _ _ => x.isSome
  | .accept x p _ => x.isSome ∧ p.isSome
  | .decide p x _ _ => p.isSome ∧ x.isSome
  | .revoke x p => x.isSome ∧ p.isSome
  | .annul x p => x.isSome ∧ p.isSome
  | .acceptDec x p _ => x.isSome ∧ p.isSome

/-- U.B1 (92.THM1 with vows). Under admissible histories, every duty reachable from empty is a
`VBond` (a real bearer, a real procedure), and it is traced. -/
theorem vts_traced (ac : Bool) (h : ℕ → Act (Option ι) K) (hA : ∀ n, Adm (h n)) (t : ℕ) :
    ∀ b ∈ (run ac empty h t).duty, Traced ac h t b ∧ ∃ v : VBond ι K, b = v.toP := by
  intro b hb
  have htr := (ts_traced ac h t).2 b hb
  refine ⟨htr, ?_⟩
  obtain ⟨bb, bo, bc, bs⟩ := b
  rcases htr with ⟨h1, s, -, hs⟩ | ⟨p, h1, s, -, e, he⟩
  · simp only at h1
    subst h1
    have hx : bb.isSome := by
      rcases hs with hs | ⟨-, hs⟩ <;> have := hA s <;> rw [hs] at this
      · exact this
      · exact this.1
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hx
    exact ⟨⟨x, bo, bc, .self⟩, rfl⟩
  · simp only at h1
    subst h1
    have := hA s
    rw [he] at this
    obtain ⟨hx, hp⟩ := this
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hp
    exact ⟨⟨x, bo, bc, .proc q⟩, rfl⟩

/-- U.B2 (92.THM2 with vows). A `VBond` (possibly a vow) is reachable from empty by an
admissible history iff its source is not independent. -/
theorem vts_reachable_iff (ac : Bool) (v : VBond ι K) :
    (∃ (h : ℕ → Act (Option ι) K), (∀ n, Adm (h n)) ∧ ∃ t, v.toP ∈ (run ac empty h t).duty) ↔
      v.src ≠ .indep := by
  constructor
  · rintro ⟨h, -, t, ht⟩ hi
    have := (ts_reachable_iff ac v.toP).1 ⟨h, t, ht⟩
    simp [VBond.toP, hi, srcMap] at this
  · obtain ⟨x, y, φ, src⟩ := v
    intro hs
    cases src with
    | self =>
      refine ⟨fun _ => .promise (some x) y φ, fun _ => rfl, 1, ?_⟩
      simp [run, step, Can, eff, VBond.toP, srcMap]
    | proc p =>
      refine ⟨fun n => if n = 0 then .accept (some x) (some p) false
        else .decide (some p) (some x) y φ, fun n => ?_, 2, ?_⟩
      · by_cases hn : n = 0 <;> simp [hn, Adm]
      · simp [run, step, Can, eff, empty, VBond.toP, srcMap]
    | indep => exact absurd rfl hs

/-- U.B3 (a vow is expressible and T_S-sourced). [Immediate instance.] -/
theorem vow_reachable (ac : Bool) (x : ι) (φ : K) :
    (⟨x, none, φ, .self⟩ : VBond ι K).toP ∈
      (run ac empty (fun _ => (.promise (some x) none φ : Act (Option ι) K)) 1).duty := by
  simp [run, step, Can, eff, VBond.toP, srcMap]

end Vows

/-! ## C. Acceptance of a procedure: a kept fork `accP` -/

section ProcFork

variable {ι K : Type*}

open Powers

/-- If `accP = false`, accepting a procedure is not a committing act: it changes no normative
state (an attitude). If `accP = true`, it confers the power, as in 92. -/
def filt (accP : Bool) : Act ι K → Act ι K
  | .accept x p e => cond accP (.accept x p e) .noop
  | a => a

/-- 92's run with the procedure-acceptance switch. -/
noncomputable def runP (accP ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) : ℕ → St ι K :=
  run ac R0 (fun n => filt accP (h n))

/-- With `accP = true` this is 92's run. [By construction.] -/
theorem runP_true (ac : Bool) (R0 : St ι K) (h : ℕ → Act ι K) : runP true ac R0 h = run ac R0 h := by
  have : (fun n => filt true (h n)) = h := by
    funext n
    cases h n <;> rfl
  simp only [runP, this]

theorem filt_false_ne_accept (a : Act ι K) (x p : ι) (e : Bool) : filt false a ≠ .accept x p e := by
  cases a <;> simp [filt]

/-- U.C1 (accP = true: procedure outputs are T_S-sourced). From empty, every procedure-sourced
duty traces to the bearer's acceptance of that procedure. -/
theorem accP_true_ts (ac : Bool) (h : ℕ → Act ι K) (t : ℕ) (b : Bond ι K) (p : ι)
    (hb : b ∈ (runP true ac empty h t).duty) (hp : b.src = .proc p) :
    ∃ s < t, ∃ e, h s = .accept b.bearer p e := by
  rw [runP_true] at hb
  rcases (ts_traced ac h t).2 b hb with ⟨h1, -⟩ | ⟨q, h1, s, hs, e, he⟩
  · rw [hp] at h1; cases h1
  · rw [hp] at h1
    cases h1
    exact ⟨s, hs, e, he⟩

/-- U.C2 (accP = false: under T_S no procedure output ever binds). From empty, no power is ever
conferred and no duty is procedure-sourced, whatever acts occur. -/
theorem accP_false_ts_none (ac : Bool) (h : ℕ → Act ι K) (t : ℕ) :
    (runP false ac empty h t).pow = ∅ ∧
      ∀ b ∈ (runP false ac empty h t).duty, ∀ p, b.src ≠ .proc p := by
  obtain ⟨hp, hd⟩ := ts_traced ac (fun n => filt false (h n)) t
  refine ⟨eq_empty_iff_forall_notMem.2 fun q hq => ?_, fun b hb p hbp => ?_⟩
  · obtain ⟨s, -, e, he⟩ := hp q hq
    exact filt_false_ne_accept _ _ _ _ he
  · rcases hd b hb with ⟨h1, -⟩ | ⟨q, -, s, -, e, he⟩
    · rw [hbp] at h1; cases h1
    · exact filt_false_ne_accept _ _ _ _ he

/-- U.C3 (accP = false: binding only under T_N). With a natural (T_N) power in R_0, the
procedure output binds even though no acceptance is committing. -/
theorem accP_false_tn_binds (ac : Bool) :
    (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈
      (runP false ac tnPower (fun _ => .decide true false true true) 1).duty := by
  simp [runP, filt, run, step, Can, eff, tnPower]

/-- Accept the procedure, then a decision. -/
def hProc : ℕ → Act Bool Bool := fun n =>
  if n = 0 then .accept false true false else .decide true false true true

/-- U.C4 (Padoa pair for procedure acceptance). Same R_0 (empty), same act history (the
acceptance act occurs in both), same `ac`; at 2 the output binds iff `accP = true`. -/
theorem procedure_padoa (ac : Bool) :
    (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈ (runP true ac empty hProc 2).duty ∧
      (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∉ (runP false ac empty hProc 2).duty := by
  refine ⟨?_, fun hb => (accP_false_ts_none ac hProc 2).2 _ hb true rfl⟩
  rw [runP_true]
  simp [hProc, run, step, Can, eff, empty]

/-- U.C5 (the two forks are distinct). `ac` (decision acceptance, 92.CEX4) and `accP`
(procedure acceptance) are independent switches: with `accP = false` the decision in `hProc`
never exists, for either `ac`; with `accP = true` the output binds for either `ac`. -/
theorem forks_distinct :
    (∀ ac, (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∈ (runP true ac empty hProc 2).duty) ∧
      ∀ ac, (⟨false, true, true, .proc true⟩ : Bond Bool Bool) ∉ (runP false ac empty hProc 2).duty :=
  ⟨fun ac => (procedure_padoa ac).1, fun ac => (procedure_padoa ac).2⟩

/-! ### 89's table with the fork -/

variable {V C : Type*}

/-- 89's `Legit` with the switch, and a further T_N datum `natP` (a procedure with authority not
conferred by acceptance). -/
def LegitF (accP natP : Bool) : Collective.Theory → Collective.Src → Prop
  | .TS, s => s = .promise ∨ (s = .procedure ∧ accP = true) ∨ s = .joined
  | .TN, s => s = .promise ∨ (s = .procedure ∧ (accP = true ∨ natP = true)) ∨ s = .joined ∨
      s = .indep

/-- On the committing branch, 89's table is recovered. [By construction.] -/
theorem legitF_true (natP : Bool) (T : Collective.Theory) (s : Collective.Src) :
    LegitF true natP T s ↔ Collective.Legit T s := by
  cases T <;> simp [LegitF, Collective.Legit]

/-- On the non-committing branch, a procedure is never a T_S source. -/
theorem legitF_false_ts (natP : Bool) : ¬ LegitF false natP .TS .procedure := by
  simp [LegitF]

/-- Bound by prior acceptance, on branch `accP`. -/
def BoundPriorF (accP : Bool) (acc : ι → Prop) (P : Collective.Proc ι V C) (v : ι → V) (i : ι) :
    Prop := accP = true ∧ Collective.BoundPrior acc P v i

theorem boundPriorF_true (acc : ι → Prop) (P : Collective.Proc ι V C) (v : ι → V) (i : ι) :
    BoundPriorF true acc P v i ↔ Collective.BoundPrior acc P v i := by
  simp [BoundPriorF]

/-- U.C6 (89.THM15 conditional). With at least one member and some in-scope output: T_S unity
holds iff the committing branch holds and every member accepted. 89.THM15 is the `accP = true`
instance; on `accP = false` T_S unity fails. -/
theorem unity_iff_all_accepted_cond [Nonempty ι] (accP : Bool) (acc : ι → Prop)
    (P : Collective.Proc ι V C) (hne : ∃ v, P.rule v ∈ P.scope) :
    (∀ v, P.rule v ∈ P.scope → ∀ i, BoundPriorF accP acc P v i) ↔ accP = true ∧ ∀ i, acc i := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hne
    exact ⟨(h v hv (Classical.arbitrary ι)).1, fun i => (h v hv i).2.1⟩
  · rintro ⟨ha, h⟩ v hv i
    exact ⟨ha, h i, hv⟩

/-- Binding under T_N: prior acceptance on the committing branch, or natural authority. -/
def BoundTN (accP : Bool) (nat acc : ι → Prop) (P : Collective.Proc ι V C) (v : ι → V) (i : ι) :
    Prop := BoundPriorF accP acc P v i ∨ (nat i ∧ P.rule v ∈ P.scope)

/-- U.C7 (unity under T_N, on either branch). -/
theorem unity_tn_cond (accP : Bool) (nat acc : ι → Prop) (P : Collective.Proc ι V C)
    (hne : ∃ v, P.rule v ∈ P.scope) :
    (∀ v, P.rule v ∈ P.scope → ∀ i, BoundTN accP nat acc P v i) ↔
      ∀ i, (accP = true ∧ acc i) ∨ nat i := by
  constructor
  · intro h i
    obtain ⟨v, hv⟩ := hne
    rcases h v hv i with ⟨ha, hi, -⟩ | ⟨hn, -⟩
    · exact Or.inl ⟨ha, hi⟩
    · exact Or.inr hn
  · intro h v hv i
    rcases h i with ⟨ha, hi⟩ | hn
    · exact Or.inl ⟨ha, hi, hv⟩
    · exact Or.inr ⟨hn, hv⟩

/-- U.C8 ("unity without T_N" needs the committing branch). On `accP = false`, unity holds iff
every member is under natural authority: a T_N datum. -/
theorem unity_false_needs_tn (nat acc : ι → Prop) (P : Collective.Proc ι V C)
    (hne : ∃ v, P.rule v ∈ P.scope) :
    (∀ v, P.rule v ∈ P.scope → ∀ i, BoundTN false nat acc P v i) ↔ ∀ i, nat i := by
  rw [unity_tn_cond false nat acc P hne]
  simp

/-- U.C9 (Padoa pair in 89's own example). Same procedure, votes, acceptances; the dissenter is
bound iff `accP = true`. [By construction: `accP` is a free parameter.] -/
theorem dissenter_padoa :
    BoundPriorF true (fun _ => True) Collective.majP Collective.votes 2 ∧
      ¬ BoundPriorF false (fun _ => True) Collective.majP Collective.votes 2 :=
  ⟨⟨rfl, (Collective.prior_binds_dissenter).2.2.1⟩, fun h => Bool.false_ne_true h.1⟩

end ProcFork

/-! ## D. A time bridge (58.OPEN1, partial) -/

section TimeBridge

variable {ι α β γ : Type*}

/-- An ℕ-indexed attitude history read on a time order T (e.g. the moments of one history). -/
def toMoments {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → ℕ → β) : ι → T → β :=
  fun i m => L i (e.symm m)

def toTimes {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → T → β) : ι → ℕ → β :=
  fun i n => L i (e n)

theorem toTimes_toMoments {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → ℕ → β) :
    toTimes e (toMoments e L) = L := by
  funext i n; simp [toTimes, toMoments]

theorem toMoments_toTimes {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → T → β) :
    toMoments e (toTimes e L) = L := by
  funext i m; simp [toTimes, toMoments]

/-- Transport of any ℕ-indexed construction (e.g. `JointWill.Wof`, `Powers.run`). -/
def transportC {T : Type*} [Preorder T] (e : ℕ ≃o T) (F : (ι → ℕ → β) → ℕ → γ) :
    (ι → T → β) → T → γ :=
  fun L m => F (toTimes e L) (e.symm m)

/-- U.D1 (generic transport) [by construction]. The transported construction on moments takes
the same values as the original at corresponding times. -/
theorem transportC_spec {T : Type*} [Preorder T] (e : ℕ ≃o T) (F : (ι → ℕ → β) → ℕ → γ)
    (L : ι → ℕ → β) (n : ℕ) : transportC e F (toMoments e L) (e n) = F L n := by
  simp [transportC, toTimes_toMoments]

/-- U.D2 (58's commitment transports). Non-narrowing on ℕ is monotonicity on the moments. -/
theorem nonNarrowing_iff_monotone {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ℕ → Finset α) :
    Commitment.NonNarrowing L ↔ Monotone (fun m => L (e.symm m)) := by
  constructor
  · intro h a b hab
    exact Commitment.nonNarrowing_mono h (e.symm.monotone hab)
  · intro h t
    have := h (e.monotone (Nat.le_succ t))
    simpa using this

/-- U.D3 (58.THM1 on the moments of a history). -/
theorem covenant_endures_on {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → ℕ → Finset α)
    (h : ∀ i, Commitment.NonNarrowing (L i)) {m : T}
    (ha : Commitment.Agr fun i => toMoments e L i m) :
    ∀ m', m ≤ m' → Commitment.Agr fun i => toMoments e L i m' :=
  Commitment.covenant_endures_order (toMoments e L)
    (fun i => (nonNarrowing_iff_monotone e (L i)).1 (h i)) ha

/-- U.D4 (88's overlap and emergent W transport). [By construction.] -/
theorem ov_on {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → ℕ → Set β) (n : ℕ) :
    Agree.agreementSet (fun i => toMoments e L i (e n)) = JointWill.ov L n := by
  simp [Agree.agreementSet, JointWill.ov, toMoments]

theorem wof_on {T : Type*} [Preorder T] (e : ℕ ≃o T) (L : ι → ℕ → Set β) (c : ℕ → Bool) (n : ℕ) :
    transportC e (fun L' => JointWill.Wof L' c) (toMoments e L) (e n) = JointWill.Wof L c n :=
  transportC_spec e _ L n

/-! ### Gluing per-history attitudes into moment attitudes -/

variable {M : Type*} [PartialOrder M]

/-- A family of attitudes, one per history, agrees on shared moments (an attitude at a moment does
not depend on which future comes about). -/
def Compatible (F : ∀ h : Set M, h → β) : Prop :=
  ∀ h h', Chains.IsHistory h → Chains.IsHistory h' → ∀ m (hm : m ∈ h) (hm' : m ∈ h'),
    F h ⟨m, hm⟩ = F h' ⟨m, hm'⟩

theorem mem_some_history (m : M) : ∃ h, Chains.IsHistory h ∧ m ∈ h := by
  obtain ⟨h, hh, hs⟩ := Chains.exists_history (IsChain.singleton (r := (· ≤ ·)) (a := m))
  exact ⟨h, hh, hs (mem_singleton m)⟩

/-- The glued moment attitude. -/
noncomputable def glue (F : ∀ h : Set M, h → β) : M → β := fun m =>
  F (Classical.choose (mem_some_history m)) ⟨m, (Classical.choose_spec (mem_some_history m)).2⟩

/-- U.D5 (gluing). A compatible family is the restriction of one moment-indexed attitude. -/
theorem glue_restrict {F : ∀ h : Set M, h → β} (hF : Compatible F) {h : Set M}
    (hh : Chains.IsHistory h) (m : M) (hm : m ∈ h) : glue F m = F h ⟨m, hm⟩ :=
  hF _ _ (Classical.choose_spec (mem_some_history m)).1 hh m _ hm

/-- Restrictions of a moment attitude are compatible. [By construction.] -/
theorem restrict_compatible (L : M → β) : Compatible (M := M) (fun _ m => L m.1) :=
  fun _ _ _ _ _ _ _ => rfl

/-- U.D6. Monotone along every history (compatible) ⇒ monotone on the tree. -/
theorem glue_monotone [Preorder β] {F : ∀ h : Set M, h → β} (hF : Compatible F)
    (hmono : ∀ h, Chains.IsHistory h → Monotone (F h)) : Monotone (glue F) := by
  intro a b hab
  obtain ⟨h, hh, hs⟩ := Chains.exists_history (IsChain.pair (r := (· ≤ ·)) hab)
  have ha : a ∈ h := hs (by simp)
  have hb : b ∈ h := hs (by simp)
  rw [glue_restrict hF hh a ha, glue_restrict hF hh b hb]
  exact hmono h hh (show (⟨a, ha⟩ : h) ≤ ⟨b, hb⟩ from hab)

/-- U.D7 (58.THM1 on the tree from per-history non-narrowing). If each party's per-history wills
are compatible and monotone along every history, agreement at a moment persists at every later
moment of the tree, on every branch. -/
theorem covenant_endures_tree (F : ι → ∀ h : Set M, h → Finset α) (hF : ∀ i, Compatible (F i))
    (hmono : ∀ i h, Chains.IsHistory h → Monotone (F i h)) {m : M}
    (ha : Commitment.Agr fun i => glue (F i) m) :
    ∀ m', m ≤ m' → Commitment.Agr fun i => glue (F i) m' :=
  Commitment.covenant_endures_order (fun i => glue (F i))
    (fun i => glue_monotone (hF i) (hmono i)) ha

/-- U.D8 (not covered: future-dependent attitudes). In 62's tree, a family constant on each
history (hence monotone along each) but true only on the history through `ea (true, true)` is not
the restriction of any moment attitude: at the shared root `r 0` it would need two values. -/
theorem branching_not_glued :
    ¬ ∃ L : Chains.Mom → Bool, ∀ p (m : Chains.Mom), m ∈ Chains.Mom.Ha p →
      L m = decide (p = (true, true)) := by
  rintro ⟨L, hL⟩
  have h1 := hL (true, true) (.r 0) (by simp [Chains.Mom.Ha, Chains.Mom.le_def, Chains.Mom.le])
  have h2 := hL (false, false) (.r 0) (by simp [Chains.Mom.Ha, Chains.Mom.le_def, Chains.Mom.le])
  rw [h1] at h2
  simp at h2

/-- U.D9 (the ℕ-iso hypothesis can fail). No history through a limit of 62's tree is order
isomorphic to ℕ: it has a greatest moment. So U.D1-D4 need the hypothesis, while U.D5-D7 do not. -/
theorem Ha_not_nat (p : Bool × Bool) : IsEmpty (ℕ ≃o Chains.Mom.Ha p) := by
  refine ⟨fun e => ?_⟩
  have htop : Chains.Mom.ea p ∈ Chains.Mom.Ha p := show Chains.Mom.ea p ≤ Chains.Mom.ea p from le_refl _
  set n := e.symm ⟨_, htop⟩
  have h1 : e (n + 1) ≤ e n := by
    show (e (n + 1)).1 ≤ (e n).1
    have : e n = ⟨_, htop⟩ := by simp [n]
    rw [this]
    exact (e (n + 1)).2
  have := e.le_iff_le.1 h1
  omega

end TimeBridge

/-! ## E. Two bridges -/

section Bridges

variable {Ω ι : Type*} {C : ι → Type*}

/-- U.E1 (`Belief.Cg` with the knowledge operator is `Common.CK`). [Immediate: definitional.] -/
theorem cg_K_eq_ck (π : ∀ i, Ω → C i) (φ : Set Ω) :
    Belief.Cg (fun i => Common.K (π i)) φ = Common.CK π φ := by
  have : ∀ n, Belief.Egit (fun i => Common.K (π i)) φ n = Common.Eit π φ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Belief.Egit, Common.Eit, ih]; rfl
  ext ω
  simp only [Belief.Cg, Common.CK, mem_ofPred_eq, this]

/-- Belief with every state plausible is knowledge. -/
theorem B_univ_eq_K {D : Type*} (π : Ω → D) (φ : Set Ω) : Belief.B π univ φ = Common.K π φ := by
  ext ω
  simp [Belief.B, Belief.Believes, Common.K, Knows]

/-- U.E2 (common belief with full plausibility is common knowledge). -/
theorem cb_univ_eq_ck (π : ∀ i, Ω → C i) (φ : Set Ω) :
    Belief.CB π (fun _ => univ) φ = Common.CK π φ := by
  have : (fun i => Belief.B (π i) univ) = (fun i => Common.K (π i)) := by
    funext i φ; exact B_univ_eq_K (π i) φ
  simp only [Belief.CB, this, cg_K_eq_ck]

/-- U.E3 (in general CB ≠ CK). With no plausible states, common belief holds of the empty event
everywhere, while common knowledge of it holds nowhere (with an agent). -/
theorem cb_ne_ck :
    Belief.CB (fun (_ : Unit) (_ : Unit) => ()) (fun _ => ∅) (∅ : Set Unit) = univ ∧
      Common.CK (fun (_ : Unit) (_ : Unit) => ()) (∅ : Set Unit) = ∅ := by
  constructor
  · have : ∀ n, Belief.Egit (fun (i : Unit) => Belief.B (fun (_ : Unit) => ()) ∅) ∅ n = univ := by
      intro n
      cases n <;> ext ω <;> simp [Belief.Egit, Belief.Eg, Belief.B, Belief.Believes]
    ext ω; simp [Belief.CB, Belief.Cg, this]
  · exact eq_empty_iff_forall_notMem.2 fun ω h =>
      Common.ck_subset (fun (_ : Unit) (_ : Unit) => ()) (∅ : Set Unit) h

/-- U.E4 (`JointWill.ov` is the agreement set at a time). [Immediate: definitional.] -/
theorem ov_eq_agreementSet {X : Type*} (L : ι → ℕ → Set X) (t : ℕ) :
    JointWill.ov L t = Agree.agreementSet (fun i => L i t) := rfl

end Bridges

end Agree.Unify
