/-
Stage 96. Giving and receiving (59.PHIL8), reciprocal purpose (59.PHIL9),
one "abides" predicate for 73 / 81 / 58 (μένω), and delegation (92.OPEN1).
-/
import Agree.Indwelling
import Agree.Persistence
import Agree.Powers
import Mathlib

namespace Agree.Abide

open Set Classical

/-! ## (c) Abiding: invariance of a predicate under a relation -/

/-- `Q` is closed (invariant) along the relation `E`. -/
def Closed {α : Type*} (E : α → α → Prop) (Q : α → Prop) : Prop := ∀ a b, E a b → Q a → Q b

/-- `P` abides from `s`: it holds at every later time. Any preordered time (ℕ, ℤ, ...). -/
def Abides {T : Type*} [Preorder T] (P : T → Prop) (s : T) : Prop := ∀ t, s ≤ t → P t

/-- Closure along time = "wherever it holds, it abides" = the set of times is an upper set.
[immediate] -/
theorem closed_le_iff_abides {T : Type*} [Preorder T] (P : T → Prop) :
    Closed (· ≤ ·) P ↔ ∀ s, P s → Abides P s :=
  ⟨fun h s hs t hst => h s t hst hs, fun h a b hab ha => h a ha b hab⟩

theorem closed_le_iff_upperSet {T : Type*} [Preorder T] (P : T → Prop) :
    Closed (· ≤ ·) P ↔ IsUpperSet {t | P t} :=
  ⟨fun h _ _ hab ha => h _ _ hab ha, fun h _ _ hab ha => h hab ha⟩

/-- On ℕ, one-step stability suffices. -/
theorem abides_of_step (P : ℕ → Prop) (h : ∀ t, P t → P (t + 1)) {s : ℕ} (hs : P s) :
    Abides P s := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ n _ ih => exact h n ih

/-- 58 as an instance: non-narrowing = every admission abides. -/
theorem nonNarrowing_iff_abides {α : Type*} (L : ℕ → Finset α) :
    Commitment.NonNarrowing L ↔ ∀ x s, x ∈ L s → Abides (fun t => x ∈ L t) s :=
  ⟨fun h _ _ hx _ hst => Commitment.nonNarrowing_mono h hst hx,
   fun h t _ hx => h _ t hx (t + 1) (Nat.le_succ t)⟩

/-- 58.THM1 restated: if every party keeps a non-narrowing commitment, agreement abides.
[restatement of `covenant_endures`] -/
theorem covenant_abides {ι α : Type*} (L : ι → ℕ → Finset α)
    (h : ∀ i, Commitment.NonNarrowing (L i)) {s : ℕ} (ha : Commitment.Agr fun i => L i s) :
    Abides (fun t => Commitment.Agr fun i => L i t) s :=
  Commitment.covenant_endures L h ha

/-- 73 as an instance on a different axis: `KerLe s u` is closure of each level set of `u`
along the equivalence `ker s` on histories. -/
theorem kerLe_iff_closed {Ω S T : Type*} (s : Ω → S) (u : Ω → T) :
    KerLe s u ↔ ∀ c, Closed (fun a b => s a = s b) (fun a => u a = c) :=
  ⟨fun h _ a b hab hac => (h a b hab).symm.trans hac,
   fun h a b hab => (h (u a) a b hab rfl).symm⟩

theorem mutualIn_iff_closed {Ω S T : Type*} (s : Ω → S) (u : Ω → T) :
    Indwelling.MutualIn s u ↔ (∀ c, Closed (fun a b => s a = s b) (fun a => u a = c)) ∧
      (∀ c, Closed (fun a b => u a = u b) (fun a => s a = c)) := by
  unfold Indwelling.MutualIn
  rw [kerLe_iff_closed, kerLe_iff_closed]

/-- Along a symmetric relation, closure is two-way: the complement is closed too. -/
theorem closed_compl_of_symm {α : Type*} {E : α → α → Prop} {Q : α → Prop}
    (hE : ∀ a b, E a b → E b a) (h : Closed E Q) : Closed E (fun a => ¬ Q a) :=
  fun a b hab hna hb => hna (h b a (hE a b hab) hb)

/-- Along time, closure is one-way: a relation can begin and then abide; its absence need not
abide. So time-abiding is not the two-way invariance of 73. -/
theorem time_one_way :
    Closed (· ≤ ·) (fun t : ℕ => 1 ≤ t) ∧ ¬ Closed (· ≤ ·) (fun t : ℕ => ¬ 1 ≤ t) := by
  refine ⟨fun a b hab ha => le_trans ha hab, fun h => ?_⟩
  exact h 0 1 (by omega) (by omega) le_rfl

/-- Indwelling at a time does not abide by itself: a time-indexed mutual-in that holds at 0
and fails at 1 (and one that abides). Abiding is extra content over 73. -/
theorem indwelling_need_not_abide :
    let s : ℕ → Bool → Bool := fun _ => id
    let u : ℕ → Bool → Bool := fun t => if t = 0 then id else fun _ => true
    Indwelling.MutualIn (s 0) (u 0) ∧ ¬ Abides (fun t => Indwelling.MutualIn (s t) (u t)) 0 ∧
      Abides (fun t => Indwelling.MutualIn (s t) (s t)) 0 := by
  intro s u
  refine ⟨Indwelling.mutualIn_refl _, fun h => ?_, fun t _ => Indwelling.mutualIn_refl _⟩
  have := (h 1 (by omega)).2 true false rfl
  simp [s] at this

/-- 81 enters as a precondition, not an instance: "every holder's admissions abide" is not a
function of the slices at each time (via 81's CEX-1). -/
theorem abiding_not_persistence_free :
    ¬ ∃ F : (ℕ → Set (Finset (Fin 2))) → Prop, ∀ L : Fin 2 → ℕ → Finset (Fin 2),
      (∀ i x s, x ∈ L i s → Abides (fun t => x ∈ L i t) s) = F (Persistence.Slices L) := by
  rintro ⟨F, hF⟩
  have e : ∀ L : Fin 2 → ℕ → Finset (Fin 2),
      (∀ i x s, x ∈ L i s → Abides (fun t => x ∈ L i t) s) =
        (∀ i, Commitment.NonNarrowing (L i)) :=
    fun L => propext (forall_congr' fun i => (nonNarrowing_iff_abides (L i)).symm)
  exact Persistence.kept_not_definable_from_slices ⟨F, fun L => (e L).symm.trans (hF L)⟩

/-- Abiding in love: a time-indexed regard rule that tracks at every later time. -/
def AbidesInLove (E : ℕ → (Bool → Bool) → (Bool → ℕ)) (s : ℕ) : Prop :=
  Abides (fun t => Indwelling.Tracks (E t)) s

theorem love_need_not_abide :
    let E : ℕ → (Bool → Bool) → (Bool → ℕ) :=
      fun t => if t = 0 then Indwelling.track else fun _ => Indwelling.track id
    Indwelling.Tracks (E 0) ∧ ¬ AbidesInLove E 0 := by
  intro E
  refine ⟨Indwelling.track_tracks, fun h => ?_⟩
  have := h 1 (by omega) not false true rfl rfl
  simp [E, Indwelling.track] at this

/-! ## (a) Giving and receiving -/

/-- A transfer: an actor moves `item` from `src` to `dst`. -/
structure Xfer (ι K : Type*) where
  actor : ι
  src : ι
  dst : ι
  item : K

/-- Effect on holdings. `rival`: the source loses the item (rival goods) or keeps it (words,
information). The effect does not mention the actor. -/
def apply {ι K : Type*} [DecidableEq ι] (rival : Bool) (hold : ι → Set K) (x : Xfer ι K) :
    ι → Set K :=
  fun i => if i = x.dst then insert x.item (hold i)
    else if rival = true ∧ i = x.src then hold i \ {x.item} else hold i

def Gives {ι K : Type*} (x : Xfer ι K) (g r : ι) : Prop := x.actor = g ∧ x.src = g ∧ x.dst = r

/-- Padoa: giving vs taking. Same holdings before and after; in one the source acts. So giving
is not definable from state change; it needs the act's actor, which 92's acts carry.
[by construction] -/
theorem give_vs_take (rival : Bool) (hold : Bool → Set Unit) :
    let x₁ : Xfer Bool Unit := ⟨false, false, true, ()⟩
    let x₂ : Xfer Bool Unit := ⟨true, false, true, ()⟩
    apply rival hold x₁ = apply rival hold x₂ ∧ Gives x₁ false true ∧ ¬ Gives x₂ false true := by
  intro x₁ x₂
  exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun h => by simp [Gives, x₂] at h⟩

/-- Non-rival giving keeps the item with the giver (giving words, 17:8). -/
theorem nonrival_keeps {ι K : Type*} [DecidableEq ι] (hold : ι → Set K) (x : Xfer ι K)
    (hne : x.src ≠ x.dst) (hk : x.item ∈ hold x.src) :
    x.item ∈ apply false hold x x.src ∧ x.item ∈ apply false hold x x.dst := by
  simp [apply, hne, hk]

/-- Disclosure as non-rival giving of information: the recipient's view becomes the join of the
two; the recipient then knows whatever the giver knows; the giver is unchanged. -/
theorem disclose_refines {Ω R : Type*} (ir ig : Ω → R) :
    KerLe (fun ω => (ir ω, ig ω)) ig ∧ KerLe (fun ω => (ir ω, ig ω)) ir :=
  ⟨fun _ _ h => (Prod.mk.inj h).2, fun _ _ h => (Prod.mk.inj h).1⟩

/-- In 92, a promise gives the promisee a claim with no act or attitude of the promisee:
receipt without acceptance. [immediate] -/
theorem receipt_without_acceptance {ι K : Type*} (ac : Bool) (s : Powers.St ι K) (x y : ι)
    (φ : K) :
    (⟨x, y, φ, .self⟩ : Powers.Bond ι K) ∈ (Powers.step ac s (.promise x y φ)).duty ∧
      (Powers.step ac s (.promise x y φ)).acc = s.acc := by
  simp [Powers.step, Powers.Can, Powers.eff]

/-- In 92 every power over x is a gift from x: if q lacks power over x at the start and x never
accepts q, q never gains it, whatever powers others hold or exercise. So a holder cannot give its
power onward (no delegation). [general; by induction on 92.THM4] -/
theorem no_onward_giving {ι K : Type*} (ac : Bool) (R0 : Powers.St ι K)
    (h : ℕ → Powers.Act ι K) (q x : ι) (h0 : (q, x) ∉ R0.pow)
    (hno : ∀ s e, h s ≠ .accept x q e) : ∀ t, (q, x) ∉ (Powers.run ac R0 h t).pow
  | 0 => h0
  | t + 1 => Powers.immunity_preserved ac _ _ x q (no_onward_giving ac R0 h q x h0 hno t) (hno t)

/-! ## (b) Reciprocal purpose: wills about wills as a fixed point -/

/-- Each will is a given rule applied to the other's will. -/
def Consistent {X : Type*} (F₁ F₂ : Set X → Set X) (W₁ W₂ : Set X) : Prop :=
  W₁ = F₁ W₂ ∧ W₂ = F₂ W₁

theorem consistent_iff_fixed {X : Type*} (F₁ F₂ : Set X → Set X) (W₁ W₂ : Set X) :
    Consistent F₁ F₂ W₁ W₂ ↔ F₁ (F₂ W₁) = W₁ ∧ W₂ = F₂ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [← h2, ← h1], h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, h1], h2⟩

/-- Monotone rules always have a consistent profile (Knaster–Tarski); no infinite hierarchy is
used: the rules are level-1 objects. -/
theorem monotone_consistent {X : Type*} (F₁ F₂ : Set X →o Set X) :
    ∃ W₁ W₂, Consistent F₁ F₂ W₁ W₂ :=
  ⟨OrderHom.lfp (F₁.comp F₂), F₂ (OrderHom.lfp (F₁.comp F₂)),
    (OrderHom.map_lfp (F₁.comp F₂)).symm, rfl⟩

/-- Mutual regard (each wills what the other wills): consistent iff equal; any common will is a
solution, so the content is open (73's `mutual_regard_any_content` again). -/
theorem regard_profiles {X : Type*} (W₁ W₂ : Set X) : Consistent id id W₁ W₂ ↔ W₁ = W₂ :=
  ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩

/-- Each wills the opposite of the other: consistent profiles exist (all complementary pairs),
and they never agree. -/
theorem contrary_profiles {X : Type*} (W₁ W₂ : Set X) (h : Consistent compl compl W₁ W₂) :
    W₁ ∩ W₂ = ∅ := by
  obtain ⟨h1, -⟩ := h
  rw [h1]; exact compl_inter_self W₂

/-- One-sided contrariness has no consistent profile. -/
theorem spite_none {X : Type*} [Nonempty X] :
    ¬ ∃ W₁ W₂ : Set X, Consistent compl id W₁ W₂ := by
  rintro ⟨W₁, W₂, h1, h2⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have : W₁ = W₁ᶜ := by rw [h2] at h1; exact h1
  by_cases hx : x ∈ W₁
  · have := this ▸ hx; exact this hx
  · exact hx (this ▸ hx)

/-- Padoa: the rule is not fixed by the actual profile. The same profile is consistent under
mutual regard and under two constant rules (wills not about the other at all). -/
theorem rule_not_from_profile {X : Type*} (W : Set X) :
    Consistent id id W W ∧ Consistent (fun _ => W) (fun _ => W) W W :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem rules_differ :
    (id : Set Bool → Set Bool) ≠ fun _ => (univ : Set Bool) := by
  intro h; exact Set.empty_ne_univ (congrFun h ∅)

/-! ## (d) Delegation: levelled powers -/

/-- `(n, p, x) ∈ pow`: p holds a level-n power over x. Level 0 = 92's power to impose duties;
level n+1 = power to confer level-n powers over x. -/
structure DSt (ι : Type*) where
  pow : Set (ℕ × ι × ι)

inductive DAct (ι : Type*) where
  | noop
  | accept (n : ℕ) (x p : ι)
  | confer (n : ℕ) (p q x : ι)

def DCan {ι : Type*} (s : DSt ι) : DAct ι → Prop
  | .confer n p _ x => (n + 1, p, x) ∈ s.pow
  | _ => True

def deff {ι : Type*} (s : DSt ι) : DAct ι → DSt ι
  | .noop => s
  | .accept n x p => ⟨insert (n, p, x) s.pow⟩
  | .confer n _ q x => ⟨insert (n, q, x) s.pow⟩

noncomputable def dstep {ι : Type*} (s : DSt ι) (a : DAct ι) : DSt ι :=
  if DCan s a then deff s a else s

noncomputable def drun {ι : Type*} (R0 : DSt ι) (h : ℕ → DAct ι) : ℕ → DSt ι
  | 0 => R0
  | t + 1 => dstep (drun R0 h t) (h t)

def dempty {ι : Type*} : DSt ι := ⟨∅⟩

/-- A level-n power over x is grounded if x accepted some power of level at least n before t. -/
def Grounded {ι : Type*} (h : ℕ → DAct ι) (t n : ℕ) (x : ι) : Prop :=
  ∃ m, n ≤ m ∧ ∃ s < t, ∃ p, h s = .accept m x p

/-- T_S with delegation: from an empty start, every power of every level over x is grounded in
an acceptance by x. The regress of "who conferred the power to confer" ends, on a finite
history from an empty state, at the subject. [general] -/
theorem dts_grounded {ι : Type*} (h : ℕ → DAct ι) :
    ∀ t, ∀ q ∈ (drun dempty h t).pow, Grounded h t q.1 q.2.2
  | 0 => by intro q hq; simp [drun, dempty] at hq
  | t + 1 => by
    intro q hq
    have ih := dts_grounded h t
    have mono : ∀ q ∈ (drun dempty h t).pow, Grounded h (t + 1) q.1 q.2.2 := by
      intro q hq; obtain ⟨m, hm, s, hs, p, he⟩ := ih q hq; exact ⟨m, hm, s, by omega, p, he⟩
    simp only [drun, dstep] at hq
    split_ifs at hq with hc
    · cases ha : h t with
      | noop => rw [ha] at hq; exact mono q hq
      | accept n x p =>
        rw [ha] at hq; simp only [deff, mem_insert_iff] at hq
        rcases hq with rfl | hq
        · exact ⟨n, le_rfl, t, by omega, p, ha⟩
        · exact mono q hq
      | confer n p r x =>
        rw [ha] at hq hc; simp only [deff, mem_insert_iff] at hq
        rcases hq with rfl | hq
        · obtain ⟨m, hm, s, hs, p', he⟩ := ih _ hc
          refine ⟨m, ?_, s, by omega, p', he⟩
          have : n + 1 ≤ m := hm
          show n ≤ m; omega
        · exact mono q hq
    · exact mono q hq

/-- Delegation fires: x (=0) gives p (=1) a level-1 power; p confers a level-0 power on q (=2).
q now holds power over x, and x never accepted q at level 0. -/
theorem delegation_witness :
    let h : ℕ → DAct (Fin 3) := fun k => if k = 0 then .accept 1 0 1 else .confer 0 1 2 0
    (0, 2, 0) ∈ (drun dempty h 2).pow ∧ ∀ s p, h s ≠ .accept 0 0 p := by
  intro h
  refine ⟨?_, fun s p => ?_⟩
  · simp [h, drun, dstep, DCan, deff, dempty]
  · by_cases hs : s = 0 <;> simp [h, hs]

/-- The regress, T_N side: with a natural level-1 power in R_0, a level-0 power arises from a
history with no acceptance at all. Groundedness needs the empty start. -/
theorem natural_delegation_ungrounded :
    let R0 : DSt (Fin 3) := ⟨{(1, 1, 0)}⟩
    let h : ℕ → DAct (Fin 3) := fun _ => .confer 0 1 2 0
    (0, 2, 0) ∈ (drun R0 h 1).pow ∧ ¬ Grounded h 1 0 0 := by
  intro R0 h
  refine ⟨by simp [R0, h, drun, dstep, DCan, deff], ?_⟩
  rintro ⟨m, -, s, -, p, he⟩
  simp [h] at he

end Agree.Abide
