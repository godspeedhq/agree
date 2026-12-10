/-
Stage 70 (66.OPEN1): threshold and disjunctive networks of conditional covenants.
-/
import Mathlib

open Classical

namespace Agree.Threshold

variable {V : Type*} (pred : V → Finset V) (k : V → ℕ) (uncond : V → Prop)

/-- Number of `v`'s dependencies that lie in `X`. -/
noncomputable def supp (X : Set V) (v : V) : ℕ := ((pred v).filter (· ∈ X)).card

theorem supp_mono {X Y : Set V} (h : X ⊆ Y) (v : V) : supp pred X v ≤ supp pred Y v :=
  Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩

/-- Threshold step: `v` is bound iff unconditional or at least `k v` of `pred v` perform. -/
noncomputable def thStep : Set V →o Set V where
  toFun X := {v | uncond v ∨ k v ≤ supp pred X v}
  monotone' _ _ h _ hv := hv.imp id fun h' => h'.trans (supp_mono pred h _)

@[simp] theorem mem_thStep {X : Set V} {v : V} :
    v ∈ thStep pred k uncond X ↔ uncond v ∨ k v ≤ supp pred X v := Iff.rfl

def Consistent (X : Set V) : Prop := thStep pred k uncond X = X

/-- Collapsible group: non-empty, all conditional, each member has fewer than `k v`
dependencies outside the group (so if the group fails, each member is released even
when everyone outside performs). -/
def Collapsible (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, ¬ uncond v ∧ supp pred Sᶜ v < k v

/-- Sustaining group: each member is unconditional or has at least `k v` dependencies
inside the group. -/
def Sustaining (C : Set V) : Prop := ∀ v ∈ C, uncond v ∨ k v ≤ supp pred C v

/-- "Everyone performs" is consistent iff each conditional party has `k v ≤ |pred v|`. -/
theorem univ_consistent_iff :
    Consistent pred k uncond Set.univ ↔ ∀ v, uncond v ∨ k v ≤ (pred v).card := by
  have hs : ∀ v, supp pred Set.univ v = (pred v).card := fun v => by
    simp [supp]
  constructor
  · intro h v
    have : v ∈ thStep pred k uncond Set.univ := by rw [h]; trivial
    simpa [hs] using this
  · intro h; ext v; simp [hs, h v]

/-- Collapsible ⇔ its complement is closed under the step. -/
theorem collapsible_closed {S : Set V} (hS : Collapsible pred k uncond S) :
    thStep pred k uncond Sᶜ ≤ Sᶜ := by
  intro v hv hvS
  obtain ⟨hnu, hlt⟩ := hS.2 v hvS
  rcases hv with h | h
  · exact hnu h
  · exact absurd h (not_le.2 hlt)

/-- THM (forced performers). `v` is in the least consistent state iff `v` lies in no
collapsible group. -/
theorem mem_lfp_iff (v : V) :
    v ∈ OrderHom.lfp (thStep pred k uncond) ↔ ∀ S, Collapsible pred k uncond S → v ∉ S := by
  constructor
  · intro hv S hS hvS
    exact OrderHom.lfp_le _ (collapsible_closed pred k uncond hS) hv hvS
  · intro h
    by_contra hv
    apply h (OrderHom.lfp (thStep pred k uncond))ᶜ _ hv
    refine ⟨⟨v, hv⟩, fun w hw => ?_⟩
    have hw' : w ∉ thStep pred k uncond (OrderHom.lfp (thStep pred k uncond)) := by
      rw [OrderHom.map_lfp]; exact hw
    rw [mem_thStep, not_or, not_le] at hw'
    refine ⟨hw'.1, ?_⟩
    simpa [supp] using hw'.2

/-- THM (greatest consistent state). `v` is in the greatest consistent state iff `v` lies
in some sustaining group. (For an undirected graph, uniform `k`, no unconditional
parties, this is the `k`-core.) -/
theorem mem_gfp_iff (v : V) :
    v ∈ OrderHom.gfp (thStep pred k uncond) ↔ ∃ C, Sustaining pred k uncond C ∧ v ∈ C := by
  constructor
  · intro hv
    refine ⟨_, fun w hw => ?_, hv⟩
    have : w ∈ thStep pred k uncond (OrderHom.gfp (thStep pred k uncond)) := by
      rw [OrderHom.map_gfp]; exact hw
    exact this
  · rintro ⟨C, hC, hv⟩
    exact (OrderHom.le_gfp (thStep pred k uncond)
      (show C ⊆ thStep pred k uncond C from fun w hw => hC w hw) : C ⊆ _) hv

/-- THM (uniqueness). There is exactly one consistent state iff no party lies both in a
sustaining group and in a collapsible group. -/
theorem unique_iff :
    (∀ X Y, Consistent pred k uncond X → Consistent pred k uncond Y → X = Y) ↔
      ∀ C S, Sustaining pred k uncond C → Collapsible pred k uncond S → ∀ v ∈ C, v ∉ S := by
  set T := thStep pred k uncond
  constructor
  · intro hu C S hC hS v hvC hvS
    have hfix : OrderHom.lfp T = OrderHom.gfp T :=
      hu _ _ (OrderHom.map_lfp T) (OrderHom.map_gfp T)
    have h1 : v ∈ OrderHom.gfp T := (mem_gfp_iff pred k uncond v).2 ⟨C, hC, hvC⟩
    rw [← hfix] at h1
    exact (mem_lfp_iff pred k uncond v).1 h1 S hS hvS
  · intro h
    have hle : OrderHom.gfp T ≤ OrderHom.lfp T := by
      intro v hv
      obtain ⟨C, hC, hvC⟩ := (mem_gfp_iff pred k uncond v).1 hv
      exact (mem_lfp_iff pred k uncond v).2 fun S hS => h C S hC hS v hvC
    have key : ∀ X, Consistent pred k uncond X → X = OrderHom.lfp T := fun X hX =>
      le_antisymm ((OrderHom.le_gfp T hX.symm.le).trans hle) (OrderHom.lfp_le_fixed T hX)
    intro X Y hX hY; rw [key X hX, key Y hY]

/-- COR (generalises 66.THM1). If every conditional party has `k v ≤ |pred v|`, then
"everyone performs" is the only consistent state iff there is no collapsible group. -/
theorem determinate_iff (hk : ∀ v, uncond v ∨ k v ≤ (pred v).card) :
    (∀ X, Consistent pred k uncond X → X = Set.univ) ↔ ¬ ∃ S, Collapsible pred k uncond S := by
  have hU := (univ_consistent_iff pred k uncond).2 hk
  constructor
  · rintro hdet ⟨S, hS⟩
    have h := hdet _ (OrderHom.map_lfp (thStep pred k uncond))
    obtain ⟨w, hw⟩ := hS.1
    have : w ∈ OrderHom.lfp (thStep pred k uncond) := by rw [h]; trivial
    exact (mem_lfp_iff pred k uncond w).1 this S hS hw
  · intro hno X hX
    have hsU : Sustaining pred k uncond Set.univ := fun v _ => by
      have : v ∈ thStep pred k uncond Set.univ := by rw [hU]; trivial
      exact this
    have := (unique_iff pred k uncond).2 (fun C S _ hS => absurd ⟨S, hS⟩ hno)
    exact this X _ hX hU

/-! ### Special cases -/

/-- Conjunctive case `k v = |pred v|`: the step is 66's `bindStep`. -/
theorem conj_step (X : Set V) :
    thStep pred (fun v => (pred v).card) uncond X = {v | uncond v ∨ ↑(pred v) ⊆ X} := by
  ext v
  simp only [mem_thStep, Set.mem_ofPred_eq, supp]
  have : (pred v).card ≤ ((pred v).filter (· ∈ X)).card ↔ ↑(pred v) ⊆ X := by
    constructor
    · intro h x hx
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h
      have : x ∈ (pred v).filter (· ∈ X) := by rw [heq]; exact hx
      exact (Finset.mem_filter.1 this).2
    · intro h
      rw [Finset.filter_true_of_mem fun x hx => h hx]
  rw [this]

theorem card_filter_lt_iff {α : Type*} (s : Finset α) (p : α → Prop) {_ : DecidablePred p} :
    (s.filter p).card < s.card ↔ ∃ x ∈ s, ¬ p x := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [Finset.filter_true_of_mem hc] at h
    exact lt_irrefl _ h
  · rintro ⟨u, hu, hpu⟩
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hm : u ∈ s.filter p := by rw [heq]; exact hu
    exact hpu (Finset.mem_filter.1 hm).2

/-- Conjunctive case: collapsible = 66's self-supporting group. -/
theorem conj_collapsible (S : Set V) :
    Collapsible pred (fun v => (pred v).card) uncond S ↔
      S.Nonempty ∧ ∀ v ∈ S, ¬ uncond v ∧ ∃ u ∈ pred v, u ∈ S := by
  have key : ∀ v, supp pred Sᶜ v < (pred v).card ↔ ∃ u ∈ pred v, u ∈ S := by
    intro v
    unfold supp
    rw [card_filter_lt_iff]
    simp only [Set.mem_compl_iff, not_not]
  simp only [Collapsible, key]

/-- Disjunctive case `k = 1`: collapsible = a non-empty conditional group closed under
dependencies (every dependency of a member is a member). -/
theorem disj_collapsible (S : Set V) :
    Collapsible pred (fun _ => 1) uncond S ↔
      S.Nonempty ∧ ∀ v ∈ S, ¬ uncond v ∧ ∀ u ∈ pred v, u ∈ S := by
  have key : ∀ v, supp pred Sᶜ v < 1 ↔ ∀ u ∈ pred v, u ∈ S := by
    intro v
    simp only [supp, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Set.mem_compl_iff, not_not]
  simp only [Collapsible, key]

/-- Anchored: linked by a finite chain of dependencies to an unconditional party. -/
inductive Anchored : V → Prop
  | base {v} : uncond v → Anchored v
  | step {v u} : u ∈ pred v → Anchored u → Anchored v

/-- Disjunctive forced performers are exactly the anchored parties (any `V`). -/
theorem disj_lfp (v : V) :
    v ∈ OrderHom.lfp (thStep pred (fun _ => 1) uncond) ↔ Anchored pred uncond v := by
  constructor
  · intro hv
    have hclosed : thStep pred (fun _ => 1) uncond {w | Anchored pred uncond w} ≤
        {w | Anchored pred uncond w} := by
      intro w hw
      rcases hw with h | h
      · exact Anchored.base h
      · obtain ⟨u, hu⟩ := Finset.card_pos.1 h
        rw [Finset.mem_filter] at hu
        exact Anchored.step hu.1 hu.2
    exact OrderHom.lfp_le _ hclosed hv
  · intro h
    induction h with
    | base hu =>
        rw [← OrderHom.map_lfp]; exact Or.inl hu
    | @step w u hu _ ih =>
        rw [← OrderHom.map_lfp]
        right
        exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, ih⟩⟩

/-! ### Cascade (Granovetter / bootstrap): with finite dependency sets, the least
consistent state is reached by iterating from "no one" in ω steps. -/

theorem iter_mono (n : ℕ) :
    (thStep pred k uncond)^[n] ∅ ⊆ (thStep pred k uncond)^[n+1] ∅ := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (thStep pred k uncond).monotone ih

theorem iter_mono_le {m n : ℕ} (h : m ≤ n) :
    (thStep pred k uncond)^[m] ∅ ⊆ (thStep pred k uncond)^[n] ∅ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iter_mono pred k uncond _)

theorem lfp_eq_iUnion :
    OrderHom.lfp (thStep pred k uncond) = ⋃ n, (thStep pred k uncond)^[n] ∅ := by
  set T := thStep pred k uncond
  apply le_antisymm
  · apply OrderHom.lfp_le
    intro v hv
    rcases hv with h | h
    · exact Set.mem_iUnion.2 ⟨1, by simp [T, h]⟩
    · -- each supporter appears at some stage; take the maximum
      have : ∀ u ∈ (pred v).filter (· ∈ ⋃ n, T^[n] ∅), ∃ n, u ∈ T^[n] ∅ := by
        intro u hu
        exact Set.mem_iUnion.1 (Finset.mem_filter.1 hu).2
      choose f hf using this
      set N := ((pred v).filter (· ∈ ⋃ n, T^[n] ∅)).attach.sup fun x => f x.1 x.2
      refine Set.mem_iUnion.2 ⟨N + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      right
      refine h.trans (Finset.card_le_card fun u hu => ?_)
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, iter_mono_le pred k uncond ?_ (hf u (Finset.mem_filter.2 hu))⟩
      exact Finset.le_sup (f := fun x : {x // x ∈ _} => f x.1 x.2)
        (Finset.mem_attach _ ⟨u, Finset.mem_filter.2 hu⟩)
  · apply Set.iUnion_subset
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
        rw [Function.iterate_succ_apply', ← OrderHom.map_lfp T]
        exact T.monotone ih

end Agree.Threshold

/-! ### Witnesses (non-vacuous) -/

namespace Agree.Threshold.Ex
open Agree.Threshold

/-- Party 0 unconditional; 1 depends on {0,2}; 2 depends on {0,1}. -/
def P : Fin 3 → Finset (Fin 3)
  | 0 => ∅
  | 1 => {0, 2}
  | 2 => {0, 1}

def U : Fin 3 → Prop := fun v => v = 0

/-- Threshold 2 (= conjunctive here): {0} and everyone are both consistent. The group
{1,2} is collapsible: each has only one supporter (party 0) outside it. -/
theorem two_of_two :
    Consistent P (fun v => if v = 0 then 0 else 2) U {0} ∧
      Consistent P (fun v => if v = 0 then 0 else 2) U Set.univ ∧
      Collapsible P (fun v => if v = 0 then 0 else 2) U {1, 2} := by
  refine ⟨?_, ?_, ⟨⟨1, by simp⟩, ?_⟩⟩
  · ext v; fin_cases v <;> simp [U, supp, P] <;> decide
  · ext v; fin_cases v <;> simp [U, supp, P]
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> simp [U, supp, P] <;> decide

/-- Disjunctive (threshold 1), same graph: everyone is anchored, so only "everyone". -/
theorem one_of_two_unique (X : Set (Fin 3)) (hX : Consistent P (fun _ => 1) U X) :
    X = Set.univ := by
  have h := hX
  have h0 : (0 : Fin 3) ∈ X := by rw [← h]; exact Or.inl rfl
  have h1 : (1 : Fin 3) ∈ X := by
    rw [← h]; right
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨by simp [P], h0⟩⟩
  have h2 : (2 : Fin 3) ∈ X := by
    rw [← h]; right
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨by simp [P], h0⟩⟩
  ext v; fin_cases v <;> simp [h0, h1, h2]

/-- k-core contrast (undirected, k = 2, no anchors). Triangle: both "no one" and "everyone"
are consistent (the triangle is its own 2-core). -/
def Tri : Fin 3 → Finset (Fin 3) := fun v => Finset.univ.erase v

theorem triangle :
    Consistent Tri (fun _ => 2) (fun _ => False) ∅ ∧
      Consistent Tri (fun _ => 2) (fun _ => False) Set.univ := by
  constructor
  · ext v; fin_cases v <;> simp [supp]
  · ext v; fin_cases v <;> simp [supp] <;> decide

/-- Path 0–1–2, k = 2: the 2-core is empty and "no one" is the only consistent state;
"everyone" is not consistent (the ends have one neighbour, `k > |pred|`). -/
def Path : Fin 3 → Finset (Fin 3)
  | 0 => {1}
  | 1 => {0, 2}
  | 2 => {1}

theorem path_only_empty (X : Set (Fin 3)) (hX : Consistent Path (fun _ => 2) (fun _ => False) X) :
    X = ∅ := by
  have e0 : (0 : Fin 3) ∉ X := by
    rw [← hX]; simp only [mem_thStep, false_or, not_le, supp]
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp [Path])
  have e2 : (2 : Fin 3) ∉ X := by
    rw [← hX]; simp only [mem_thStep, false_or, not_le, supp]
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp [Path])
  have e1 : (1 : Fin 3) ∉ X := by
    rw [← hX]; simp only [mem_thStep, false_or, not_le, supp]
    have : (Path 1).filter (· ∈ X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx
      simp [Path] at hx; rcases hx with rfl | rfl <;> assumption
    rw [this]; decide
  ext v; fin_cases v <;> simp [e0, e1, e2]

/-- Strictly intermediate threshold (2 of 3). Party 0 unconditional; 1, 2, 3 each depend on the
other three, needing 2. "Only 0" and "everyone" are both consistent, and {1,2,3} is collapsible:
each has one supporter outside it. -/
def Q : Fin 4 → Finset (Fin 4) := fun v => Finset.univ.erase v

theorem two_of_three :
    Consistent Q (fun v => if v = 0 then 0 else 2) (fun v => v = 0) {0} ∧
      Consistent Q (fun v => if v = 0 then 0 else 2) (fun v => v = 0) Set.univ ∧
      Collapsible Q (fun v => if v = 0 then 0 else 2) (fun v => v = 0) {1, 2, 3} := by
  refine ⟨?_, ?_, ⟨⟨1, by simp⟩, ?_⟩⟩
  · ext v; fin_cases v <;> simp [supp, Q] <;> decide
  · ext v; fin_cases v <;> simp [supp, Q]
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl <;> simp [supp, Q] <;> decide

end Agree.Threshold.Ex
