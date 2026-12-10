/-
Stage 77 (68.OPEN2, 71.OPEN2): the inductive discrete trees of `Tree` are an instance of the
partial-order trees of `Chains`, given no dead ends (`Live`). Positions under the prefix order form a
tree; histories correspond to maximal chains; cells, NC, IA and realisation agree; 14.THM2 is
re-derived from 62.THM3 / 71.THM2.
-/
import Agree.Tree
import Agree.Chains

namespace Agree.DTree

universe u

variable {N : Type u}

/-- Positions (moments) of a discrete tree: the root, or a step to a successor then a position
of the subtree there. -/
inductive Pos : DTree N → Type (u + 1)
  | root (t : DTree N) : Pos t
  | into {S : Type u} {C : N → Type u} {c : ∀ i, S → C i} {next : S → DTree N}
      (s : S) (p : Pos (next s)) : Pos (node S C c next)

namespace Pos

/-- The prefix order on positions. -/
inductive Le : {t : DTree N} → Pos t → Pos t → Prop
  | root {t : DTree N} (p : Pos t) : Le (root t) p
  | into {S : Type u} {C : N → Type u} {c : ∀ i, S → C i} {next : S → DTree N} (s : S)
      {p q : Pos (next s)} : Le p q → Le (@into N S C c next s p) (into s q)

theorem leRefl : ∀ {t : DTree N} (p : Pos t), Le p p
  | _, root _ => Le.root _
  | _, into s p => Le.into s (leRefl p)

theorem leTrans {t : DTree N} {p q r : Pos t} (h1 : Le p q) (h2 : Le q r) : Le p r := by
  induction h1 with
  | root _ => exact Le.root _
  | into s _ ih =>
    cases h2 with
    | into _ h => exact Le.into s (ih h)

theorem leAntisymm {t : DTree N} {p q : Pos t} (h1 : Le p q) (h2 : Le q p) : p = q := by
  induction h1 with
  | root _ => cases h2; rfl
  | into s _ ih =>
    cases h2 with
    | into _ h => rw [ih h]

instance (t : DTree N) : PartialOrder (Pos t) where
  le := Le
  le_refl := leRefl
  le_trans _ _ _ := leTrans
  le_antisymm _ _ := leAntisymm

theorem le_def {t : DTree N} {p q : Pos t} : p ≤ q ↔ Le p q := Iff.rfl

theorem root_le {t : DTree N} (p : Pos t) : root t ≤ p := Le.root p

theorem into_le_into {S : Type u} {C : N → Type u} {c : ∀ i, S → C i} {next : S → DTree N}
    {s : S} {p q : Pos (next s)} : (@into N S C c next s p) ≤ into s q ↔ p ≤ q :=
  ⟨fun h => by cases h with | into _ h => exact h, fun h => Le.into s h⟩

theorem eq_of_into_le {S : Type u} {C : N → Type u} {c : ∀ i, S → C i} {next : S → DTree N}
    {s s' : S} {p : Pos (next s)} {q : Pos (next s')}
    (h : (@into N S C c next s p) ≤ into s' q) : s = s' := by
  cases h; rfl

theorem not_into_le_root {S : Type u} {C : N → Type u} {c : ∀ i, S → C i}
    {next : S → DTree N} {s : S} {p : Pos (next s)} :
    ¬ (@into N S C c next s p) ≤ root _ := fun h => by cases h

theorem eq_root_leaf (p : Pos (leaf : DTree N)) : p = root leaf := by cases p; rfl

/-- Positions below a common position are comparable. -/
theorem comparable_of_le {t : DTree N} {x y m : Pos t} (hx : x ≤ m) (hy : y ≤ m) :
    x ≤ y ∨ y ≤ x := by
  induction hx with
  | root _ => exact Or.inl (Le.root _)
  | into s _ ih =>
    cases hy with
    | root _ => exact Or.inr (Le.root _)
    | into _ h => exact (ih h).imp (Le.into s) (Le.into s)

/-- 14.DEF1 for positions: no backward branching. -/
theorem noBackBranch (t : DTree N) : Chains.NoBackBranch (Pos t) :=
  fun _ _ hx _ hy _ => comparable_of_le (le_of_lt hx) (le_of_lt hy)

/-- 14.DEF1 for positions: the root is a common root. -/
theorem commonRoot (t : DTree N) : Chains.CommonRoot (Pos t) :=
  fun a b => ⟨root t, root_le a, root_le b⟩

theorem isTree (t : DTree N) : Chains.IsTree (Pos t) := ⟨noBackBranch t, commonRoot t⟩

/-- Depth of a position. -/
def depth : {t : DTree N} → Pos t → ℕ
  | _, root _ => 0
  | _, into _ p => depth p + 1

theorem depth_lt {t : DTree N} {p q : Pos t} (h : p < q) : depth p < depth q := by
  obtain ⟨h1, h2⟩ := h
  induction h1 with
  | root q =>
    cases q with
    | root _ => exact absurd (Le.root _) h2
    | into _ _ => simp [depth]
  | into s _ ih =>
    exact Nat.succ_lt_succ (ih fun h => h2 (Le.into s h))

theorem wf (t : DTree N) : WellFounded ((· < ·) : Pos t → Pos t → Prop) :=
  Subrelation.wf (fun h => depth_lt h) (InvImage.wf depth Nat.lt_wfRel.wf)

end Pos

open Pos

/-- The positions a history passes through. -/
def path : (t : DTree N) → Hist t → Set (Pos t)
  | leaf, _ => {root leaf}
  | node S C c next, ⟨s, h⟩ =>
      insert (root _) ((fun p => @into N S C c next s p) '' path (next s) h)

theorem root_mem_path : ∀ (t : DTree N) (h : Hist t), root t ∈ path t h
  | leaf, _ => rfl
  | node _ _ _ _, ⟨_, _⟩ => Set.mem_insert _ _

theorem into_mem_path {S : Type u} {C : N → Type u} {c : ∀ i, S → C i} {next : S → DTree N}
    {s s' : S} {h : Hist (next s)} {p : Pos (next s')} :
    (@into N S C c next s' p) ∈ path (node S C c next) ⟨s, h⟩ ↔
      ∃ e : s' = s, (e ▸ p) ∈ path (next s) h := by
  constructor
  · rintro (h1 | ⟨q, hq, e⟩)
    · cases h1
    · cases e; exact ⟨rfl, hq⟩
  · rintro ⟨rfl, hp⟩
    exact Or.inr ⟨p, hp, rfl⟩

theorem into_mem_path_self {S : Type u} {C : N → Type u} {c : ∀ i, S → C i}
    {next : S → DTree N} {s : S} {h : Hist (next s)} {p : Pos (next s)} :
    (@into N S C c next s p) ∈ path (node S C c next) ⟨s, h⟩ ↔ p ∈ path (next s) h :=
  into_mem_path.trans ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨rfl, hp⟩⟩

theorem path_isChain : ∀ (t : DTree N) (h : Hist t), IsChain (· ≤ ·) (path t h)
  | leaf, _ => Set.subsingleton_singleton.isChain
  | node S C c next, ⟨s, h⟩ => by
      refine ((path_isChain (next s) h).image_of_map_rel _ _ _ (fun _ _ => into_le_into.mpr)).insert ?_
      intro b _ _; exact Or.inl (root_le b)

/-- A position comparable with every position of a path lies on it. -/
theorem mem_path_of_comparable : ∀ (t : DTree N) (h : Hist t) (x : Pos t),
    (∀ y ∈ path t h, x ≤ y ∨ y ≤ x) → x ∈ path t h
  | leaf, _, x, _ => by rw [eq_root_leaf x]; rfl
  | node S C c next, ⟨s, h⟩, root _, _ => Set.mem_insert _ _
  | node S C c next, ⟨s, h⟩, into s' p, hx => by
      have hs : s' = s := by
        rcases hx _ (into_mem_path_self.mpr (root_mem_path (next s) h)) with h1 | h1
        · exact eq_of_into_le h1
        · exact (eq_of_into_le h1).symm
      subst hs
      refine into_mem_path_self.mpr (mem_path_of_comparable _ h p fun y hy => ?_)
      exact (hx _ (into_mem_path_self.mpr hy)).imp into_le_into.mp into_le_into.mp

/-- Each history of the discrete tree gives a history (maximal chain) of positions. -/
theorem path_isHistory (t : DTree N) (h : Hist t) : Chains.IsHistory (path t h) := by
  refine ⟨path_isChain t h, fun D hD hsub => Set.Subset.antisymm hsub fun x hx => ?_⟩
  refine mem_path_of_comparable t h x fun y hy => ?_
  by_cases e : x = y
  · exact Or.inl e.le
  · exact hD hx (hsub hy) e

theorem path_injective : ∀ (t : DTree N), Function.Injective (path t)
  | leaf, ⟨⟩, ⟨⟩, _ => rfl
  | node S C c next, ⟨s, h⟩, ⟨s', h'⟩, e => by
      have hm : (@into N S C c next s (root _)) ∈ path (node S C c next) ⟨s', h'⟩ :=
        e ▸ into_mem_path_self.mpr (root_mem_path _ h)
      obtain ⟨rfl, -⟩ := into_mem_path.mp hm
      have : path (next s) h = path (next s) h' := by
        ext p
        rw [← into_mem_path_self (C := C) (c := c), ← into_mem_path_self (C := C) (c := c), e]
      rw [path_injective (next s) this]

/-- No dead ends: every node has a successor. -/
def Live : DTree N → Prop
  | leaf => True
  | node S _ _ next => Nonempty S ∧ ∀ s, Live (next s)

/-- The root lies on every history of positions. -/
theorem root_mem_history {t : DTree N} {H : Set (Pos t)} (hH : Chains.IsHistory H) :
    root t ∈ H := by
  have hc : IsChain (· ≤ ·) (insert (root t) H) :=
    hH.1.insert fun b _ _ => Or.inl (root_le b)
  rw [hH.2 hc (Set.subset_insert _ _)]; exact Set.mem_insert _ _

/-- Under `Live`, every history of positions is the path of a history of the discrete tree. -/
theorem exists_path_eq : ∀ (t : DTree N), Live t → ∀ H : Set (Pos t), Chains.IsHistory H →
    ∃ h, path t h = H
  | leaf, _, H, hH => ⟨PUnit.unit, by
      ext x; rw [eq_root_leaf x]
      exact ⟨fun _ => root_mem_history hH, fun _ => rfl⟩⟩
  | node S C c next, ⟨⟨s₀⟩, hL⟩, H, hH => by
      have hr := root_mem_history hH
      -- some successor position lies in H
      have hex : ∃ s q, (@into N S C c next s q) ∈ H := by
        by_contra hno
        push Not at hno
        have hc : IsChain (· ≤ ·) (insert (@into N S C c next s₀ (root _)) H) := by
          refine hH.1.insert fun b hb _ => ?_
          cases b with
          | root _ => exact Or.inr (root_le _)
          | into s q => exact absurd hb (hno s q)
        have := hH.2 hc (Set.subset_insert _ _)
        exact hno s₀ (root _) (this ▸ Set.mem_insert _ _)
      obtain ⟨s, q₀, hq₀⟩ := hex
      have same : ∀ s' (q : Pos (next s')), (@into N S C c next s' q) ∈ H → s' = s := by
        intro s' q hq
        by_cases e : (@into N S C c next s' q) = into s q₀
        · exact eq_of_into_le e.le
        rcases hH.1 hq hq₀ e with h1 | h1
        · exact eq_of_into_le h1
        · exact (eq_of_into_le h1).symm
      let H' : Set (Pos (next s)) := {q | (@into N S C c next s q) ∈ H}
      have hH' : Chains.IsHistory H' := by
        refine ⟨fun a ha b hb hab => ?_, fun D hD hsub => ?_⟩
        · have hne : (@into N S C c next s a) ≠ into s b := fun e => hab (by cases e; rfl)
          exact (hH.1 ha hb hne).imp into_le_into.mp into_le_into.mp
        · let E : Set (Pos (node S C c next)) :=
            insert (root _) ((fun p => @into N S C c next s p) '' D)
          have hE : IsChain (· ≤ ·) E :=
            (hD.image_of_map_rel _ _ _ (fun _ _ => into_le_into.mpr)).insert
              fun b _ _ => Or.inl (root_le b)
          have hHE : H ⊆ E := by
            intro x hx
            cases x with
            | root _ => exact Set.mem_insert _ _
            | into s' q =>
              obtain rfl := same s' q hx
              exact Or.inr ⟨q, hsub hx, rfl⟩
          have hEq := hH.2 hE hHE
          refine Set.Subset.antisymm hsub fun q hq => ?_
          show (@into N S C c next s q) ∈ H
          rw [hEq]; exact Or.inr ⟨q, hq, rfl⟩
      obtain ⟨h', hh'⟩ := exists_path_eq (next s) (hL s) H' hH'
      refine ⟨⟨s, h'⟩, ?_⟩
      ext x
      cases x with
      | root _ => exact ⟨fun _ => hr, fun _ => Set.mem_insert _ _⟩
      | into s' q =>
        constructor
        · intro hx
          obtain ⟨rfl, hq⟩ := into_mem_path.mp hx
          rw [hh'] at hq; exact hq
        · intro hx
          obtain rfl := same s' q hx
          exact into_mem_path_self.mpr (hh' ▸ hx)

/-- Under `Live`, histories of the discrete tree correspond exactly to maximal chains of
positions. -/
theorem path_bijective (t : DTree N) (hL : Live t) :
    Function.Bijective (fun h : Hist t => (⟨path t h, path_isHistory t h⟩ :
      {H : Set (Pos t) // Chains.IsHistory H})) :=
  ⟨fun _ _ e => path_injective t (congrArg Subtype.val e),
   fun ⟨H, hH⟩ => (exists_path_eq t hL H hH).imp fun _ e => Subtype.ext e⟩

/-- Without `Live` the correspondence fails: a node with no successors has one maximal chain of
positions but no history. -/
theorem dead_end :
    (IsEmpty (Hist (node PEmpty (fun _ : PUnit => PUnit) (fun _ s => s.elim) (fun s => s.elim)))) ∧
    Chains.IsHistory {root (node PEmpty (fun _ : PUnit => PUnit) (fun _ s => s.elim)
      (fun s => s.elim))} := by
  refine ⟨⟨fun ⟨s, _⟩ => s.elim⟩, Set.subsingleton_singleton.isChain, fun D _ hsub => ?_⟩
  ext x
  cases x with
  | root _ => exact ⟨fun _ => hsub rfl, fun _ => rfl⟩
  | into s _ => exact s.elim

/-! ### Cells -/

/-- The subtree at a position. -/
def sub : {t : DTree N} → Pos t → DTree N
  | t, root _ => t
  | _, into _ p => sub p

/-- Successors of a tree's root (none at a leaf). -/
def Succ : DTree N → Type u
  | leaf => PEmpty
  | node S _ _ _ => S

/-- Agent `i`'s cells at a tree's root (one, trivial, at a leaf). -/
def NCell (i : N) : DTree N → Type u
  | leaf => PUnit
  | node _ C _ _ => C i

/-- The cell of `i` containing a successor. -/
def cellOf (i : N) : (t : DTree N) → Succ t → NCell i t
  | leaf, s => PEmpty.elim s
  | node _ _ c _, s => c i s

/-- One step further from a position. -/
def step : {t : DTree N} → (p : Pos t) → Succ (sub p) → Pos t
  | leaf, root _, s => PEmpty.elim s
  | node _ _ _ next, root _, s => into s (root (next s))
  | node _ _ _ _, into s p, x => into s (step p x)

theorem lt_step : ∀ {t : DTree N} (p : Pos t) (x : Succ (sub p)), p < step p x
  | leaf, root _, s => PEmpty.elim s
  | node _ _ _ _, root _, _ => lt_of_le_of_ne (root_le _) fun e => by cases e
  | node _ _ _ _, into s p, x => by
      obtain ⟨h1, h2⟩ := lt_step p x
      exact ⟨into_le_into.mpr h1, fun h => h2 (into_le_into.mp h)⟩

/-- Anything strictly above `p` lies above a step from `p`. -/
theorem exists_step_le : ∀ {t : DTree N} {p q : Pos t}, p < q → ∃ x, step p x ≤ q
  | leaf, root _, q, h => by rw [eq_root_leaf q] at h; exact absurd h (lt_irrefl _)
  | node _ _ _ _, root _, root _, h => absurd h (lt_irrefl _)
  | node _ _ _ _, root _, into s q, _ => ⟨s, into_le_into.mpr (root_le q)⟩
  | node _ _ _ _, into s p, root _, h => absurd h.1 not_into_le_root
  | node _ _ _ _, into s p, into s' q, h => by
      obtain rfl := eq_of_into_le h.1
      obtain ⟨x, hx⟩ := exists_step_le
        (⟨into_le_into.mp h.1, fun h' => h.2 (into_le_into.mpr h')⟩ : p < q)
      exact ⟨x, into_le_into.mpr hx⟩

/-- Distinct steps from one position are incomparable. -/
theorem eq_of_step_le : ∀ {t : DTree N} {p : Pos t} {x y : Succ (sub p)},
    step p x ≤ step p y → x = y
  | leaf, root _, x, _, _ => PEmpty.elim x
  | node _ _ _ _, root _, _, _, h => eq_of_into_le h
  | node _ _ _ _, into _ p, _, _, h => eq_of_step_le (p := p) (into_le_into.mp h)

theorem live_sub : ∀ {t : DTree N} (p : Pos t), Live t → Live (sub p)
  | _, root _, h => h
  | node _ _ _ _, into s p, h => live_sub p (h.2 s)

/-- At a live subtree, either there is a successor or the cells are trivial. -/
theorem succ_or_trivial (i : N) : ∀ t : DTree N, Live t →
    Nonempty (Succ t) ∨ (IsEmpty (Succ t) ∧ Subsingleton (NCell i t))
  | leaf, _ => Or.inr ⟨⟨fun s => PEmpty.elim s⟩, inferInstanceAs (Subsingleton PUnit)⟩
  | node _ _ _ _, ⟨h, _⟩ => Or.inl h

theorem ncell_nonempty (i : N) : ∀ t : DTree N, Live t → Nonempty (NCell i t)
  | leaf, _ => ⟨PUnit.unit⟩
  | node _ _ c _, ⟨⟨s⟩, _⟩ => ⟨c i s⟩

open Classical in
/-- Agent `i`'s cell at position `m` of a set of positions `H`: read off the step `H` takes
after `m` (junk if it takes none). -/
noncomputable def ch {t : DTree N} (hL : Live t) (i : N) (m : Pos t) (H : Set (Pos t)) :
    NCell i (sub m) :=
  if h : ∃ x, step m x ∈ H then cellOf i (sub m) h.choose
  else Classical.choice (ncell_nonempty i (sub m) (live_sub m hL))

theorem ch_eq {t : DTree N} (hL : Live t) {H : Set (Pos t)} (hH : IsChain (· ≤ ·) H)
    {m : Pos t} {x : Succ (sub m)} (hx : step m x ∈ H) (i : N) :
    ch hL i m H = cellOf i (sub m) x := by
  unfold ch
  split_ifs with hex
  swap; · exact absurd ⟨x, hx⟩ hex
  congr 1
  by_cases e : step m hex.choose = step m x
  · exact eq_of_step_le e.le
  rcases hH hex.choose_spec hx e with h1 | h1
  · exact eq_of_step_le h1
  · exact (eq_of_step_le h1).symm

/-- A history through a position with successors takes one of them. -/
theorem exists_step_mem {t : DTree N} {H : Set (Pos t)} (hH : Chains.IsHistory H)
    {m : Pos t} (hm : m ∈ H) (hS : Nonempty (Succ (sub m))) : ∃ x, step m x ∈ H := by
  by_cases hab : ∃ n ∈ H, m < n
  · obtain ⟨n, hn, hmn⟩ := hab
    obtain ⟨x, hx⟩ := exists_step_le hmn
    exact ⟨x, Chains.history_down (noBackBranch t) hH hn hx⟩
  · push Not at hab
    obtain ⟨x₀⟩ := hS
    have hc : IsChain (· ≤ ·) (insert (step m x₀) H) := by
      refine hH.1.insert fun b hb hne => Or.inr ?_
      by_cases e : b = m
      · exact e ▸ (lt_step m x₀).le
      rcases hH.1 hb hm e with h1 | h1
      · exact h1.trans (lt_step m x₀).le
      · exact absurd (lt_of_le_of_ne h1 (Ne.symm e)) (hab b hb)
    exact ⟨x₀, (hH.2 hc (Set.subset_insert _ _)) ▸ Set.mem_insert _ _⟩

/-- 14.DEF2: no choice between undivided histories. -/
theorem nc {t : DTree N} (hL : Live t) : Chains.NC (ch hL) := by
  intro i m H H' hH hH' _ _ ⟨n, hmn, hn, hn'⟩
  obtain ⟨x, hx⟩ := exists_step_le hmn
  rw [ch_eq hL hH.1 (Chains.history_down (noBackBranch t) hH hn hx),
    ch_eq hL hH'.1 (Chains.history_down (noBackBranch t) hH' hn' hx)]

/-- Every history of positions is well-ordered. -/
theorem wo (t : DTree N) (H : Set (Pos t)) : H.WellFoundedOn (· < ·) :=
  (Pos.wf t).wellFoundedOn

/-- IA at a tree's root node (trivial at a leaf). -/
def IAat : DTree N → Prop
  | leaf => True
  | node _ _ c _ => Function.Surjective (fun s i => c i s)

theorem iaAt_iff_of_nonempty : ∀ t : DTree N, Nonempty (Succ t) →
    (IAat t ↔ ∀ k : ∀ i, NCell i t, ∃ x, ∀ i, cellOf i t x = k i)
  | leaf, ⟨s⟩ => PEmpty.elim s
  | node _ _ _ _, _ => ⟨fun h k => (h k).imp fun _ e => congrFun e,
      fun h k => (h k).imp fun _ e => funext e⟩

theorem iaAt_of_isEmpty : ∀ t : DTree N, Live t → IsEmpty (Succ t) → IAat t
  | leaf, _, _ => trivial
  | node _ _ _ _, ⟨⟨s⟩, _⟩, h => (h.false s).elim

/-- IA at a position (Chains, 14.DEF3) is IA of the node there (Tree). -/
theorem ia_iff {t : DTree N} (hL : Live t) (m : Pos t) :
    Chains.IA (ch hL) m ↔ IAat (sub m) := by
  rcases isEmpty_or_nonempty (Succ (sub m)) with hE | hS
  · refine ⟨fun _ => iaAt_of_isEmpty _ (live_sub m hL) hE, fun _ k => ?_⟩
    obtain ⟨H, hH, hmH⟩ := Chains.exists_history (Set.subsingleton_singleton (a := m)).isChain
    refine ⟨H, hH, hmH rfl, fun i => ?_⟩
    rcases succ_or_trivial i (sub m) (live_sub m hL) with hx | ⟨_, hsub⟩
    · exact (hE.false hx.some).elim
    · exact Subsingleton.elim _ _
  · rw [iaAt_iff_of_nonempty _ hS]
    constructor
    · intro hIA k
      obtain ⟨H, hH, hmH, hk⟩ := hIA k
      obtain ⟨x, hx⟩ := exists_step_mem hH hmH hS
      exact ⟨x, fun i => (ch_eq hL hH.1 hx i).symm.trans (hk i)⟩
    · intro h k
      obtain ⟨x, hx⟩ := h k
      obtain ⟨H, hH, hxH⟩ :=
        Chains.exists_history (Set.subsingleton_singleton (a := step m x)).isChain
      have hx' : step m x ∈ H := hxH rfl
      exact ⟨H, hH, Chains.history_down (noBackBranch t) hH hx' (lt_step m x).le,
        fun i => (ch_eq hL hH.1 hx' i).trans (hx i)⟩

theorem iaAll_iff_iaAt : ∀ t : DTree N, IAAll t ↔ ∀ m : Pos t, IAat (sub m)
  | leaf => ⟨fun _ m => by rw [eq_root_leaf m]; trivial, fun _ => trivial⟩
  | node S C c next => by
      constructor
      · rintro ⟨hs, hn⟩ m
        cases m with
        | root _ => exact hs
        | into s p => exact (iaAll_iff_iaAt (next s)).mp (hn s) p
      · intro h
        exact ⟨h (root _), fun s => (iaAll_iff_iaAt (next s)).mpr fun p => h (into s p)⟩

/-- Tree's `IAAll` is Chains' IA at every position. -/
theorem iaAll_iff {t : DTree N} (hL : Live t) : IAAll t ↔ ∀ m, Chains.IA (ch hL) m := by
  rw [iaAll_iff_iaAt]; exact forall_congr' fun m => (ia_iff hL m).symm

/-! ### Profiles -/

/-- A strategy, read as a choice of cell at every position. -/
def stratAt {i : N} : {t : DTree N} → Strat i t → (m : Pos t) → NCell i (sub m)
  | leaf, _, root _ => PUnit.unit
  | node _ _ _ _, σ, root _ => σ.1
  | node _ _ _ _, σ, into s p => stratAt (σ.2 s) p

/-- A choice of cell at every position, read as a strategy. -/
def ofFun {i : N} : (t : DTree N) → (∀ m : Pos t, NCell i (sub m)) → Strat i t
  | leaf, _ => PUnit.unit
  | node _ _ _ next, f => (f (root _), fun s => ofFun (next s) fun p => f (into s p))

theorem stratAt_ofFun {i : N} : ∀ (t : DTree N) (f : ∀ m : Pos t, NCell i (sub m)) (m : Pos t),
    stratAt (ofFun t f) m = f m
  | leaf, _, root _ => rfl
  | node _ _ _ _, _, root _ => rfl
  | node _ _ _ next, f, into s p => stratAt_ofFun (next s) (fun p => f (into s p)) p

/-- Realisation read through steps (no reference to `ch`). -/
def StepReal (t : DTree N) (σ : ∀ i, Strat i t) (h : Hist t) : Prop :=
  ∀ (m : Pos t) (x : Succ (sub m)), step m x ∈ path t h → ∀ i, cellOf i (sub m) x = stratAt (σ i) m

theorem stepReal_iff : ∀ (t : DTree N) (σ : ∀ i, Strat i t) (h : Hist t),
    StepReal t σ h ↔ Realises t σ h
  | leaf, _, _ => ⟨fun _ => trivial, fun _ m x => by
      rw [eq_root_leaf m] at x; exact PEmpty.elim x⟩
  | node S C c next, σ, ⟨s, h⟩ => by
      constructor
      · intro hr
        refine ⟨fun i => hr (root _) s (into_mem_path_self.mpr (root_mem_path _ h)) i, ?_⟩
        refine (stepReal_iff (next s) _ h).mp fun p x hx i => ?_
        exact hr (into s p) x (into_mem_path_self.mpr hx) i
      · rintro ⟨h1, h2⟩ m x hx i
        cases m with
        | root _ =>
          obtain ⟨rfl, -⟩ := into_mem_path.mp hx
          exact h1 i
        | into s' p =>
          obtain ⟨rfl, hp⟩ := into_mem_path.mp hx
          exact (stepReal_iff (next s') _ h).mpr h2 p x hp i

/-- Tree's realisation is Chains' realisation of the corresponding profile along the path. -/
theorem realises_iff {t : DTree N} (hL : Live t) (σ : ∀ i, Strat i t) (h : Hist t) :
    Realises t σ h ↔ Chains.Realises (ch hL) (fun i m => stratAt (σ i) m) (path t h) := by
  rw [← stepReal_iff]
  have hH := path_isHistory t h
  constructor
  · intro hr
    refine ⟨hH, fun m hm i => ?_⟩
    rcases succ_or_trivial i (sub m) (live_sub m hL) with hS | ⟨_, hsub⟩
    · obtain ⟨x, hx⟩ := exists_step_mem hH hm hS
      exact (ch_eq hL hH.1 hx i).trans (hr m x hx i)
    · exact Subsingleton.elim _ _
  · rintro ⟨-, hr⟩ m x hx i
    have hm := Chains.history_down (noBackBranch t) hH hx (lt_step m x).le
    exact (ch_eq hL hH.1 hx i).symm.trans (hr m hm i)

/-- Every Tree profile is realised ⇔ every Chains profile on the positions is realised. -/
theorem allRealisable_iff {t : DTree N} (hL : Live t) :
    AllRealisable t ↔ ∀ σ : ∀ i (m : Pos t), NCell i (sub m), ∃ H, Chains.Realises (ch hL) σ H := by
  constructor
  · intro hall σ
    obtain ⟨h, hh⟩ := hall fun i => ofFun t (σ i)
    refine ⟨path t h, ?_⟩
    have := (realises_iff hL _ h).mp hh
    simp only [stratAt_ofFun] at this
    exact this
  · intro hall σ
    obtain ⟨H, hH⟩ := hall fun i m => stratAt (σ i) m
    obtain ⟨h, rfl⟩ := exists_path_eq t hL H hH.1
    exact ⟨h, (realises_iff hL σ h).mpr hH⟩

/-- 14.THM2 for discrete trees, derived from Chains' 62.THM3 (well-ordered histories). -/
theorem allRealisable_of_iaAll_via_chains {t : DTree N} (hL : Live t) (hIA : IAAll t) :
    AllRealisable t :=
  (allRealisable_iff hL).mpr fun σ => by
    obtain ⟨H, -, hH⟩ := Chains.thm3 (noBackBranch t) (nc hL) ((iaAll_iff hL).mp hIA)
      (fun H _ => wo t H) σ (Chains.good_empty _ σ)
    exact ⟨H, hH⟩

/-- Well-formedness and IA everywhere give liveness. -/
theorem live_of_wellFormed_iaAll : ∀ t : DTree N, WellFormed t → IAAll t → Live t
  | leaf, _, _ => trivial
  | node _ _ _ next, ⟨hC, hn⟩, ⟨hs, ha⟩ =>
      ⟨(hs fun i => (hC i).some).nonempty, fun s => live_of_wellFormed_iaAll (next s) (hn s) (ha s)⟩

theorem allRealisable_of_iaAll_via_chains_wf (t : DTree N) (hw : WellFormed t) (hIA : IAAll t) :
    AllRealisable t :=
  allRealisable_of_iaAll_via_chains (live_of_wellFormed_iaAll t hw hIA) hIA

end Agree.DTree
