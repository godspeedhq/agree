import Mathlib.Tactic

/-!
Stage 71 (62.OPEN1, 62.OPEN2): maximal chains and busy choosers.  Trees (14.DEF1) on a general partial order,
histories as maximal chains, choice structures, NC, IA, realisation.
-/

namespace Agree.Chains

open Set

section General

variable {M : Type*} [PartialOrder M]

/-- 14.DEF1, first clause (no backward branching): the moments earlier than `m` form a chain. -/
def NoBackBranch (M : Type*) [PartialOrder M] : Prop := ∀ m : M, IsChain (· ≤ ·) {x | x < m}

/-- 14.DEF1, second clause (common root). -/
def CommonRoot (M : Type*) [PartialOrder M] : Prop := ∀ a b : M, ∃ c, c ≤ a ∧ c ≤ b

/-- 14.DEF1: a tree of moments. -/
def IsTree (M : Type*) [PartialOrder M] : Prop := NoBackBranch M ∧ CommonRoot M

/-- A history: a maximal chain. -/
def IsHistory (h : Set M) : Prop := IsMaxChain (· ≤ ·) h

theorem iic_isChain (hT : NoBackBranch M) (m : M) : IsChain (· ≤ ·) {x | x ≤ m} := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (show a ≤ m from ha) with rfl | ha'
  · exact Or.inr hb
  rcases eq_or_lt_of_le (show b ≤ m from hb) with rfl | hb'
  · exact Or.inl ha
  exact hT m ha' hb' hab

/-- Histories are downward closed (uses only no backward branching). -/
theorem history_down (hT : NoBackBranch M) {h : Set M} (hh : IsHistory h) {m x : M}
    (hm : m ∈ h) (hx : x ≤ m) : x ∈ h := by
  have hc : IsChain (· ≤ ·) (insert x h) := by
    refine hh.1.insert fun b hb hxb => ?_
    by_cases e : b = m
    · subst e; exact Or.inl hx
    rcases hh.1 hb hm e with hbm | hmb
    · exact iic_isChain hT m hx hbm hxb
    · exact Or.inl (hx.trans hmb)
  have := hh.2 hc (subset_insert x h)
  rw [this]; exact mem_insert x h

/-- Every chain extends to a history (Hausdorff maximality principle). -/
theorem exists_history {c : Set M} (hc : IsChain (· ≤ ·) c) : ∃ h, IsHistory h ∧ c ⊆ h :=
  hc.exists_maxChain

/-- 62.LEM1: if every history is well-ordered, there is a global least moment. -/
theorem lem1 [Nonempty M] (hT : IsTree M)
    (hWO : ∀ h : Set M, IsHistory h → h.WellFoundedOn (· < ·)) : ∃ r : M, ∀ x, r ≤ x := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨h, hh, hx₀⟩ := exists_history (subsingleton_singleton (a := x₀)).isChain
  obtain ⟨⟨r, hr⟩, -, hmin⟩ := (hWO h hh).has_min univ ⟨⟨x₀, hx₀ (mem_singleton x₀)⟩, trivial⟩
  refine ⟨r, fun x => ?_⟩
  obtain ⟨c, hcx, hcr⟩ := hT.2 x r
  have hc : c ∈ h := history_down hT.1 hh hr hcr
  rcases eq_or_lt_of_le hcr with rfl | hlt
  · exact hcx
  · exact absurd hlt (hmin ⟨c, hc⟩ trivial)

/-! ### Choice structures -/

variable {ι : Type*} {C : ι → M → Type*}

/-- Two histories are undivided at `m`: they share a moment later than `m`. -/
def Undivided (h h' : Set M) (m : M) : Prop := ∃ n, m < n ∧ n ∈ h ∧ n ∈ h'

/-- 14.DEF2 (NC). `ch i m h` is agent `i`'s cell at `m` containing history `h` (junk when
`m ∉ h`; nothing below reads it there). -/
def NC (ch : ∀ i m, Set M → C i m) : Prop :=
  ∀ i m h h', IsHistory h → IsHistory h' → m ∈ h → m ∈ h' → Undivided h h' m →
    ch i m h = ch i m h'

/-- 14.DEF3 (IA) at `m`: every selection of cells is hit by a history through `m`.
(With the value types `C i m`, this also says every value is a real cell.) -/
def IA (ch : ∀ i m, Set M → C i m) (m : M) : Prop :=
  ∀ k : ∀ i, C i m, ∃ h, IsHistory h ∧ m ∈ h ∧ ∀ i, ch i m h = k i

/-- 14.DEF5: history `h` realises the profile `σ` (strategies on all moments). -/
def Realises (ch : ∀ i m, Set M → C i m) (σ : ∀ i m, C i m) (h : Set M) : Prop :=
  IsHistory h ∧ ∀ m ∈ h, ∀ i, ch i m h = σ i m

/-- A choice point: some agent has two distinct cells there. -/
def ChoicePoint (ch : ∀ i m, Set M → C i m) (m : M) : Prop :=
  ∃ i h h', IsHistory h ∧ IsHistory h' ∧ m ∈ h ∧ m ∈ h' ∧ ch i m h ≠ ch i m h'

/-- No busy choosers: every non-empty final segment `U` of a history has an element with no choice
point of `U` below it. -/
def NoBusy (ch : ∀ i m, Set M → C i m) : Prop :=
  ∀ h, IsHistory h → ∀ U ⊆ h, U.Nonempty → (∀ u ∈ U, ∀ x ∈ h, u ≤ x → x ∈ U) →
    ∃ n ∈ U, ∀ x ∈ U, x < n → ¬ ChoicePoint ch x

/-- Choice points are well-founded along chains: every non-empty chain of choice points has a
least element. -/
def CPChainsHaveMin (ch : ∀ i m, Set M → C i m) : Prop :=
  ∀ S : Set M, IsChain (· ≤ ·) S → S.Nonempty → (∀ s ∈ S, ChoicePoint ch s) →
    ∃ s ∈ S, ∀ t ∈ S, s ≤ t

/-- Global NoNature: distinct histories are separated by some agent at some common moment. -/
def GlobalNoNature (ch : ∀ i m, Set M → C i m) : Prop :=
  ∀ h g, IsHistory h → IsHistory g → h ≠ g → ∃ m ∈ h, m ∈ g ∧ ∃ i, ch i m h ≠ ch i m g

/-- A partial run obeys `σ`: at every moment of it below another, every history through the later
one lies in `σ`'s cells. -/
def Complies (ch : ∀ i m, Set M → C i m) (σ : ∀ i m, C i m) (D : Set M) : Prop :=
  ∀ m ∈ D, ∀ n ∈ D, m < n → ∀ h, IsHistory h → n ∈ h → ∀ i, ch i m h = σ i m

/-- Good partial runs: down-closed chains that comply. -/
def Good (ch : ∀ i m, Set M → C i m) (σ : ∀ i m, C i m) : Set (Set M) :=
  {D | IsChain (· ≤ ·) D ∧ (∀ m ∈ D, ∀ x ≤ m, x ∈ D) ∧ Complies ch σ D}

theorem good_empty (ch : ∀ i m, Set M → C i m) (σ : ∀ i m, C i m) : (∅ : Set M) ∈ Good ch σ :=
  ⟨subsingleton_empty.isChain, by simp, by simp [Complies]⟩

/-- Non-choice-points comply automatically, given IA there. -/
theorem cell_of_not_cp {ch : ∀ i m, Set M → C i m} {σ : ∀ i m, C i m} {m : M}
    (hIA : IA ch m) (hcp : ¬ ChoicePoint ch m) {h : Set M} (hh : IsHistory h) (hm : m ∈ h) (i : ι) :
    ch i m h = σ i m := by
  obtain ⟨g, hg, hmg, hk⟩ := hIA (fun i => σ i m)
  by_contra hne
  exact hcp ⟨i, h, g, hh, hg, hm, hmg, by rw [hk i]; exact hne⟩

/-- Extension step. -/
theorem extend (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hIA : ∀ m, IA ch m) (hNB : NoBusy ch) {σ : ∀ i m, C i m} {D : Set M} (hD : D ∈ Good ch σ)
    {h : Set M} (hh : IsHistory h) (hDh : D ⊆ h) (hne : D ≠ h)
    (htop : ∀ m ∈ D, (∀ x ∈ D, x ≤ m) → ∀ i, ch i m h = σ i m) :
    ∃ E ∈ Good ch σ, D ⊂ E := by
  obtain ⟨hDc, hDd, hDcomp⟩ := hD
  have hU : (h \ D).Nonempty := by
    by_contra hU
    exact hne (Subset.antisymm hDh fun x hx => by
      by_contra hxD; exact hU ⟨x, hx, hxD⟩)
  obtain ⟨n, ⟨hnh, hnD⟩, hn⟩ := hNB h hh (h \ D) sdiff_subset hU
    (fun u hu x hx hux => ⟨hx, fun hxD => hu.2 (hDd x hxD u hux)⟩)
  -- every element of D lies below every element of h \ D
  have below : ∀ d ∈ D, ∀ y ∈ h, y ∉ D → d < y := by
    intro d hd y hy hyD
    have hne' : d ≠ y := fun e => hyD (e ▸ hd)
    rcases hh.1 (hDh hd) hy hne' with hle | hle
    · exact lt_of_le_of_ne hle hne'
    · exact absurd (hDd d hd y hle) hyD
  refine ⟨{x | x ≤ n}, ⟨iic_isChain hT n, fun m hm x hx => le_trans hx hm, ?_⟩, ?_, ?_⟩
  · intro m₁ hm₁ m₂ hm₂ hlt g hg hm₂g i
    have hm₂h : m₂ ∈ h := history_down hT hh hnh hm₂
    by_cases h1 : m₁ ∈ D
    · by_cases h2 : m₂ ∈ D
      · exact hDcomp m₁ h1 m₂ h2 hlt g hg hm₂g i
      by_cases hy : ∃ y ∈ D, m₁ < y
      · obtain ⟨y, hyD, hy⟩ := hy
        exact hDcomp m₁ h1 y hyD hy g hg
          (history_down hT hg hm₂g (below y hyD m₂ hm₂h h2).le) i
      · push Not at hy
        have htop' : ∀ x ∈ D, x ≤ m₁ := by
          intro x hx
          by_cases e : x = m₁
          · exact e.le
          rcases hDc hx h1 e with hle | hle
          · exact hle
          · exact absurd (lt_of_le_of_ne hle (Ne.symm e)) (hy x hx)
        rw [← htop m₁ h1 htop' i]
        exact (hNC i m₁ h g hh hg (hDh h1) (history_down hT hg hm₂g hlt.le)
          ⟨m₂, hlt, hm₂h, hm₂g⟩).symm
    · have hm₁h : m₁ ∈ h := history_down hT hh hnh (hlt.le.trans hm₂)
      exact cell_of_not_cp (hIA m₁) (hn m₁ ⟨hm₁h, h1⟩ (lt_of_lt_of_le hlt hm₂)) hg
        (history_down hT hg hm₂g hlt.le) i
  · exact fun d hd => (below d hd n hnh hnD).le
  · exact fun hsub => hnD (hsub (le_refl n))

/-- 62.THM3, strengthened (62.OPEN1 sufficiency), robust form: under no backward branching, NC,
IA at every moment and no busy choosers, every good partial run extends to a history realising
the profile. -/
theorem realised_robust (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hIA : ∀ m, IA ch m) (hNB : NoBusy ch) (σ : ∀ i m, C i m) {D₀ : Set M}
    (hD₀ : D₀ ∈ Good ch σ) : ∃ h, D₀ ⊆ h ∧ Realises ch σ h := by
  classical
  have chainUB : ∀ c ⊆ Good ch σ, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Good ch σ, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc _
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro a ha b hb hab
      obtain ⟨A, hA, haA⟩ := ha
      obtain ⟨B, hB, hbB⟩ := hb
      rcases hcc.total hA hB with hAB | hBA
      · exact (hc hB).1 (hAB haA) hbB hab
      · exact (hc hA).1 haA (hBA hbB) hab
    · rintro m ⟨A, hA, hmA⟩ x hx
      exact ⟨A, hA, (hc hA).2.1 m hmA x hx⟩
    · rintro m ⟨A, hA, hmA⟩ n ⟨B, hB, hnB⟩ hlt g hg hng i
      rcases hcc.total hA hB with hAB | hBA
      · exact (hc hB).2.2 m (hAB hmA) n hnB hlt g hg hng i
      · exact (hc hA).2.2 m hmA n (hBA hnB) hlt g hg hng i
  obtain ⟨D, hD₀D, hDmax⟩ := zorn_subset_nonempty (Good ch σ) chainUB D₀ hD₀
  have hD := hDmax.prop
  refine ⟨D, hD₀D, ?_⟩
  -- no proper good extension
  have noext : ∀ E ∈ Good ch σ, ¬ D ⊂ E := fun E hE hDE =>
    hDE.2 (hDmax.le_of_ge hE hDE.1)
  by_cases hmax : ∃ m ∈ D, ∀ x ∈ D, x ≤ m
  · obtain ⟨m, hmD, hmtop⟩ := hmax
    obtain ⟨h, hh, hmh, hk⟩ := hIA m (fun i => σ i m)
    have hDh : D ⊆ h := fun x hx => history_down hT hh hmh (hmtop x hx)
    by_cases e : D = h
    · subst e
      refine ⟨hh, fun x hx i => ?_⟩
      rcases eq_or_lt_of_le (hmtop x hx) with rfl | hlt
      · exact hk i
      · exact hD.2.2 x hx m hmD hlt D hh hmD i
    · exfalso
      obtain ⟨E, hE, hDE⟩ := extend hT hNC hIA hNB hD hh hDh e (fun m' hm' htop' i => by
        have : m' = m := le_antisymm (hmtop m' hm') (htop' m hmD)
        subst this; exact hk i)
      exact noext E hE hDE
  · push Not at hmax
    obtain ⟨h, hh, hDh⟩ := exists_history hD.1
    by_cases e : D = h
    · subst e
      refine ⟨hh, fun x hx i => ?_⟩
      obtain ⟨y, hyD, hxy⟩ := hmax x hx
      have hlt : x < y := by
        rcases hD.1.total hx hyD with hle | hle
        · exact lt_of_le_of_ne hle (fun e => hxy (e ▸ le_refl _))
        · exact absurd hle hxy
      exact hD.2.2 x hx y hyD hlt D hh hyD i
    · exfalso
      obtain ⟨E, hE, hDE⟩ := extend hT hNC hIA hNB hD hh hDh e (fun m' hm' htop' => by
        obtain ⟨y, hy, hny⟩ := hmax m' hm'
        exact absurd (htop' y hy) hny)
      exact noext E hE hDE

/-- 62.THM3, general form: every profile is realised. -/
theorem realised_of_noBusy (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hIA : ∀ m, IA ch m) (hNB : NoBusy ch) (σ : ∀ i m, C i m) : ∃ h, Realises ch σ h := by
  obtain ⟨h, -, hr⟩ := realised_robust hT hNC hIA hNB σ (good_empty ch σ)
  exact ⟨h, hr⟩

/-- Well-ordered histories have no busy choosers. -/
theorem noBusy_of_wo {ch : ∀ i m, Set M → C i m}
    (hWO : ∀ h : Set M, IsHistory h → h.WellFoundedOn (· < ·)) : NoBusy ch := by
  intro h hh U hUh hU _
  obtain ⟨u, hu⟩ := hU
  obtain ⟨⟨n, hnh⟩, hnU, hmin⟩ := (hWO h hh).has_min (Subtype.val ⁻¹' U) ⟨⟨u, hUh hu⟩, hu⟩
  exact ⟨n, hnU, fun x hx hxn _ => hmin ⟨x, hUh hx⟩ hx hxn⟩

/-- 62.THM3 (as stated in 62): well-ordered histories, NC, IA everywhere ⇒ every profile is
realised (robustly). -/
theorem thm3 (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hIA : ∀ m, IA ch m) (hWO : ∀ h : Set M, IsHistory h → h.WellFoundedOn (· < ·))
    (σ : ∀ i m, C i m) {D₀ : Set M} (hD₀ : D₀ ∈ Good ch σ) :
    ∃ h, D₀ ⊆ h ∧ Realises ch σ h :=
  realised_robust hT hNC hIA (noBusy_of_wo hWO) σ hD₀

/-- No busy choosers ⇔ every non-empty chain of choice points has a least element. -/
theorem noBusy_iff (ch : ∀ i m, Set M → C i m) :
    NoBusy ch ↔ CPChainsHaveMin ch := by
  constructor
  · intro hNB S hS hSne hScp
    by_contra hno
    push Not at hno
    obtain ⟨h, hh, hSh⟩ := exists_history hS
    let U := {x | x ∈ h ∧ ∃ s ∈ S, s ≤ x}
    obtain ⟨s₀, hs₀⟩ := hSne
    obtain ⟨n, ⟨hnh, s, hsS, hsn⟩, hn⟩ := hNB h hh U (fun x hx => hx.1)
      ⟨s₀, hSh hs₀, s₀, hs₀, le_rfl⟩ (fun u hu x hx hux => ⟨hx, hu.2.imp fun s hs => ⟨hs.1, hs.2.trans hux⟩⟩)
    obtain ⟨t, htS, hts⟩ := hno s hsS
    have hlt : t < s := by
      rcases hS.total htS hsS with hle | hle
      · exact lt_of_le_of_ne hle (fun e => hts (e ▸ le_rfl))
      · exact absurd hle hts
    exact hn t ⟨hSh htS, t, htS, le_rfl⟩ (lt_of_lt_of_le hlt hsn) (hScp t htS)
  · intro hCP h hh U hUh hU _
    by_contra hno
    push Not at hno
    let S := {x | x ∈ U ∧ ChoicePoint ch x}
    have hSc : IsChain (· ≤ ·) S := hh.1.mono fun x hx => hUh hx.1
    obtain ⟨u, hu⟩ := hU
    obtain ⟨c, hcU, -, hc⟩ := hno u hu
    obtain ⟨s, ⟨hsU, -⟩, hsmin⟩ := hCP S hSc ⟨c, hcU, hc⟩ (fun x hx => hx.2)
    obtain ⟨d, hdU, hds, hd⟩ := hno s hsU
    exact absurd (hsmin d ⟨hdU, hd⟩) (not_le_of_gt hds)

/-- 62.OPEN1 necessity: under global NoNature, if every profile is realised there are no busy
choosers. -/
theorem noBusy_of_realised (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hGN : GlobalNoNature ch) (hR : ∀ σ : ∀ i m, C i m, ∃ h, Realises ch σ h) : NoBusy ch := by
  classical
  intro h hh U hUh hU hUup
  by_contra hno
  push Not at hno
  -- σ: off h's cell at choice points of U where possible; h's cell elsewhere
  let σ : ∀ i m, C i m := fun i m =>
    if hx : m ∈ U ∧ ∃ g, IsHistory g ∧ m ∈ g ∧ ch i m g ≠ ch i m h then ch i m hx.2.choose
    else ch i m h
  obtain ⟨g, hg, hgσ⟩ := hR σ
  have hgU : ∀ u ∈ U, u ∉ g := by
    intro u hu hug
    obtain ⟨c, hcU, hcu, i, h1, h2, hh1, hh2, hc1, hc2, hne⟩ := hno u hu
    have hcg : c ∈ g := history_down hT hg hug hcu.le
    have hch : c ∈ h := hUh hcU
    have hex : ∃ g', IsHistory g' ∧ c ∈ g' ∧ ch i c g' ≠ ch i c h := by
      by_cases e : ch i c h1 = ch i c h
      · exact ⟨h2, hh2, hc2, fun e' => hne (e.trans e'.symm)⟩
      · exact ⟨h1, hh1, hc1, e⟩
    have hσ : σ i c ≠ ch i c h := by
      simp only [σ]
      split_ifs with hx
      · exact hx.2.choose_spec.2.2
      · exact absurd ⟨hcU, hex⟩ hx
    have := hNC i c g h hg hh hcg hch ⟨u, hcu, hug, hUh hu⟩
    exact hσ ((hgσ c hcg i).symm.trans this)
  obtain ⟨u, hu⟩ := hU
  have hgh : h ≠ g := fun e => hgU u hu (e ▸ hUh hu)
  obtain ⟨m, hmh, hmg, i, hne⟩ := hGN h g hh hg hgh
  have hmU : m ∉ U := fun hmU => hgU m hmU hmg
  have : σ i m = ch i m h := by simp [σ, hmU]
  exact hne ((hgσ m hmg i).trans this).symm

/-- 62.THM4 (sharper form): under global NoNature, if every profile is realised, IA holds at every
moment that lies on a history (every moment, by Hausdorff). -/
theorem ia_of_realised {ch : ∀ i m, Set M → C i m} (hGN : GlobalNoNature ch)
    (hR : ∀ σ : ∀ i m, C i m, ∃ h, Realises ch σ h) (m : M) : IA ch m := by
  classical
  intro k
  obtain ⟨hm, hhm, hmm⟩ := exists_history (subsingleton_singleton (a := m)).isChain
  let σ : ∀ i x, C i x := fun i x => if hx : x = m then hx ▸ k i else ch i x hm
  obtain ⟨g, hg, hgσ⟩ := hR σ
  by_cases hmg : m ∈ g
  · exact ⟨g, hg, hmg, fun i => by simpa [σ] using hgσ m hmg i⟩
  · by_cases e : hm = g
    · exact absurd (e ▸ hmm (mem_singleton m)) hmg
    obtain ⟨x, hxh, hxg, i, hne⟩ := hGN hm g hhm hg e
    have hxm : x ≠ m := fun e' => hmg (e' ▸ hxg)
    exact absurd (by simpa [σ, hxm] using hgσ x hxg i) (Ne.symm hne)

/-- 62.OPEN1 characterisation: under no backward branching, NC and global NoNature,
every profile is realised ⇔ IA at every moment ∧ no busy choosers. -/
theorem characterisation (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hGN : GlobalNoNature ch) :
    (∀ σ : ∀ i m, C i m, ∃ h, Realises ch σ h) ↔ (∀ m, IA ch m) ∧ NoBusy ch :=
  ⟨fun hR => ⟨ia_of_realised hGN hR, noBusy_of_realised hT hNC hGN hR⟩,
   fun ⟨hIA, hNB⟩ σ => realised_of_noBusy hT hNC hIA hNB σ⟩

end General

/-- A maximal moment's down-set is a history. -/
theorem history_iic {M : Type*} [PartialOrder M] (hT : NoBackBranch M) {e : M}
    (he : ∀ x, e ≤ x → x = e) : IsHistory {x | x ≤ e} := by
  refine ⟨iic_isChain hT e, fun t ht hsub => Subset.antisymm hsub fun x hx => ?_⟩
  have heT : e ∈ t := hsub (le_refl e)
  by_cases hxe : x = e
  · exact hxe ▸ le_refl e
  rcases ht hx heT hxe with h1 | h1
  · exact h1
  · exact (he x h1).symm ▸ le_refl e

/-! ### 62.CEX1: an ω-chain with two limits above it -/

/-- Moments: `r n` (the ω-chain), two limits `la`, `lb`, four endings `ea p` above `la`, two
endings `eb b` above `lb`. -/
inductive Mom | r (n : ℕ) | la | lb | ea (p : Bool × Bool) | eb (b : Bool)

namespace Mom

def le : Mom → Mom → Prop
  | r n, r m => n ≤ m
  | r _, la => True
  | r _, lb => True
  | r _, ea _ => True
  | r _, eb _ => True
  | la, la => True
  | la, ea _ => True
  | lb, lb => True
  | lb, eb _ => True
  | ea p, ea q => p = q
  | eb b, eb c => b = c
  | _, _ => False

instance : PartialOrder Mom where
  le := le
  le_refl a := by cases a <;> simp [le]
  le_trans a b c := by
    intro h1 h2; cases a <;> cases b <;> cases c <;> simp_all [le] <;> omega
  le_antisymm a b := by
    intro h1 h2; cases a <;> cases b <;> simp_all [le] <;> omega

theorem le_def {a b : Mom} : a ≤ b ↔ le a b := Iff.rfl
theorem lt_def {a b : Mom} : a < b ↔ le a b ∧ ¬ le b a := lt_iff_le_not_ge

theorem noBack : NoBackBranch Mom := by
  intro m a ha b hb _
  simp only [mem_ofPred_eq, lt_def] at ha hb
  simp only [le_def]
  cases m <;> cases a <;> cases b <;> simp_all [le] <;> omega

theorem root : CommonRoot Mom := fun a b => ⟨r 0, by cases a <;> simp [le_def, le], by
  cases b <;> simp [le_def, le]⟩

theorem isTree : IsTree Mom := ⟨noBack, root⟩

theorem acc_r (n : ℕ) : Acc (· < ·) (r n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ⟨_, fun y hy => ?_⟩
    cases y with
    | r k => exact ih k (by simp_all [lt_def, le] <;> omega)
    | _ => simp_all [lt_def, le]

theorem acc_l {m : Mom} (hm : ∀ y, y < m → ∃ n, y = r n) : Acc (· < ·) m :=
  ⟨_, fun y hy => by obtain ⟨n, rfl⟩ := hm y hy; exact acc_r n⟩

theorem lt_ea {y : Mom} {p} (hy : y < ea p) : y = la ∨ ∃ n, y = r n := by
  cases y <;> simp_all [lt_def, le]
  rename_i q; exact absurd hy.1.symm hy.2

theorem lt_eb {y : Mom} {b} (hy : y < eb b) : y = lb ∨ ∃ n, y = r n := by
  cases y <;> simp_all [lt_def, le]
  rename_i c; exact absurd hy.1.symm hy.2

theorem wf : WellFounded ((· < ·) : Mom → Mom → Prop) := by
  have hla : Acc (· < ·) la := acc_l fun y hy => by cases y <;> simp_all [lt_def, le]
  have hlb : Acc (· < ·) lb := acc_l fun y hy => by cases y <;> simp_all [lt_def, le]
  refine ⟨fun a => ?_⟩
  cases a with
  | r n => exact acc_r n
  | la => exact hla
  | lb => exact hlb
  | ea p => exact ⟨_, fun y hy => by
      rcases lt_ea hy with rfl | ⟨k, rfl⟩
      · exact hla
      · exact acc_r k⟩
  | eb b => exact ⟨_, fun y hy => by
      rcases lt_eb hy with rfl | ⟨k, rfl⟩
      · exact hlb
      · exact acc_r k⟩

/-- Every history is well-ordered (indeed every subset is). -/
theorem wo (h : Set Mom) : h.WellFoundedOn (· < ·) := wf.wellFoundedOn

/-- The six histories: `Ha p` (through `la`), `Hb b` (through `lb`). -/
def Ha (p : Bool × Bool) : Set Mom := {x | x ≤ ea p}
def Hb (b : Bool) : Set Mom := {x | x ≤ eb b}

theorem Ha_hist (p) : IsHistory (Ha p) :=
  history_iic noBack fun x hx => by cases x <;> simp_all [le_def, le]
theorem Hb_hist (b) : IsHistory (Hb b) :=
  history_iic noBack fun x hx => by cases x <;> simp_all [le_def, le]

/-- The two limits sit above the whole ω-chain, are incomparable, and are limit moments. -/
theorem two_limits :
    (∀ n, r n < la ∧ r n < lb) ∧ ¬ la ≤ lb ∧ ¬ lb ≤ la ∧
    (∀ y, y < la → ∃ z, y < z ∧ z < la) ∧ (∀ y, y < lb → ∃ z, y < z ∧ z < lb) := by
  refine ⟨fun n => by simp [lt_def, le], by simp [le_def, le], by simp [le_def, le], ?_, ?_⟩ <;>
  · intro y hy
    cases y <;> simp_all [lt_def, le]
    rename_i n
    exact ⟨r (n + 1), by simp [lt_def, le], by simp [lt_def, le]⟩

/-- 62.CEX1 limit split: the common part of a history through `la` and one through `lb` has no
maximum. -/
theorem limit_split (p b) : ∀ x ∈ Ha p ∩ Hb b, ∃ y ∈ Ha p ∩ Hb b, x < y := by
  rintro x ⟨h1, h2⟩
  cases x <;> simp_all [Ha, Hb, le_def, le]
  rename_i n
  exact ⟨r (n + 1), ⟨by simp [le_def, le], by simp [le_def, le]⟩, by simp [lt_def, le]⟩

/-! Choice structure. Agents `false`, `true`. At `la` agent `false` picks `p.1`, agent `true`
picks `p.2`. In CEX1 (`ch1`) at `lb` both agents' cells are "is the ending `eb true`?", so they
coincide. In the variant (`ch2`) agent `true` has one cell at `lb`. Elsewhere one cell. -/

def C1 : Bool → Mom → Type
  | _, la => Bool
  | _, lb => Bool
  | _, _ => Unit

def C2 : Bool → Mom → Type
  | _, la => Bool
  | false, lb => Bool
  | _, _ => Unit

def sel (i : Bool) (p : Bool × Bool) : Bool := if i then p.2 else p.1

open Classical in
noncomputable def cellA (i : Bool) (h : Set Mom) : Bool := decide (∃ p, ea p ∈ h ∧ sel i p = true)

open Classical in
noncomputable def cellB (h : Set Mom) : Bool := decide (eb true ∈ h)

noncomputable def ch1 : ∀ (i : Bool) (m : Mom), Set Mom → C1 i m
  | i, la, h => cellA i h
  | _, lb, h => cellB h
  | _, r _, _ => ()
  | _, ea _, _ => ()
  | _, eb _, _ => ()

noncomputable def ch2 : ∀ (i : Bool) (m : Mom), Set Mom → C2 i m
  | i, la, h => cellA i h
  | false, lb, h => cellB h
  | true, lb, _ => ()
  | _, r _, _ => ()
  | _, ea _, _ => ()
  | _, eb _, _ => ()

open Classical in
theorem cellA_eq {h : Set Mom} (hc : IsChain (· ≤ ·) h) {p} (hp : ea p ∈ h) (i) :
    cellA i h = sel i p := by
  have key : ∀ q, ea q ∈ h → q = p := fun q hq => by
    by_contra hne
    have hne' : ea q ≠ ea p := fun e => hne (by cases e; rfl)
    rcases hc hq hp hne' with h1 | h1
    · exact hne h1
    · exact hne (show p = q from h1).symm
  unfold cellA
  by_cases hs : sel i p = true
  · rw [hs]; exact decide_eq_true ⟨p, hp, hs⟩
  · rw [Bool.not_eq_true] at hs; rw [hs]
    exact decide_eq_false fun ⟨q, hq, hq'⟩ => by rw [key q hq] at hq'; simp_all

open Classical in
theorem cellB_eq {h : Set Mom} (hc : IsChain (· ≤ ·) h) {b} (hb : eb b ∈ h) : cellB h = b := by
  unfold cellB
  cases b
  · exact decide_eq_false fun ht => by
      rcases hc ht hb (by simp) with h1 | h1 <;> simp_all [le_def, le]
  · exact decide_eq_true hb

/-- Above `la` the only moments are endings `ea p`; above `lb`, endings `eb b`. -/
theorem above_la {n : Mom} (h : la < n) : ∃ p, n = ea p := by
  cases n <;> simp_all [lt_def, le]
theorem above_lb {n : Mom} (h : lb < n) : ∃ b, n = eb b := by
  cases n <;> simp_all [lt_def, le]

theorem nc1 : NC ch1 := by
  intro i m h h' hh hh' _ _ ⟨n, hmn, hn, hn'⟩
  cases m with
  | la => obtain ⟨p, rfl⟩ := above_la hmn
          exact (cellA_eq hh.1 hn i).trans (cellA_eq hh'.1 hn' i).symm
  | lb => obtain ⟨b, rfl⟩ := above_lb hmn
          exact (cellB_eq hh.1 hn).trans (cellB_eq hh'.1 hn').symm
  | r _ => rfl
  | ea _ => rfl
  | eb _ => rfl

theorem nc2 : NC ch2 := by
  intro i m h h' hh hh' _ _ ⟨n, hmn, hn, hn'⟩
  cases m with
  | la => obtain ⟨p, rfl⟩ := above_la hmn
          exact (cellA_eq hh.1 hn i).trans (cellA_eq hh'.1 hn' i).symm
  | lb => obtain ⟨b, rfl⟩ := above_lb hmn
          cases i
          · exact (cellB_eq hh.1 hn).trans (cellB_eq hh'.1 hn').symm
          · rfl
  | r _ => rfl
  | ea _ => rfl
  | eb _ => rfl

theorem ea_mem_Ha (p) : ea p ∈ Ha p := le_refl (ea p)
theorem eb_mem_Hb (b) : eb b ∈ Hb b := le_refl (eb b)
theorem r_mem_Ha (n p) : r n ∈ Ha p := by simp [Ha, le_def, le]
theorem la_mem_Ha (p) : la ∈ Ha p := by simp [Ha, le_def, le]
theorem lb_mem_Hb (b) : lb ∈ Hb b := by simp [Hb, le_def, le]

theorem ia1_la : IA ch1 la := fun k =>
  ⟨Ha (k false, k true), Ha_hist _, la_mem_Ha _, fun i => by
    show cellA i _ = k i
    rw [cellA_eq (Ha_hist _).1 (ea_mem_Ha _)]; cases i <;> rfl⟩

/-- CEX1: IA fails at `lb` (the selection "agent false: yes, agent true: no" is empty). -/
theorem not_ia1_lb : ¬ IA ch1 lb := by
  intro hIA
  obtain ⟨h, -, -, hk⟩ := hIA (fun i => (!i : Bool))
  have h0 := hk false
  have h1 := hk true
  change cellB h = true at h0
  change cellB h = false at h1
  simp_all

/-- CEX1: nonetheless every profile is realised (through `la`). -/
theorem cex1_realised (σ : ∀ i m, C1 i m) : ∃ h, Realises ch1 σ h := by
  refine ⟨Ha (σ false la, σ true la), Ha_hist _, fun m hm i => ?_⟩
  cases m with
  | la => show cellA i _ = σ i la
          rw [cellA_eq (Ha_hist _).1 (ea_mem_Ha _)]; cases i <;> rfl
  | lb => simp [Ha, le_def, le] at hm
  | eb _ => simp [Ha, le_def, le] at hm
  | r _ => rfl
  | ea _ => rfl

/-- CEX1: a mismatched profile at `lb` is realised by no history through `lb`, although the run
up to `lb` obeys it; so realisation is not robust. -/
theorem cex1_not_robust (σ : ∀ i m, C1 i m) (hσ : σ false lb ≠ σ true lb) :
    {x | x ≤ lb} ∈ Good ch1 σ ∧ ¬ ∃ h, {x | x ≤ lb} ⊆ h ∧ Realises ch1 σ h := by
  refine ⟨⟨iic_isChain noBack lb, fun m hm x hx => le_trans hx hm, ?_⟩, ?_⟩
  · intro m hm n hn hmn g _ _ i
    cases m <;> simp_all [le_def, lt_def, le]
    rfl
  · rintro ⟨h, hsub, -, hr⟩
    have hl : lb ∈ h := hsub (le_refl lb)
    exact hσ ((hr lb hl false).symm.trans (hr lb hl true))

/-! The variant `ch2`: all hypotheses of 62.THM3 hold, on the same tree with its limit split. -/

theorem ia2 : ∀ m, IA ch2 m := by
  intro m k
  cases m with
  | la => exact ⟨Ha (k false, k true), Ha_hist _, la_mem_Ha _, fun i => by
            show cellA i _ = k i
            rw [cellA_eq (Ha_hist _).1 (ea_mem_Ha _)]; cases i <;> rfl⟩
  | lb => refine ⟨Hb (k false), Hb_hist _, lb_mem_Hb _, fun i => ?_⟩
          cases i
          · exact cellB_eq (Hb_hist _).1 (eb_mem_Hb _)
          · rfl
  | r n => exact ⟨Ha (true, true), Ha_hist _, r_mem_Ha n _, fun i => rfl⟩
  | ea p => exact ⟨Ha p, Ha_hist _, ea_mem_Ha p, fun i => rfl⟩
  | eb b => exact ⟨Hb b, Hb_hist _, eb_mem_Hb b, fun i => rfl⟩

theorem cp2_la : ChoicePoint ch2 la :=
  ⟨false, Ha (true, true), Ha (false, true), Ha_hist _, Ha_hist _, la_mem_Ha _, la_mem_Ha _, by
    show cellA false _ ≠ cellA false _
    rw [cellA_eq (Ha_hist _).1 (ea_mem_Ha _), cellA_eq (Ha_hist _).1 (ea_mem_Ha _)]; decide⟩

theorem cp2_lb : ChoicePoint ch2 lb :=
  ⟨false, Hb true, Hb false, Hb_hist _, Hb_hist _, lb_mem_Hb _, lb_mem_Hb _, by
    show cellB _ ≠ cellB _
    rw [cellB_eq (Hb_hist _).1 (eb_mem_Hb _), cellB_eq (Hb_hist _).1 (eb_mem_Hb _)]; decide⟩

/-- 62.THM3 applied non-vacuously: in the variant every profile is realised, robustly. -/
theorem variant_realised (σ : ∀ i m, C2 i m) {D₀ : Set Mom} (hD₀ : D₀ ∈ Good ch2 σ) :
    ∃ h, D₀ ⊆ h ∧ Realises ch2 σ h :=
  thm3 noBack nc2 ia2 (fun h _ => wo h) σ hD₀

end Mom

end Agree.Chains
