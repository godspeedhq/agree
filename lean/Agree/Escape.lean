import Agree.Chains

/-!
Stage 78 (71.OPEN1): realisation without global NoNature. Robust realisation is exactly IA at
every moment plus escapability; plain realisation has a sufficient condition (viability families).
-/

namespace Agree.Chains.Escape

open Set Agree.Chains

section General

variable {M : Type*} [PartialOrder M] {ι : Type*} {C : ι → M → Type*}

/-- Robust realisation: every good partial run extends to a history realising the profile. -/
def Robust (ch : ∀ i m, Set M → C i m) : Prop :=
  ∀ σ : ∀ i m, C i m, ∀ D ∈ Good ch σ, ∃ h, D ⊆ h ∧ Realises ch σ h

/-- `h'` leaves the run `D` through a moment `n` with no choice point strictly between. -/
def Escapes (ch : ∀ i m, Set M → C i m) (D h' : Set M) : Prop :=
  ∃ n ∈ h', n ∉ D ∧ ∀ x ∈ h', x ∉ D → x < n → ¬ ChoicePoint ch x

/-- `h'` has the same cells as `h` at the top of `D` (vacuous if `D` has no top). -/
def TopAgree (ch : ∀ i m, Set M → C i m) (D h h' : Set M) : Prop :=
  ∀ m ∈ D, (∀ x ∈ D, x ≤ m) → ∀ i, ch i m h' = ch i m h

/-- Escapability: whenever a history `h` runs past an initial segment `D`, some history through
`D`, with `h`'s cells at the top of `D`, leaves `D` with a choice-free gap. -/
def Esc (ch : ∀ i m, Set M → C i m) : Prop :=
  ∀ h, IsHistory h → ∀ D ⊆ h, (∀ m ∈ D, ∀ x ≤ m, x ∈ D) → D ≠ h →
    ∃ h', IsHistory h' ∧ D ⊆ h' ∧ TopAgree ch D h h' ∧ Escapes ch D h'

/-- No busy choosers gives escapability (take `h' = h`). -/
theorem esc_of_noBusy {ch : ∀ i m, Set M → C i m} (hNB : NoBusy ch) : Esc ch := by
  intro h hh D hDh hDd hne
  refine ⟨h, hh, hDh, fun _ _ _ _ => rfl, ?_⟩
  have hU : (h \ D).Nonempty := by
    by_contra hU
    exact hne (Subset.antisymm hDh fun x hx => by
      by_contra hxD; exact hU ⟨x, hx, hxD⟩)
  obtain ⟨n, ⟨hnh, hnD⟩, hn⟩ := hNB h hh (h \ D) sdiff_subset hU
    (fun u hu x hx hux => ⟨hx, fun hxD => hu.2 (hDd x hxD u hux)⟩)
  exact ⟨n, hnh, hnD, fun x hx hxD hxn => hn x ⟨hx, hxD⟩ hxn⟩

/-- The one-step extension: a good run `D` inside `h`, a moment `n ∈ h \ D` such that every moment
of `h \ D` below `n` is a non-choice point with IA, and `h` agreeing with `σ` at the top of `D`:
then `↓n` is good and strictly extends `D`. -/
theorem iic_good (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    {σ : ∀ i m, C i m} {D : Set M} (hD : D ∈ Good ch σ)
    {h : Set M} (hh : IsHistory h) (hDh : D ⊆ h) {n : M} (hnh : n ∈ h) (hnD : n ∉ D)
    (hn : ∀ x ∈ h, x ∉ D → x < n → IA ch x ∧ ¬ ChoicePoint ch x)
    (htop : ∀ m ∈ D, (∀ x ∈ D, x ≤ m) → ∀ i, ch i m h = σ i m) :
    {x | x ≤ n} ∈ Good ch σ ∧ D ⊂ {x | x ≤ n} := by
  obtain ⟨hDc, hDd, hDcomp⟩ := hD
  have below : ∀ d ∈ D, ∀ y ∈ h, y ∉ D → d < y := by
    intro d hd y hy hyD
    have hne' : d ≠ y := fun e => hyD (e ▸ hd)
    rcases hh.1 (hDh hd) hy hne' with hle | hle
    · exact lt_of_le_of_ne hle hne'
    · exact absurd (hDd d hd y hle) hyD
  refine ⟨⟨iic_isChain hT n, fun m hm x hx => le_trans hx hm, ?_⟩, ?_, ?_⟩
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
      obtain ⟨hia, hcp⟩ := hn m₁ hm₁h h1 (lt_of_lt_of_le hlt hm₂)
      exact cell_of_not_cp hia hcp hg (history_down hT hg hm₂g hlt.le) i
  · exact fun d hd => (below d hd n hnh hnD).le
  · exact fun hsub => hnD (hsub (le_refl n))

/-- A viability family: closed under unions of non-empty chains, and from each member, for every
choice of cells at its top, some history through it with those cells either is the member itself
or leaves it through a quiet gap (non-choice points with IA) into a member of the form `↓n`.
(The quantifier over `τ` is only read at the top moment: it is a local selection.) -/
def ViableFamily (ch : ∀ i m, Set M → C i m) (V : Set (Set M)) : Prop :=
  (∀ c ⊆ V, IsChain (· ⊆ ·) c → c.Nonempty → ⋃₀ c ∈ V) ∧
  ∀ D ∈ V, ∀ τ : ∀ i m, C i m, ∃ h', IsHistory h' ∧ D ⊆ h' ∧
    (∀ m ∈ D, (∀ x ∈ D, x ≤ m) → ∀ i, ch i m h' = τ i m) ∧
    (h' = D ∨ ∃ n ∈ h', n ∉ D ∧ (∀ x ∈ h', x ∉ D → x < n → IA ch x ∧ ¬ ChoicePoint ch x) ∧
      {x | x ≤ n} ∈ V)

/-- Sufficiency of viability: every good run in a viability family extends to a history realising
the profile. -/
theorem realised_of_viable (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    {V : Set (Set M)} (hV : ViableFamily ch V) (σ : ∀ i m, C i m) {D₀ : Set M}
    (hD₀ : D₀ ∈ Good ch σ) (hD₀V : D₀ ∈ V) : ∃ h, D₀ ⊆ h ∧ Realises ch σ h := by
  classical
  have chainUB : ∀ c ⊆ Good ch σ ∩ V, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Good ch σ ∩ V, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc hne
    refine ⟨⋃₀ c, ⟨⟨?_, ?_, ?_⟩, hV.1 c (fun s hs => (hc hs).2) hcc hne⟩,
      fun s hs => subset_sUnion_of_mem hs⟩
    · intro a ha b hb hab
      obtain ⟨A, hA, haA⟩ := ha
      obtain ⟨B, hB, hbB⟩ := hb
      rcases hcc.total hA hB with hAB | hBA
      · exact (hc hB).1.1 (hAB haA) hbB hab
      · exact (hc hA).1.1 haA (hBA hbB) hab
    · rintro m ⟨A, hA, hmA⟩ x hx
      exact ⟨A, hA, (hc hA).1.2.1 m hmA x hx⟩
    · rintro m ⟨A, hA, hmA⟩ n ⟨B, hB, hnB⟩ hlt g hg hng i
      rcases hcc.total hA hB with hAB | hBA
      · exact (hc hB).1.2.2 m (hAB hmA) n hnB hlt g hg hng i
      · exact (hc hA).1.2.2 m hmA n (hBA hnB) hlt g hg hng i
  obtain ⟨D, hD₀D, hDmax⟩ := zorn_subset_nonempty (Good ch σ ∩ V) chainUB D₀ ⟨hD₀, hD₀V⟩
  obtain ⟨hD, hDV⟩ := hDmax.prop
  refine ⟨D, hD₀D, ?_⟩
  obtain ⟨h', hh', hDh', htop, hcase⟩ := hV.2 D hDV σ
  rcases hcase with e | ⟨n, hnh, hnD, hn, hnV⟩
  · subst e
    refine ⟨hh', fun x hx i => ?_⟩
    by_cases hy : ∃ y ∈ h', x < y
    · obtain ⟨y, hyD, hxy⟩ := hy
      exact hD.2.2 x hx y hyD hxy h' hh' hyD i
    · push Not at hy
      refine htop x hx (fun y hyD => ?_) i
      by_cases e : y = x
      · exact e.le
      rcases hD.1 hyD hx e with hle | hle
      · exact hle
      · exact absurd (lt_of_le_of_ne hle (Ne.symm e)) (hy y hyD)
  · exfalso
    obtain ⟨hE, hDE⟩ := iic_good hT hNC hD hh' hDh' hnh hnD hn htop
    exact hDE.2 (hDmax.le_of_ge ⟨hE, hnV⟩ hDE.1)

/-- Plain realisation from a viability family containing the empty run. -/
theorem all_realised_of_viable (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    {V : Set (Set M)} (hV : ViableFamily ch V) (h0 : (∅ : Set M) ∈ V) (σ : ∀ i m, C i m) :
    ∃ h, Realises ch σ h := by
  obtain ⟨h, -, hr⟩ := realised_of_viable hT hNC hV σ (good_empty ch σ) h0
  exact ⟨h, hr⟩

/-- The family of all down-closed chains. -/
def Runs (M : Type*) [PartialOrder M] : Set (Set M) :=
  {D | IsChain (· ≤ ·) D ∧ ∀ m ∈ D, ∀ x ≤ m, x ∈ D}

/-- IA everywhere and escapability make the family of all runs viable. -/
theorem runs_viable (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m}
    (hIA : ∀ m, IA ch m) (hE : Esc ch) : ViableFamily ch (Runs M) := by
  classical
  refine ⟨?_, ?_⟩
  · intro c hc hcc _
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨A, hA, haA⟩ := ha
      obtain ⟨B, hB, hbB⟩ := hb
      rcases hcc.total hA hB with hAB | hBA
      · exact (hc hB).1 (hAB haA) hbB hab
      · exact (hc hA).1 haA (hBA hbB) hab
    · rintro m ⟨A, hA, hmA⟩ x hx
      exact ⟨A, hA, (hc hA).2 m hmA x hx⟩
  · intro D ⟨hDc, hDd⟩ τ
    -- a history through D with τ's cells at the top of D
    obtain ⟨h, hh, hDh, htop⟩ : ∃ h, IsHistory h ∧ D ⊆ h ∧
        ∀ m ∈ D, (∀ x ∈ D, x ≤ m) → ∀ i, ch i m h = τ i m := by
      by_cases hmax : ∃ m ∈ D, ∀ x ∈ D, x ≤ m
      · obtain ⟨m, hmD, hmtop⟩ := hmax
        obtain ⟨h, hh, hmh, hk⟩ := hIA m (fun i => τ i m)
        refine ⟨h, hh, fun x hx => history_down hT hh hmh (hmtop x hx), ?_⟩
        intro m' hm' htop' i
        have : m' = m := le_antisymm (hmtop m' hm') (htop' m hmD)
        subst this; exact hk i
      · push Not at hmax
        obtain ⟨h, hh, hDh⟩ := exists_history hDc
        refine ⟨h, hh, hDh, fun m' hm' htop' => ?_⟩
        obtain ⟨y, hy, hny⟩ := hmax m' hm'
        exact absurd (htop' y hy) hny
    by_cases e : D = h
    · exact ⟨h, hh, hDh, htop, Or.inl e.symm⟩
    obtain ⟨h', hh', hDh', hta, n, hnh, hnD, hn⟩ := hE h hh D hDh hDd e
    refine ⟨h', hh', hDh', fun m hm ht i => (hta m hm ht i).trans (htop m hm ht i),
      Or.inr ⟨n, hnh, hnD, fun x hx hxD hxn => ⟨hIA x, hn x hx hxD hxn⟩, ?_⟩⟩
    exact ⟨iic_isChain hT n, fun m hm x hx => le_trans hx hm⟩

/-- Sufficiency for robustness: NoBackBranch, NC, IA everywhere and escapability. -/
theorem robust_of_esc (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hIA : ∀ m, IA ch m) (hE : Esc ch) : Robust ch := fun σ _ hD =>
  realised_of_viable hT hNC (runs_viable hT hIA hE) σ hD ⟨hD.1, hD.2.1⟩

/-- Necessity of IA for robustness (NC suffices; no NoNature). -/
theorem ia_of_robust (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hR : Robust ch) (m : M) : IA ch m := by
  classical
  intro k
  obtain ⟨H, hH, hmH⟩ := exists_history (subsingleton_singleton (a := m)).isChain
  have hmH' : m ∈ H := hmH (mem_singleton m)
  let σ : ∀ i x, C i x := fun i x => if hx : x = m then hx ▸ k i else ch i x H
  have hD : {x | x ≤ m} ∈ Good ch σ := by
    refine ⟨iic_isChain hT m, fun a ha x hx => le_trans hx ha, ?_⟩
    intro m₁ hm₁ m₂ hm₂ hlt g hg hm₂g i
    have hne : m₁ ≠ m := fun e => absurd (e ▸ hm₂ : m₂ ≤ m₁) (not_le_of_gt hlt)
    have hm₂H : m₂ ∈ H := history_down hT hH hmH' hm₂
    have : σ i m₁ = ch i m₁ H := by simp [σ, hne]
    rw [this]
    exact hNC i m₁ g H hg hH (history_down hT hg hm₂g hlt.le)
      (history_down hT hH hm₂H hlt.le) ⟨m₂, hlt, hm₂g, hm₂H⟩
  obtain ⟨h, hsub, hh, hr⟩ := hR σ _ hD
  have hmh : m ∈ h := hsub (le_refl m)
  exact ⟨h, hh, hmh, fun i => by simpa [σ] using hr m hmh i⟩

/-- Necessity of escapability for robustness, by a Yablo profile on the busy region. -/
theorem esc_of_robust (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hR : Robust ch) : Esc ch := by
  classical
  intro h hh D hDh hDd hne
  by_contra hno
  simp only [Escapes] at hno
  push Not at hno
  -- every history through D with h's top cells is busy right above D
  -- witnesses at choice points
  have cpw : ∀ x, ChoicePoint ch x → ∃ A B : ∀ i, C i x, A ≠ B := by
    rintro x ⟨i, h1, h2, -, -, -, -, hne⟩
    exact ⟨fun j => ch j x h1, fun j => ch j x h2, fun e => hne (congrFun e i)⟩
  have hw : ∀ x : M, ∃ H : Set M, IsHistory H ∧ x ∈ H := fun x => by
    obtain ⟨H, hH, hxH⟩ := exists_history (subsingleton_singleton (a := x)).isChain
    exact ⟨H, hH, hxH (mem_singleton x)⟩
  let Hx : M → Set M := fun x => (hw x).choose
  let A : ∀ x, ChoicePoint ch x → ∀ i, C i x := fun x hx => (cpw x hx).choose
  let B : ∀ x, ChoicePoint ch x → ∀ i, C i x := fun x hx => (cpw x hx).choose_spec.choose
  have hAB : ∀ x hx, A x hx ≠ B x hx := fun x hx => (cpw x hx).choose_spec.choose_spec
  -- P x: no choice point of the region strictly below x took its A-cell (read along Hx x)
  let P : M → Prop := fun x => ∀ y, y ∉ D → y < x → ∀ hy : ChoicePoint ch y,
    (fun i => ch i y (Hx x)) ≠ A y hy
  let σ : ∀ i x, C i x := fun i x =>
    if hx : x ∈ D then ch i x h
    else if hc : ChoicePoint ch x then (if P x then A x hc i else B x hc i)
    else ch i x h
  -- D is good for σ
  have hD : D ∈ Good ch σ := by
    refine ⟨hh.1.mono hDh, hDd, ?_⟩
    intro m₁ hm₁ m₂ hm₂ hlt g hg hm₂g i
    have : σ i m₁ = ch i m₁ h := by simp [σ, hm₁]
    rw [this]
    exact hNC i m₁ g h hg hh (history_down hT hg hm₂g hlt.le) (hDh hm₁) ⟨m₂, hlt, hm₂g, hDh hm₂⟩
  obtain ⟨g, hDg, hg, hgσ⟩ := hR σ D hD
  have hgD : g ≠ D := by
    intro e
    have hgh : g = h := hg.2 hh.1 (by rw [e]; exact hDh)
    exact hne (e.symm.trans hgh)
  have hta : TopAgree ch D h g := by
    intro m hm _ i
    rw [hgσ m (hDg hm) i]; simp [σ, hm]
  have busy := hno g hg hDg hta
  -- busy: ∀ n ∈ g, n ∉ D → ∃ x ∈ g, x ∉ D ∧ x < n ∧ ChoicePoint ch x
  -- read P along g
  have Pg : ∀ x ∈ g, (P x ↔ ∀ y ∈ g, y ∉ D → y < x → ∀ hy : ChoicePoint ch y,
      (fun i => ch i y g) ≠ A y hy) := by
    intro x hxg
    have hxH := (hw x).choose_spec
    have eq : ∀ y, y < x → (fun i => ch i y (Hx x)) = fun i => ch i y g := fun y hyx =>
      funext fun i => hNC i y (Hx x) g hxH.1 hg (history_down hT hxH.1 hxH.2 hyx.le)
        (history_down hT hg hxg hyx.le) ⟨x, hyx, hxH.2, hxg⟩
    constructor
    · intro hP y _ hyD hyx hy
      rw [← eq y hyx]; exact hP y hyD hyx hy
    · intro hP y hyD hyx hy
      rw [eq y hyx]; exact hP y (history_down hT hg hxg hyx.le) hyD hyx hy
  have cell : ∀ x ∈ g, x ∉ D → ∀ hc : ChoicePoint ch x,
      ((fun i => ch i x g) = A x hc ↔ P x) := by
    intro x hxg hxD hc
    have hv : (fun i => ch i x g) = fun i => σ i x := funext fun i => hgσ x hxg i
    rw [hv]
    by_cases hP : P x
    · simp [σ, hxD, hc, hP]
    · simp only [σ, hxD, hc, hP, dite_false, dite_true, ite_false, iff_false]
      exact fun e => hAB x hc (by rw [← e])
  -- P fails at every choice point of g \ D
  have notP : ∀ x ∈ g, x ∉ D → ChoicePoint ch x → ¬ P x := by
    intro x hxg hxD hc hP
    obtain ⟨y, hyg, hyD, hyx, hy⟩ := busy x hxg hxD
    have hPy : P y := by
      rw [Pg y hyg]
      intro z hzg hzD hzy hz
      exact (Pg x hxg).1 hP z hzg hzD (hzy.trans hyx) hz
    exact (Pg x hxg).1 hP y hyg hyD hyx hy ((cell y hyg hyD hy).2 hPy)
  have hU : ∃ u ∈ g, u ∉ D := by
    by_contra hU
    push Not at hU
    exact hgD (Subset.antisymm hU hDg)
  obtain ⟨u, hug, huD⟩ := hU
  obtain ⟨x, hxg, hxD, -, hx⟩ := busy u hug huD
  apply notP x hxg hxD hx
  rw [Pg x hxg]
  intro y hyg hyD hyx hy hcell
  exact notP y hyg hyD hy ((cell y hyg hyD hy).1 hcell)

/-- 71.OPEN1, robust form: under NoBackBranch and NC alone,
robust realisation ⇔ IA at every moment ∧ escapability. -/
theorem robust_iff (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch) :
    Robust ch ↔ (∀ m, IA ch m) ∧ Esc ch :=
  ⟨fun hR => ⟨ia_of_robust hT hNC hR, esc_of_robust hT hNC hR⟩,
   fun ⟨hIA, hE⟩ => robust_of_esc hT hNC hIA hE⟩

/-- Equivalently: robust realisation ⇔ the family of all runs is viable. -/
theorem robust_iff_runs_viable (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch) :
    Robust ch ↔ ViableFamily ch (Runs M) := by
  constructor
  · intro hR
    exact runs_viable hT (ia_of_robust hT hNC hR) (esc_of_robust hT hNC hR)
  · intro hV σ D hD
    exact realised_of_viable hT hNC hV σ hD ⟨hD.1, hD.2.1⟩

/-- Under global NoNature the new condition collapses to 71's: IA ∧ Esc ⇒ NoBusy. -/
theorem noBusy_of_esc (hT : NoBackBranch M) {ch : ∀ i m, Set M → C i m} (hNC : NC ch)
    (hGN : GlobalNoNature ch) (hIA : ∀ m, IA ch m) (hE : Esc ch) : NoBusy ch :=
  noBusy_of_realised hT hNC hGN fun σ => by
    obtain ⟨h, -, hr⟩ := robust_of_esc hT hNC hIA hE σ ∅ (good_empty ch σ)
    exact ⟨h, hr⟩

end General

/-! ### Witness: a busy chooser with a nature escape (71.CEX1 built)

Moments: root `r`; a descending chain `c n` (`c (n+1) < c n`) above `r`, with top `t`; at each
`c n` a leave-branch ending `l n`; and a nature escape `e` above `r`. One agent; at `c n` its cell
says whether the history leaves at `l n`. Elsewhere one cell. -/

inductive Bz | r | c (n : ℕ) | t | l (n : ℕ) | e

namespace Bz

def le : Bz → Bz → Prop
  | r, _ => True
  | c n, c m => m ≤ n
  | c _, t => True
  | c n, l m => m ≤ n
  | t, t => True
  | l n, l m => n = m
  | e, e => True
  | _, _ => False

instance : PartialOrder Bz where
  le := le
  le_refl a := by cases a <;> simp [le]
  le_trans a b c := by
    intro h1 h2; cases a <;> cases b <;> cases c <;> simp_all [le] <;> omega
  le_antisymm a b := by
    intro h1 h2; cases a <;> cases b <;> simp_all [le] <;> omega

theorem le_def {a b : Bz} : a ≤ b ↔ le a b := Iff.rfl
theorem lt_def {a b : Bz} : a < b ↔ le a b ∧ ¬ le b a := lt_iff_le_not_ge

theorem noBack : NoBackBranch Bz := by
  intro m a ha b hb _
  simp only [mem_ofPred_eq, lt_def] at ha hb
  simp only [le_def]
  cases m <;> cases a <;> cases b <;> simp_all [le] <;> omega

/-- Not well-founded: the chain `c n` descends forever. -/
theorem descends (n : ℕ) : c (n + 1) < c n := by simp [lt_def, le]

def G : Set Bz := {x | x ≤ t}
def L (n : ℕ) : Set Bz := {x | x ≤ l n}
def E : Set Bz := {x | x ≤ e}

theorem G_hist : IsHistory G := history_iic noBack fun x hx => by cases x <;> simp_all [le_def, le]
theorem L_hist (n) : IsHistory (L n) :=
  history_iic noBack fun x hx => by cases x <;> simp_all [le_def, le]
theorem E_hist : IsHistory E := history_iic noBack fun x hx => by cases x <;> simp_all [le_def, le]

def Cz : Unit → Bz → Type
  | _, c _ => Bool
  | _, _ => Unit

open Classical in
noncomputable def ch : ∀ (i : Unit) (m : Bz), Set Bz → Cz i m
  | _, c n, h => decide (l n ∈ h)
  | _, r, _ => ()
  | _, t, _ => ()
  | _, l _, _ => ()
  | _, e, _ => ()

theorem cell_iff {h : Set Bz} (hc : IsChain (· ≤ ·) h) {n : ℕ} {x : Bz} (hx : x ∈ h)
    (hnx : c n < x) : l n ∈ h ↔ x = l n := by
  constructor
  · intro hl
    by_contra hne
    rcases hc hx hl hne with h1 | h1 <;> cases x <;> simp_all [le_def, lt_def, le] <;> omega
  · rintro rfl; exact hx

open Classical in
theorem nc : NC ch := by
  intro i m h h' hh hh' _ _ ⟨x, hmx, hx, hx'⟩
  cases m with
  | c n =>
    show decide (l n ∈ h) = decide (l n ∈ h')
    rw [decide_eq_decide]
    exact (cell_iff hh.1 hx hmx).trans (cell_iff hh'.1 hx' hmx).symm
  | r => rfl
  | t => rfl
  | l _ => rfl
  | e => rfl

open Classical in
theorem ch_L (n : ℕ) : ch () (c n) (L n) = true := by
  show decide (l n ∈ L n) = true
  simp [L]

open Classical in
theorem ch_G (n : ℕ) : ch () (c n) G = false := by
  show decide (l n ∈ G) = false
  simp [G, le_def, le]

theorem ia : ∀ m, IA ch m := by
  intro m k
  cases m with
  | c n =>
    cases hk : k () with
    | true => exact ⟨L n, L_hist n, by simp [L, le_def, le], fun i => by rw [ch_L, hk]⟩
    | false => exact ⟨G, G_hist, by simp [G, le_def, le], fun i => by rw [ch_G, hk]⟩
  | r => exact ⟨E, E_hist, by simp [E, le_def, le], fun i => rfl⟩
  | t => exact ⟨G, G_hist, by simp [G, le_def, le], fun i => rfl⟩
  | l n => exact ⟨L n, L_hist n, by simp [L, le_def, le], fun i => rfl⟩
  | e => exact ⟨E, E_hist, by simp [E, le_def, le], fun i => rfl⟩

theorem cp (n : ℕ) : ChoicePoint ch (c n) :=
  ⟨(), L n, G, L_hist n, G_hist, by simp [L, le_def, le], by simp [G, le_def, le], by
    rw [ch_L, ch_G]; intro hc; cases hc⟩

theorem not_cp {x : Bz} (hx : ∀ n, x ≠ c n) : ¬ ChoicePoint ch x := by
  rintro ⟨i, h1, h2, -, -, -, -, hne⟩
  cases x with
  | c n => exact hx n rfl
  | _ => exact hne rfl

/-- The busy chooser: no busy choosers fails. -/
theorem not_noBusy : ¬ NoBusy ch := by
  intro hNB
  obtain ⟨n, ⟨hnG, hnr⟩, hn⟩ := hNB G G_hist {x | x ∈ G ∧ x ≠ r} (fun x hx => hx.1)
    ⟨t, by simp [G, le_def, le]⟩ (fun u hu x hx hux => ⟨hx, by
      rintro rfl; cases u <;> simp_all [le_def, le]⟩)
  cases n with
  | r => exact hnr rfl
  | c k => exact hn (c (k + 1)) ⟨by simp [G, le_def, le], by simp⟩ (descends k) (cp (k + 1))
  | t => exact hn (c 0) ⟨by simp [G, le_def, le], by simp⟩ (by simp [lt_def, le]) (cp 0)
  | l k => simp [G, le_def, le] at hnG
  | e => simp [G, le_def, le] at hnG

/-- Global NoNature fails (the escape `e` parts from `G` at the root, by no one). -/
theorem not_globalNoNature : ¬ GlobalNoNature ch := by
  intro hGN
  obtain ⟨m, hmE, hmG, i, hne⟩ := hGN E G E_hist G_hist (fun h => by
    have : e ∈ G := h ▸ (le_refl e : e ≤ e)
    simp [G, le_def, le] at this)
  cases m with
  | r => exact hne rfl
  | _ => simp_all [E, G, le_def, le]

def rk (m : ℕ) : Bz → ℕ
  | c k => m - k
  | _ => m + 1

theorem rk_mono {m : ℕ} {x y : Bz} (hx : c m < x) (hxy : x < y) : rk m x < rk m y := by
  cases x <;> cases y <;> simp_all [lt_def, le, rk] <;> omega

/-- Escapability holds. -/
theorem esc : Esc ch := by
  classical
  intro h hh D hDh hDd hne
  by_cases hc : ∃ m, c m ∈ D
  · obtain ⟨m, hm⟩ := hc
    refine ⟨h, hh, hDh, fun _ _ _ _ => rfl, ?_⟩
    have above : ∀ x ∈ h, x ∉ D → c m < x := by
      intro x hx hxD
      have hxm : x ≠ c m := fun e' => hxD (e' ▸ hm)
      rcases hh.1 hx (hDh hm) hxm with h1 | h1
      · exact absurd (hDd _ hm x h1) hxD
      · exact lt_of_le_of_ne h1 (Ne.symm hxm)
    have hU : ∃ j, ∃ x ∈ h, x ∉ D ∧ rk m x = j := by
      by_contra hU
      push Not at hU
      exact hne (Subset.antisymm hDh fun x hx => by
        by_contra hxD; exact hU _ x hx hxD rfl)
    obtain ⟨x, hx, hxD, hxj⟩ := Nat.find_spec hU
    refine ⟨x, hx, hxD, fun y hy hyD hyx _ => ?_⟩
    have := rk_mono (above y hy hyD) hyx
    exact Nat.find_min hU (hxj ▸ this) ⟨y, hy, hyD, rfl⟩
  by_cases he : e ∈ D
  · exfalso
    apply hne
    refine Subset.antisymm hDh fun x hx => ?_
    by_cases hxe : x = e
    · exact hxe ▸ he
    rcases hh.1 hx (hDh he) hxe with h1 | h1
    · exact hDd e he x h1
    · cases x <;> simp_all [le_def, le]
  · push Not at hc
    have hDr : ∀ x ∈ D, x = r := by
      intro x hx
      cases x with
      | r => rfl
      | c k => exact absurd hx (hc k)
      | t => exact absurd (hDd t hx (c 0) (by simp [le_def, le])) (hc 0)
      | l k => exact absurd (hDd _ hx (c k) (by simp [le_def, le])) (hc k)
      | e => exact absurd hx he
    refine ⟨E, E_hist, fun x hx => ?_, fun m hm _ i => ?_, e, le_refl e, fun h' => ?_, ?_⟩
    · rw [hDr x hx]; simp [E, le_def, le]
    · rw [hDr m hm]; rfl
    · exact absurd (hDr e h') (by simp)
    · intro x _ _ hxe
      apply not_cp
      intro n hn
      subst hn
      simp [lt_def, le] at hxe

/-- The witness: NoBackBranch, NC, IA everywhere, robust realisation, yet a busy chooser (so
NoBusy is not necessary) and no global NoNature (so 71.THM5 does not apply). -/
theorem witness : NoBackBranch Bz ∧ NC ch ∧ (∀ m, IA ch m) ∧ Robust ch ∧ ¬ NoBusy ch ∧
    ¬ GlobalNoNature ch ∧ (∀ n, c (n + 1) < c n) :=
  ⟨noBack, nc, ia, robust_of_esc noBack nc ia esc, not_noBusy, not_globalNoNature, descends⟩

end Bz

end Agree.Chains.Escape
