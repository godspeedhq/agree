*Consolidation report (stage 99), written by an independent agent and kept verbatim as evidence; see notes/99-scales-and-the-role-of-will.md.*

# Scales — does graded agreement need a common scale? (consolidation of 95)

Lean: (scratch)
(namespace `Agree.Scales`, imports `Agree.WillOrders`, `Agree.AgreementLayers`). 53 theorems, checks
clean from `lean/` with no warnings. `#print axioms` on 15 key results: only propext, Classical.choice,
Quot.sound (then removed). No repo file was modified. Binary wills remain the baseline; graded wills
are treated as a supported variation, and neither is claimed as the universal nature of will.

## Plain-language summary

1. **A common scale is needed only where degrees are compared across people.** Stage 95 said graded
   agreement needs a common scale. That holds for only some graded notions.
   - "Some outcome is acceptable to each of us, by each one's own standard" needs no common scale.
     Each party needs a threshold or an anchor outcome ("better than the status quo").
   - So do "we rank the outcomes the same way" and "we have the same favourite".
   - A common scale is needed for "we each accept x to degree at least 2", "x is the most agreed
     outcome (best worst-off degree)", sums of degrees, and "you care about this more than I do".
   - A middle case: "I care more about this change than about that one" needs a cardinal scale for
     each party, but no comparison between parties.
2. **At a single level, a common scale adds nothing beyond per-party thresholds.** Agreement to a
   common degree d is exactly per-party-threshold agreement, and every threshold pattern can be
   rewritten as common-degree agreement after per-party shifts. What a common scale really adds is
   **a link between levels across parties**: a threshold for each party at every level.
3. **Will vs evaluation can be derived from the act law, but only where they diverge.** If an
   attitude must guide choice, it is pinned down from the unlabelled pair plus the choices, whenever
   the two attitudes rank some pair oppositely (costly restraint). If they never diverge, action
   cannot tell them apart. With no law at all, the roles cannot be told apart. The act law sees only
   the **ordering**: degrees beyond the order are invisible to action.
4. **Binary wills are graded wills on a two-point scale, cut at "accept".** Binary agreement is
   scale-free, because "accept" is the top, and the top is defined by order alone. Without a common
   scale, a graded will is a nested chain of binary wills (re-representation). The one genuinely new
   datum is the cross-party identification of levels, and the will's own role law does not supply it.

---

## Definitions (DEF)

**S.DEF1.**
- `rescale φ P i x = φ i (P i x)`: per-party re-scaling. A common map is `φ i = ψ`.
- `OrdOf P i x y := P i x ≤ P i y`: ordinal content.

*Classes of maps:*
- PP-SM: per-party strictly monotone;
- PP-WM: per-party monotone;
- PP-Aff: per-party positive affine;
- PP-Tr: per-party translation with a common positive factor, `a·v + bᵢ`;
- C-SM: common strictly monotone;
- C-Aff: common positive affine.

*Inclusions:* PP-SM ⊇ PP-Aff ⊇ PP-Tr ⊇ C-Aff, and PP-SM ⊇ C-SM ⊇ C-Aff. Invariance passes to
subclasses; non-invariance passes to superclasses.

**S.DEF2 (notions).**
- (i) Acceptable outcomes:
  - `ThrAgree t P` (JC of `cut (P i) (t i)`);
  - `AnchorAgree a P` (JC of `{x | P i (a i) ≤ P i x}`, per-party anchors);
  - `ImproveAgree a P` (∃x ∀i, `P i a < P i x`, one public anchor).
- (ii) Ordering: `SameOrder`, `Discordant`, `kendall` (number of discordant pairs).
- (iii) Preferred outcome: `IsTop`, `CommonTop`.
- (iv) Cross-party comparison:
  - `AgreeDeg d` (95);
  - `MaximinBest` (∀y ∀j ∃i, `P i y ≤ P j x`);
  - `SumBest` (ℚ);
  - `MoreIntense` (interpersonal difference);
  - `IntraMore` (intrapersonal difference).
- Roles:
  - `GuidesG g ch` (choice is g-maximal on every finite menu);
  - `OnMenu ch`;
  - `Mind` = (will, eval, ch);
  - `roleFree m` = ({will, eval}, ch).
- Binary: `boolWill L` (indicator into Bool).

*Free:* D, the per-party maps, thresholds, anchors, ch. *Derived:* cuts, orderings, JC of derived sets.
No common scale is introduced as a primitive.

## Results

### 1. Necessity of a common scale

**S.THM1 (ordinal content = per-party re-scaling)** `ordOf_rescale`, `rescale_of_same_ord`
[general].
- PP-SM preserves orderings.
- Conversely, equal orderings imply that Q = f ∘ P, with each fᵢ strictly monotone **on the range of
  Pᵢ**. Not on all of D: gaps in D can block a global extension. This is a doubt for the table's
  PP-SM column, which uses global maps.

**S.THM2 (acceptable outcomes, per-party thresholds)** `cut_rescale`, `thrAgree_rescale`
[general; **by construction**: the threshold is transported with the scale]; `thrAgree_const`
[immediate].
- Threshold agreement needs no common scale, only a per-party threshold.
- *Caveat (self-challenge):* `ThrAgree t P` is literally binary JC of the wills `cut (P i) (t i)`.
  The graded structure is idle here. This is not graded agreement surviving; it is binary agreement.

**S.THM3 (what a common scale is)** `agreeDeg_common_scale_iff` [general].
- If each party's scale is order-isomorphic to the common one by φᵢ, then agreement to common degree
  d′ is threshold agreement at φᵢ⁻¹(d′).
- So a common scale is exactly a **level-indexed system of per-party thresholds**, monotone in the
  level.

**S.THM4 (one level carries no more)** `thresholds_as_common_degree` [general, ℤ].
- Every per-party threshold pattern is agreement at one common degree after per-party translations.
- With S.THM3: **at a single level**, a common scale and a choice of per-party thresholds have the
  same agreement content. The common scale has content only **across levels**.

**S.THM5 (anchors)** `anchorAgree_rescale`, `improveAgree_rescale` [general]; `improve_calibrated`
[immediate after `simp`].
- Anchored acceptability is ordinal: no threshold needs transporting.
- An anchor graded equally by all is a calibration point of a common scale.
- So public anchors (reference outcomes) give **scale-free comparability through common outcomes**,
  not through common degrees.

**S.CEX1 ((f) check on anchors)** `anchorAgree_const_trivial` [immediate]. With one public anchor
and the weak reading, anchored agreement always holds (the anchor itself qualifies). Content needs
per-party anchors or the strict reading (`ImproveAgree`).

**S.CEX2 (single common degree is not ordinal)** `agreeDeg_not_translation_invariant` [model]. This
is 95.CEX2 sharpened: even per-party **translations** (affine, order-preserving) change agreement to
degree 2.
- `agreeDeg_common_rescale` [general]: C-SM with d transported preserves it.

**S.CEX3** `common_graded_not_ordinal` [model, Padoa]. 95's common graded set (the graph-wise
intersection) is not a function of the parties' orderings.

**S.THM6 (ordering)** `sameOrder_rescale`, `discordant_rescale`, `kendall_rescale` [general];
`kendall_zero_of_sameOrder` [general].
- Kendall-type agreement is invariant under PP-SM.
- `sameOrder_not_weakMono` [model]: a non-injective map creates ties and manufactures same-ordering.

**S.THM7 (preferred outcome)** `commonTop_iff_jc` [immediate], `commonTop_rescale` [general],
`commonTop_monotone` [general].
- A common top is JC of the top sets. It is PP-SM invariant and is preserved forward by PP-WM.
- `commonTop_not_reflected` [model]: it is not reflected by PP-WM.

**S.THM8 (level comparison)** `maximinBest_common` [general];
`maximinBest_not_translation` [model].
- The "most agreed" (maximin) outcome needs **common levels**.
- It survives C-SM, but not per-party translation.

**S.THM9 (unit comparison)** `sumBest_affine`, `moreIntense_affine` [general];
`sumBest_not_scale`, `moreIntense_not_scale`, `sumBest_not_common_monotone`,
`moreIntense_not_common_monotone` [models; cube is strictly monotone by `Odd.strictMono_pow`].
- Sums and interpersonal intensity need a **common unit, not a common zero**: they survive PP-Tr and
  fail under per-party scaling.
- They also fail under a common non-affine monotone map.

**S.THM10 (intrapersonal intensity)** `intraMore_affine` [general]; `intraMore_not_monotone` [model].
- Survives per-party positive affine maps (different units and zeros).
- Fails under strictly monotone maps.
- So "intensity" splits into a cardinal per-party part (no interpersonal comparison) and an
  interpersonal part.

**S.THM11 (general principle)** `overlap_ordinal` [general; one unfolding, nearly immediate]. Overlap
under a uniform encoding that ignores re-scaling is itself re-scaling invariant.
- Top sets and anchored cuts are such encodings; the fixed-degree cut is not.
- Per-party threshold encodings are **not uniform**. 82.CEX3's warning applies: they are honest
  only because the family is restricted to cuts.

**S.PHIL1 (verdict on 1).**
- A common scale is **necessary exactly for notions that compare degrees across parties**:
  - level comparisons: AgreeDeg at a common d (as a family over d), maximin, 95's common graded set,
    `Lift`;
  - unit comparisons: sums, interpersonal intensity.
- It is **not necessary** for agreement on acceptable outcomes (per-party thresholds or anchors),
  on relative ordering, or on the preferred outcome.
- Intrapersonal intensity needs per-party cardinality only.
- At a single level the common scale is equivalent to per-party thresholds (S.THM3–4). It is a
  genuine datum only as a **cross-level identification**.
- Parties with different scales *can* agree meaningfully:
  - through public anchors (reference outcomes);
  - through per-party thresholds;
  - through ordinal notions.
- An agreed mapping between scales (a calibration) *is* a common scale. Taking it as a further
  agreement is possible, but it is not foundational (argued).

**Repo results depending on interpersonal comparison** (by inspection):
- `AgreeDeg` read as one d across parties as a family;
- `agreeDeg_iff_maximin`;
- `mem_common_hyp` and `agreeDeg_of_common` as a cross-party object;
- `Lift` and `lift_not_from_common`;
- `degree_needs_common_scale`, which is the witness;
- `cut_min` **when g, h belong to different parties** (95.THM3's degree-by-degree BFMY).

**Scale-free:**
- `cut_injective`, `hyp_injective`, `hyp_range_iff`, `cut_antitone`;
- `cut_proj` (per party);
- `graded_restraint_not_monotone`, `graded_will_not_from_evaluation` (single agent);
- `agreeDeg_iff_overlap` at one level (it is binary JC of cuts).

### 2. Will vs evaluation

**S.THM12 (act law is ordinal)** `guidesG_rescale` [general]. A graded will guides a choice function
iff any strictly monotone re-scaling of it does. **Action fixes at most the ordering.** Degrees
beyond the order, and hence any common-scale content, are not grounded in the will's role-defining
law.

**S.CEX4 (no law, no role)** `role_not_from_material` [model; near-immediate]. Swapping the labels
"will" and "evaluation" leaves the unlabelled pair and the choice unchanged. So the will is not
definable from the material (same representation, different meaning).

**S.THM13 (role from law)** `not_both_guide`, `role_from_law` [general].
- Among minds obeying the act law (`GuidesG will ch`) and the choice law (`OnMenu`), the will is
  determined by the role-free data, whenever the two attitudes diverge on some pair (costly
  restraint).
- The divergence condition is symmetric, so it is itself role-free.
- This is **implicit definability** (Beth/Padoa style): "the will is the member of the pair that
  guides choice".

**S.CEX5 (law without divergence)** `role_underdetermined_without_divergence` (with `onMenu_chTop`,
`guides_chTop`) [model].
- Two labelled minds have the same role-free data and both obey the laws, yet have different wills.
- When will and evaluation are ordinally alike, action cannot tell them apart.

**S.THM14** `info_law_blind` [immediate, rfl; illustrative only]. 82's information law treats both
alike, so it does not separate them. This restates 82.PHIL2.

**S.PHIL2 (verdict on 2).**
- The distinction **can be derived, not introduced as a further primitive**, but only **relative to
  the act law**, which stays a primitive law (82).
- It is identifiable only where the attitudes diverge.
- The evaluation is then characterised negatively (the attitude that does not guide). No positive
  evaluation law is formalised.
- Acceptance and intention do not supply an independent derivation, because they are role-laden: an
  intention is a will that guides (argued).
- Commitment (95.PHIL2, a second-order will) presupposes that the first-order will is already
  identified, so it cannot ground the identification (argued).
- 95.THM2's phrase "its degrees are on a common scale" as a **role law** is incorrect. S.THM12 shows
  the role law is blind to degrees. The common scale is a separate interpersonal datum, not part of
  what makes something a will.

### 3. Relationship between the models

**S.THM15 (binary as special case)** `true_le_iff`, `cut_boolWill`, `boolWill_cut` (Set X ≃ X → Bool),
`jc_iff_agreeDeg_top`, `agreeDeg_bot` [general; mostly immediate].
- Binary JC is graded agreement at the top of the two-point scale. The bottom degree is idle.

**S.THM16 (binary is scale-free)** `binary_scale_free`, `topCut_iso` [general].
- Binary agreement survives any per-party strictly monotone embedding of the two-point scale.
- Full acceptance (⊤) is preserved by per-party order isomorphisms, since the top is order-definable.
- *Correction to 95's wording:* yes/no wills do not "get a common scale for free". They need none,
  because acceptance is top-anchored.

**S.THM17** `finite_chain_auto_trivial` [immediate, Subsingleton]. A finite chain has only the
identity automorphism. *Self-challenge:* this does **not** dissolve 95.CEX2. That example uses
non-surjective embeddings, not automorphisms. Whether shared level names ("keen", "accept") give a
common scale depends on their public meaning, which is the anchor route of S.THM5.

**S.THM18** `guides_boolWill_iff` [general]: the graded act law on Bool is the binary act law (a
choice lies in L whenever the menu meets L). The link to 82's set-valued `Guides` is **by inspection
only**. `cuts_chain` [general]: a graded will is a chain of binary wills.

**S.PHIL3 (verdict on 3).**
- Binary wills are the special case D = Bool, cut at top.
- Without a common scale, a graded will is a **re-representation**: a per-party chain of binary
  wills (`cuts_chain`, 95 `cut_injective`). This is the same material as 20.THM4's evaluation chain.
- Its genuine surplus over one binary will is act-guidance on menus where the binary will is silent
  (`guides_boolWill_iff` vs `GuidesG`), and that surplus is ordinal.
- The only datum beyond per-party orderings is the **cross-party level identification**
  (S.THM3). It is an extension, not a re-representation, but it is interpersonal and not supplied
  by the will's role.
- Retain both models:
  - binary as the foundation (scale-free);
  - graded-ordinal as a re-representation;
  - graded-with-common-scale as a variation with an explicit extra datum, used only for the
    notions in S.PHIL1's first list.

## Invariance table

✓ = invariant (threshold transported where marked t); ✗ = not; → = preserved forward only; (inc) =
follows by class inclusion; (a) = argued, not in Lean.

| Notion | PP-SM | PP-WM | PP-Aff | PP-Tr | C-SM | C-Aff | Needs |
|---|---|---|---|---|---|---|---|
| ThrAgree (per-party t) | ✓t `thrAgree_rescale` | → (a) | ✓t (inc) | ✓t (inc) | ✓t (inc) | ✓t (inc) | per-party threshold |
| AnchorAgree / ImproveAgree | ✓ | ✗ `improve_not_weakMono` | ✓ | ✓ | ✓ | ✓ | anchor outcome |
| Binary JC (Bool, top) | ✓ `binary_scale_free` | – | ✓ | ✓ | ✓ | ✓ | nothing |
| SameOrder / Kendall | ✓ | ✗ `sameOrder_not_weakMono` | ✓ | ✓ | ✓ | ✓ | nothing |
| CommonTop | ✓ | → `commonTop_monotone`/`_not_reflected` | ✓ | ✓ | ✓ | ✓ | nothing |
| Act law GuidesG | ✓ `guidesG_rescale` | (a) → | ✓ | ✓ | ✓ | ✓ | nothing |
| IntraMore | ✗ (inc) | ✗ (a) | ✓ `intraMore_affine` | ✓ | ✗ `intraMore_not_monotone` | ✓ | per-party cardinality |
| AgreeDeg d (common d) | ✗ 95.CEX2 | ✗ (a) | ✗ (inc) | ✗ `agreeDeg_not_translation_invariant` | ✓t `agreeDeg_common_rescale` | ✓t | common levels |
| Common graded set | ✗ `common_graded_not_ordinal` | ✗ (a) | ✗ (inc) | ✗ (inc) | ✓t (a, levelwise) | ✓t | common levels |
| MaximinBest | ✗ (inc) | ✗ (a) | ✗ (inc) | ✗ `maximinBest_not_translation` | ✓ `maximinBest_common` | ✓ | common levels |
| SumBest | ✗ (inc) | ✗ (a) | ✗ `sumBest_not_scale` | ✓ `sumBest_affine` | ✗ `sumBest_not_common_monotone` | ✓ | common unit |
| MoreIntense | ✗ (inc) | ✗ (a) | ✗ `moreIntense_not_scale` | ✓ `moreIntense_affine` | ✗ `moreIntense_not_common_monotone` | ✓ | common unit |

The level/unit split follows the social-choice classification of comparability (Sen 1970;
d'Aspremont & Gevers 1977; Roberts 1980) **[REF? — not verified here]**.

## Verdicts

1. **Common scale:** necessary only for cross-party level or unit comparisons (table, last five
   rows). Not for acceptability, ordering or preferred outcome. At one level it is equivalent to
   per-party thresholds.
2. **Will vs evaluation:** derivable from the act law (implicit definability), conditional on
   divergence. Not derivable from the material alone. The act law reaches only ordinal content.
3. **Models:** binary = graded on Bool at top, and scale-free. Graded-ordinal = re-representation
   (a chain of binary wills). Graded-with-common-scale = a genuine extension by one interpersonal
   datum.
4. **Lean:** 53 theorems in `Scales.lean`. No common-scale primitive was introduced. It appears only
   as hypotheses (φᵢ order isomorphisms, or a common ψ).

## Standing checks

- **(a) Free vs derived:** D, maps, thresholds, anchors and ch are free. Cuts, orders, JC sets and
  role identification (under the law) are derived.
- **(b) Hypotheses restated:**
  - invariance theorems assume strict monotonicity (or order isomorphisms, for `topCut_iso` and
    `agreeDeg_common_scale_iff`);
  - `role_from_law` assumes the act law, the choice law and divergence;
  - the cardinal rows are over ℚ, with `SumBest` assuming a `Fintype` of parties.
- **(d)/(g) Immediate or by construction:**
  - immediate: `thrAgree_const`, `commonTop_iff_jc`, `anchorAgree_const_trivial`,
    `improve_calibrated`, `info_law_blind`, `finite_chain_auto_trivial`, `true_le_iff`,
    `agreeDeg_bot`, `overlap_ordinal` (one unfolding);
  - by construction: `thrAgree_rescale`, whose threshold is transported;
  - `role_not_from_material` is near-immediate.
  - The intended distinctions do appear in the statements: per-party vs common map is in the type
    of φ, and divergence vs none separates `role_from_law` from `role_underdetermined_...`.
- **(f):**
  - S.CEX5's criteria (act law, choice law) can each fail: `not_both_guide` shows the act law
    failing for a divergent attitude, and a constant choice fails `OnMenu` (argued).
  - The anchor notion's triviality (S.CEX1) was caught by this check.

## Doubts

- `rescale_of_same_ord` gives maps on ranges only, so "ordinally invariant" (factoring through
  `OrdOf`) is slightly stronger than "invariant under global PP-SM". The table uses the latter.
- Per-party thresholds make (i) binary JC. Calling it "graded agreement without a common scale" may
  overstate the role of grading.
- The evaluation's own law is not formalised, so the role derivation identifies the will, and the
  evaluation only as its complement.
- PP-WM entries marked (a) and the C-SM entry for the common graded set are argued, not proved.
- The REF? for the comparability classification is unverified.

## Questions for the user

- **S.Q1.** When people say they agree "strongly", do you mean (a) everyone is above a public anchor,
  (b) the worst-off is high on a shared scale, or (c) the total is high? Only (b) and (c) need
  interpersonal comparison.
- **S.Q2.** Given that action fixes only the ordering (S.THM12), should degrees of will beyond the
  ordering count as part of the will at all, or as evaluative content attached to it?
- **S.Q3.** Is a calibration between scales (an agreed mapping) itself an agreement, to be treated
  by the framework, or a precondition outside it?
- **S.Q4.** Should 95's PHIL1/THM2 wording be revised by REV marker: (i) "common scale" limited to
  cross-party comparison; (ii) the common scale removed from the role laws; (iii) binary "needs no
  scale" instead of "a common scale for free"?
