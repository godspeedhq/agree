# 99 — Does graded agreement need a common scale? Will vs evaluation from the act law

*Stage 99. Date: 2026-12-11. This stage carries out the user's bounded instruction after 98:
- binary wills stay the baseline and graded wills a supported variation, with neither claimed as
  the nature of will;
- challenge whether a common scale is necessary;
- try to derive the will/evaluation distinction rather than add a primitive;
- relate the two models;
- introduce no universal scale unless it is shown to be necessary.

Work by an independent research agent; I scrutinised it before admitting it. Its report, with the
full invariance table, is kept verbatim in [consolidation/scales.md](consolidation/scales.md). Lean:
`Scales.lean` (integration layer, imports `AgreementLayers`). No common scale appears as a
primitive. It appears only as a hypothesis: one map shared by all parties.*

## Plain-language summary

**A common scale is needed only for comparisons *between* people (99.THM1–3).** Four kinds of
graded agreement come apart.
- **Acceptable outcomes**: each person says what is good enough *for them*. This needs no common
  scale; each person's threshold moves with their own scale. Really it is ordinary yes/no agreement.
- **The ordering of outcomes**: whether we rank things the same way. This needs no common scale.
- **The preferred outcome**: whether we have the same favourite. This needs no common scale.
- **Intensity**: who cares more, or which outcome is best in total. This needs a common **unit**,
  though not a common zero.

"Agreement to a common degree d", and "the outcome where the worst-off party is happiest", need
common **levels**. So stage 95's finding that a common scale is needed is true only of the notions
that compare degrees across parties. A common scale, when present, is exactly a way of lining up the
parties' thresholds at every level. At any single level it adds nothing.

**Will vs evaluation can be derived, given the law that wills guide action (99.THM4–5).**
- The law that the will guides choice sees **only the ordering** of a graded will. Degrees beyond
  the order are not grounded in what makes something a will.
- Without that law, swapping the labels "will" and "evaluation" changes nothing visible, so the role
  cannot be recovered.
- With the law, and where the two attitudes rank some pair differently (costly restraint), the will
  is fixed: *it is the attitude that guides choice*.

So the distinction needs no new primitive beyond the existing act law (82). But it shows only where
will and evaluation diverge, and the evaluation is identified only as "the one that does not guide".

**How the two models relate (99.THM6).**
- **Yes/no wills are the special case** of graded wills with two degrees.
- **Graded wills with no common scale are a re-representation**: a chain of yes/no wills, which is
  existing structure.
- **Graded wills with a common scale are a genuine extension**, by exactly one extra datum: how the
  parties' levels line up.

All three are kept.

**Corrections to stage 95 (99.REV1).**
- 95 said "yes/no wills get a common scale for free". In fact they **need none**.
- 95.THM2 listed "a common scale" among the laws that make something a will. That is wrong: the act
  law is blind to degrees, so the common scale is an interpersonal datum, not part of being a will.
- "Common scale" applies only to comparisons between parties.

---

**99.DEF1.** These re-scaling classes are hypotheses, not primitives:
- PP-SM: per-party strictly monotone maps;
- PP-WM: per-party monotone maps;
- PP-Aff: per-party positive affine maps;
- PP-Tr: a common factor with per-party shifts;
- C-SM: one strictly monotone map for all;
- C-Aff: one positive affine map for all.

Notions defined: `thrAgree`, `anchorAgree`/`improveAgree`, `sameOrder`/`kendall`, `commonTop`,
`AgreeDeg` at a common d, `maximinBest`, `sumBest`, `moreIntense`, `intraMore`, `GuidesG`, `OnMenu`.

**99.THM1 (scale-free notions) [general; `thrAgree_rescale` by construction].** ✓L
- `thrAgree_rescale`, `anchorAgree_rescale`, `improveAgree_rescale`.
- `sameOrder_rescale`, `discordant_rescale`, `kendall_rescale`, `kendall_zero_of_sameOrder`.
- `commonTop_rescale`, `commonTop_monotone`; `commonTop_iff_jc` [immediate].
- Non-injective maps break ordering agreement (`sameOrder_not_weakMono`).
- A monotone map can create a common top (`commonTop_not_reflected`).
- With one public anchor and the weak reading, agreement is trivial (`anchorAgree_const_trivial`,
  caught by check (f)).

**99.THM2 (common levels needed).** ✓L
- `agreeDeg_not_translation_invariant`, `agreeDeg_common_rescale`.
- `common_graded_not_ordinal` (Padoa).
- `maximinBest_common`, `maximinBest_not_translation`.

**99.THM3 (common unit, not common zero).** ✓L
- `sumBest_affine`, `moreIntense_affine`.
- `sumBest_not_scale`, `moreIntense_not_scale`.
- `sumBest_not_common_monotone`, `moreIntense_not_common_monotone`.
- Within one person: `intraMore_affine`, `intraMore_not_monotone`.

**99.THM3a (what a common scale adds) [general].** ✓L
- `agreeDeg_common_scale_iff`: a common scale is a level-indexed system of per-party thresholds.
- `thresholds_as_common_degree` (on ℤ): at one level it adds nothing.
- `overlap_ordinal` [one unfolding].

**99.THM4 (`guidesG_rescale`) [general].** The act law depends only on the ordering. ✓L

**99.THM5 (`role_not_from_material`, `not_both_guide`, `role_from_law`,
`role_underdetermined_without_divergence`, `info_law_blind`) [general; first near-immediate; last
immediate].** ✓L
- With no law, the role is not recoverable.
- With the act law, the choice law and a divergence, the will is implicitly defined.
- Without divergence it is underdetermined.

**99.THM6 (`boolWill_cut`, `cut_boolWill`, `jc_iff_agreeDeg_top`, `agreeDeg_bot`, `guides_boolWill_iff`,
`binary_scale_free`, `topCut_iso`, `cuts_chain`, `finite_chain_auto_trivial`) [general; some
immediate].** ✓L
- Binary = Bool-graded with the top cut, and binary agreement is scale-free.
- Ordinal graded = a chain of binary wills.
- The link of `guides_boolWill_iff` to 82's `Guides` is by inspection.

**99.PHIL1 (verdict).**
- Require a common scale only for interpersonal comparisons: common levels for degree, maximin and
  the common graded set; a common unit for sum and intensity.
- Will vs evaluation is derivable relative to the act law, on divergence.
- Three models are kept: binary (the foundation), graded-ordinal (a re-representation), and
  graded-with-common-scale (an extension by one datum).

**99.REV1.** REV markers added to 95 (wording on the common scale and on binary wills; 95.THM2's role
laws).

**Repo results that need interpersonal comparison (by inspection).**
- `AgreeDeg` read across parties, and `agreeDeg_iff_maximin`.
- `mem_common_hyp` and `agreeDeg_of_common` as cross-party objects.
- `Lift` and `lift_not_from_common`.
- `degree_needs_common_scale`.
- `cut_min` across parties.

**Questions recorded for the user (both readings kept meanwhile).**
- **99.Q1.** Does "agree strongly" mean everyone above a public anchor (scale-free), the worst-off
  high on a shared scale, or a high total?
- **99.Q2.** Action fixes only the ordering. Are degrees beyond the ordering part of the will, or
  evaluative content attached to it?
- **99.Q3.** Is a calibration between scales itself an agreement the framework should treat, or a
  precondition outside it?
*[REV at 104 (label corrected by 109.REV10): Q1–Q3 decided after 103. Q1: the three readings are kept as separate properties S1 (reference point), S2 (minimum on a common scale), S3 (aggregate), never interchangeable (104). Q2: cardinal degree beyond the ordering is optional structure; S1 with anchors is ordinal (104.THM2). Q3: alignment may be supplied, established or agreed; no prior agreement is required universally (104.THM9, ARG1).]*

*Standing check.*
- **Immediate:** `thrAgree_const`, `commonTop_iff_jc`, `anchorAgree_const_trivial`,
  `improve_calibrated`, `info_law_blind`, `finite_chain_auto_trivial`, `agreeDeg_bot`,
  `overlap_ordinal`.
- **By construction:** `thrAgree_rescale`.
- **Distinctions occur in the statements:** per-party vs common is in the type of the map.
- **(f):** the act law fails for a divergent attitude; the anchor triviality was caught by this check.
- **Doubts:**
  - maps exist only on the degrees used (`rescale_of_same_ord`);
  - per-party thresholds may be binary agreement in disguise;
  - evaluation has no formalised law of its own;
  - cells marked "argued" in the table are unproved;
  - the social-choice attribution (Sen; d'Aspremont–Gevers; Roberts) is **REF?**, unverified.
