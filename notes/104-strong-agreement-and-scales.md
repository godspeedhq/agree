# 104 — Three strong agreements, ordinal and cardinal, and the source of a common scale

*Stage 104. Date: 2026-12-12. This stage carries out the user's decisions on degrees of will
(answering 99.Q1–Q3):
- binary and graded wills are both kept, and neither is claimed to represent will universally;
- "strong agreement" names three separate properties, S1, S2 and S3, which are never used
  interchangeably;
- ordinal information is kept apart from cardinal information, and cardinal degree beyond the
  ranking is optional structure;
- a common scale is data, which may be externally supplied, independently established, or itself
  agreed;
- interpersonal comparability is required only where a result depends on it.

Lean: `StrongAgreement.lean` (integration layer, imports `Scales`, hence `WillOrders` and
`AgreementLayers`). No new primitive and no axiom. Whether "exceeds" is weak (≥) or strict (>) is
an explicit parameter `r : Rd` in every definition. Work by an independent research agent; scrutinised at integration (classification adjusted where marked) and in the stage-108 audit.*

## Plain-language summary

Ann, Ben and Cara rate a restaurant. Ann uses stars out of 5, Ben marks out of 10, and Cara says
"poor, fine, good, superb". When do they agree *strongly* that it is a good choice? There are
three different questions.

- **S1: each is above their own bar.** Ann wanted at least 4 stars, Ben more than 6, Cara "good".
  This needs no common scale at all. Each person is measured against a reference point on their own
  scale: a level ("4 stars") or an outcome ("better than last week's place"). If Ben switched to
  marks out of 100, his bar would move with him and nothing would change (104.THM1). With an
  outcome as the reference, S1 depends only on how each person *ranks* things (104.THM2).
- **S2: the least keen is still keen.** "Everyone is at least 7 on a shared 10-point scale." This
  compares people, so it needs the scales lined up. Stars, marks and words must be mapped onto one
  scale. Change that mapping and the verdict can change, even though nobody's ranking has changed
  (104.CEX3).
- **S3: the total is high.** "Our scores add up to more than 21." This needs more than lined-up
  levels: it needs a common *unit*, because a sum mixes how much one person's gain is worth against
  another's.

**They are different.**
- A high total does not mean everyone is keen. Ann's 10 and Ben's 0 average 5, yet Ben is not keen
  at all (104.CEX2).
- "Everyone keen" gives a high total only if the bar is not negative. With bars below zero, everyone
  can clear the bar while the total does not (104.CEX1).
  *[REV 109.REV11: "only if" is too strong. c ≥ 0 is sufficient (`sumStrong_of_minStrong_nonneg`), and the implication fails for every c < 0 when there are at least two parties; with one party S2 and S3 coincide for every c.]*
- S1 and S2 coincide exactly when each person's own bar is mapped to the shared threshold
  (104.THM4).

**Each needs a different kind of comparison.**
- S1 needs none.
- S2 needs common *levels*: it survives any re-labelling of the shared scale that keeps its order,
  but not each person shifting their own scores.
- S3 needs a common *unit*: it survives each person shifting their scores (the threshold moves by the
  total shift), but not a re-labelling that stretches the scale unevenly.

So S2 and S3 need different, incomparable kinds of comparison (104.THM6, 104.THM7). Neither
requirement contains the other.

**Where does the shared scale come from?** It is data: a family of maps, one per person, into a
common scale. There are three sources.
- It may be **supplied from outside**, for example by a guidebook's scale. Then S2 and S3 have
  verdicts with no agreement about the mapping at all, even if the three would disagree about it
  (104.THM9).
- It may be **established independently**, for example by a dish that all three agree is exactly
  "fine". Then S2 at "fine" is just S1 with that dish as everyone's reference, which is ordinal
  (104.THM5).
- It may be **itself agreed**. Then it is an ordinary agreement on a different outcome space: the
  space of mappings (104.THM8).*[REV 109.REV10: read 104.THM9.]* That agreement is yes/no joint consistency, which needs no further
  common scale, so no regress is forced. Agreeing only on a *set* of mappings can leave the verdict
  open (104.CEX4).

For yes/no wills, "strong" adds nothing: S1 above "reject" is plain joint consistency (104.THM3).

---

**104.DEF1.**
- `Rd` = `weak | strict`; `r.rel a b` is `a ≤ b` or `a < b`.
- `RefStrong r t P x` (S1, level form): `∀ i, r.rel (t i) (P i x)`, where `t i` is on party i's own
  scale.
- `AnchorStrong r a P x` (S1, outcome form): the reference is `P i (a i)`.
- `MinStrong r c Q x` (S2): `r.rel c (inf'_i Q i x)`, where Q is on a common linear order C. It
  needs finitely many parties, at least one.
- `SumStrong r c Q x` (S3): `r.rel c (Σ_i Q i x)`, on ℚ.
- `Alignment ι D C := ι → D → C`. Aligned profile = `rescale A P` (99). Strict monotonicity of
  each `A i` is a hypothesis, not part of the definition.
- `AgreedMin W r c P x`: some alignment in every party's will `W i` gives S2.
  `RobustMin`: every such alignment gives S2.

*Free:* the reading r, the references t or a, thresholds c, the alignment A, the wills W over
alignments. *Derived:* everything else.

**104.THM1 (S1 needs no comparison) [general; `refStrong_rescale` by construction].** ✓L
- `refStrong_rescale`: S1 (level form) is invariant under PP-SM, with each reference carried by its
  own party's map.
- `anchorStrong_rescale`: with outcome anchors, nothing needs carrying.
- `anchorStrong_alignment_free` [immediate instance]: no alignment affects anchored S1.
- PP-Aff, PP-Tr, C-SM and C-Aff are sub-classes of PP-SM, so S1 survives them too.
- PP-WM: weak S1 is carried forward (`refStrong_weak_monotone`), but strict S1 is destroyed by
  collapse (`refStrong_strict_not_weakMono`).

**104.THM2 (S1 is ordinal) [general].** ✓L `anchorStrong_ordinal`: in both readings, the anchored
S1 verdict is a function of the parties' orderings `OrdOf P` alone. The level form is ordinal
*given* each party's reference level, which is intrapersonal data.

**104.THM3 (links; binary wills) [immediate].** ✓L
- `exists_refStrong_weak_iff_thrAgree`: ∃x, weak S1 at levels, is 99's `ThrAgree`.
- `exists_anchorStrong_weak_iff_anchorAgree`: the anchored version is `AnchorAgree`.
- `exists_anchorStrong_strict_iff_improve`: strict S1 with one public anchor is `ImproveAgree`.
- `exists_minStrong_weak_iff_agreeDeg`: ∃x, weak S2, is 95's `AgreeDeg`.
- `refStrong_bool`, `exists_refStrong_bool_iff_jc` [general, near-immediate]: on yes/no wills, strict
  S1 above "reject" is joint consistency.

**104.THM4 (S1 vs S2) [general].** ✓L
- `minStrong_iff_forall`: the minimum exceeds c iff every party does (both readings).
- `minStrong_iff_refStrong_const` [immediate]: S2 is S1 with every reference at the common threshold,
  read on the common scale.
- `minStrong_of_refStrong`: S1 ⇒ S2 through a strictly monotone alignment when each `A i (t i) ≥ c`.
- `refStrong_of_minStrong`: S2 ⇒ S1 when each `A i (t i) ≤ c`.
- `minStrong_iff_refStrong_calibrated`: S1 ⇔ S2 when each `A i (t i) = c` (calibrated references).

**104.THM5 (independent calibration) [general; corollary of THM4].** ✓L
`minStrong_iff_anchorStrong_common_anchor`: if one outcome a₀ is placed at c by every party's
alignment, S2 at c is anchored S1 at a₀. This is an alignment fixed by a fact, not by agreement.

**104.THM6 (S2 needs common levels, not a common unit).** ✓L
- `minStrong_common_rescale` [general]: invariant under C-SM, threshold carried along; C-Aff
  follows.
- `minStrong_not_perParty_translation` [model]: under a per-party shift (PP-Tr, hence also PP-Aff
  and PP-SM), *no* transported threshold reproduces the verdicts.

**104.THM7 (S3 needs a common unit, not a common zero).** ✓L
- `sumStrong_translation` [general]: invariant under PP-Tr (one factor a > 0, shifts bᵢ), with the
  threshold transported to a·c + Σbᵢ. C-Aff is the case of equal shifts.
- `sumStrong_not_perParty_scale` [model]: under per-party factors (PP-Aff), no transported
  threshold works.
- `sumStrong_not_common_monotone` [model]: under cubing (C-SM), no transported threshold works.

**104.THM8 (S2 ⇒ S3) [general].** ✓L
- `sumStrong_of_minStrong`: S2 at c gives S3 at n·c (n parties). That is, the average exceeds c,
  in both readings.
- `sumStrong_of_minStrong_nonneg`: S2 ⇒ S3 at the *same* threshold when c ≥ 0.
- Note: this hypothesis refers to the zero, which 104.THM7 says S3's verdicts do not otherwise need.
  So the same-threshold implication holds only on a scale with a fixed zero.
  *[REV 109.REV11: as above, c ≥ 0 is sufficient, not necessary when there is one party.]*

**104.CEX1 (`minStrong_not_sumStrong_neg`) [model].** ✓L Two parties at −½, threshold −1: strict S2
holds and strict S3 fails. At −1 each: weak S2 holds and weak S3 fails.

**104.CEX2 (`sumStrong_not_minStrong`) [model; both readings].** ✓L Degrees (10, 0): S3 at 2·1 holds,
i.e. the average exceeds 1. S2 at 1 fails, and S1 with every reference at 1 fails. A high aggregate
does not make every party strong.

**104.CEX3 (`alignment_matters`, `minStrong_not_ordinal`, `sumStrong_not_ordinal`) [model].** ✓L
- One own-scale profile P0 and two strictly monotone alignments, the identity and a shift of one
  party by −1.
- The aligned orderings are identical, and anchored strict S1 holds under both.
- S2 (strict at ½, weak at 1) and S3 (strict at 2, weak at 3) hold under one and fail under the
  other.
- Padoa corollaries: neither S2 nor S3 is a function of the orderings.

**104.THM9 (alignment as agreement; no forced regress).** ✓L
- `agreedMin_iff_jc` [immediate]: agreed-alignment S2 is joint consistency of the wills over
  alignments, each restricted to the alignments that give the verdict.
- `jc_of_agreedMin` [immediate]: in the agreed mode, agreement on an alignment is required.
- `external_without_agreement` [model; near by construction]: the wills over alignments are not
  jointly consistent and agreed S2 fails, yet S2 under an externally supplied alignment holds. The
  external mode needs no agreement on the alignment.
- `alignment_agreement_scale_free` [immediate instance of 99's `binary_scale_free`]: agreement on
  alignments, read as yes/no joint consistency, needs no alignment of its own.

**104.CEX4 (`agreed_not_robust`) [model].** Every party accepts both alignments of CEX3. Agreed S2
holds and robust S2 fails, so agreeing on a set of alignments may leave the verdict undecided.

**104.ARG1 (no regress forced).**
- An alignment can be supplied externally (THM9), so S2 and S3 do not universally presuppose an
  agreement.
- When an alignment is agreed, the agreement is over a separate outcome space, and the root notion
  (joint consistency of yes/no wills) needs no scale.
- A regress would arise only if the agreement on alignments were itself required to be S2- or
  S3-strong. That is optional. S1-type strength over alignments is again scale-free (THM1 applied to
  that space).

**104.PHIL1 (verdict).**
- "Strong agreement" is three properties:
  - S1 is ordinal and intrapersonal, and needs no comparability;
  - S2 needs common levels (an ordinal interpersonal datum);
  - S3 needs a common unit (a cardinal interpersonal datum).
- The two interpersonal requirements are incomparable.
- Cardinal degree beyond the ranking matters only for S3 (and for 99's intensity notions). It is
  optional structure.
- This answers 99.Q1 by keeping all three, named apart, and 99.Q3 by THM9 and ARG1.

## Standing check

- **Immediate:** `minStrong_iff_refStrong_const`, `exists_refStrong_weak_iff_thrAgree`,
  `exists_anchorStrong_weak_iff_anchorAgree`, `exists_anchorStrong_strict_iff_improve` (`Iff.rfl`;
  the strict/weak distinction is in the statement), `exists_minStrong_weak_iff_agreeDeg`,
  `agreedMin_iff_jc`, `jc_of_agreedMin`, `alignment_agreement_scale_free`,
  `anchorStrong_alignment_free`, `weak_ne_strict`.
- **By construction:** `refStrong_rescale` (the reference is transported).
  `external_without_agreement` is near by construction, since `MinStrong` under a given A takes no W.
  Its content is only that the agreed mode fails there.
- **Distinctions in the statements:** the reading r appears in every definition. Per-party vs common
  maps are in the type of the map. Agreed vs robust vs external are separate definitions.
- **(f) check on the CEXs:**
  - CEX2: S3 can fail, e.g. at (0, 0).
  - CEX1: S2 can fail, e.g. at (−2, −2).
  - CEX3: each of S2 and S3 holds under one alignment and fails under the other. S1 can fail (anchor =
    the outcome itself in the strict reading).
  - CEX4: robust S2 can hold (W = {Aid}).
- **Hypotheses stated fully:** S2 needs `Fintype ι` and `Nonempty ι`. S3 is on ℚ only. Alignments
  are assumed strictly monotone wherever used.
- **The non-invariance results are strong:** they say that *no* transported threshold restores the
  verdicts, not merely that the same threshold fails.

## Classification

| Result | Class |
|---|---|
| S1/S2/S3 kept as three named properties; explicit `Rd` | supported model variation, with a discipline of naming (99 already defined `ThrAgree`, `AgreeDeg` and `SumBest` separately; the foundation was not wrong, only the word "strong" was ambiguous). *[Classification adjusted on review at integration: the draft said "necessary foundational correction".]* |
| THM1, THM2 (S1 scale-free, ordinal) | derived mathematical property |
| THM3 (links; binary collapse) | derived mathematical property |
| THM4, THM5 (S1 ⇔ S2 under calibration) | derived mathematical property |
| THM6, THM7 (S2 common levels; S3 common unit; incomparable) | derived mathematical property |
| THM8, CEX1, CEX2 (S2 ⇒ S3 only with c ≥ 0; S3 ⇏ S2) | derived mathematical property |
| *[REV 109.REV11: "only with c ≥ 0" means "guaranteed with c ≥ 0; fails for every c < 0 with at least two parties".]* | |
| Graded wills with an alignment | supported model variation (binary remains the base) |
| CEX3 (alignment matters) | derived mathematical property |
| Alignment as agreed (THM9, CEX4) | independent extension (a second outcome space) |
| Which of S1–S3 "strong agreement" should mean in a given use | unresolved philosophical choice |
| Agreed (∃) vs robust (∀) reading of agreed alignment | unresolved philosophical choice |

## OPEN

- **104.OPEN1.** S3 is proved on ℚ only. A general ordered additive monoid should work for
  THM7–8, but is not done.
- **104.OPEN2.** Other aggregates (median, trimmed mean, weighted sums) are not treated. Weighted sums
  bring weights as a further datum, with their own source question.
- **104.OPEN3.** The level form of S1 is ordinal only given the reference levels. Whether a level
  reference ("4 stars") is itself an ordinal datum or a hidden calibration is not settled.
- **104.OPEN4.** Agreed vs robust alignment, and agreement on alignments by graded wills, are
  defined only for S2. The S3 analogue is routine but not written.
- **104.OPEN5.** Whether an "independently established" alignment (THM5) is always a common anchor,
  or can arise otherwise (e.g. from behaviour under risk), is left open.
- **REF?** The social-choice background (invariance classes; Sen, d'Aspremont–Gevers, Roberts) is
  still unverified, as in 99.
