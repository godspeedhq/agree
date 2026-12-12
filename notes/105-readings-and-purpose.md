# 105 — Three readings, relative incomparability, and grain relative to purpose

*Stage 105. Date: 2026-12-12. This stage implements the user's decisions on 100.Q1–Q3:
- keep the three readings of a fine will at a coarser grain as separately named constructions;
- make every agreement claim name its space, grain and reading;
- make incomparability relative to a stated set of admissible readings, and separate it from not
  knowing;
- treat grain manipulation as a legitimacy question, relative to a stated purpose.

Lean: `Readings.lean` (integration layer over `OutcomeSpace` and `AgreementLayers`). It reuses
`push`, `inner`, `pull`, `Saturated`, `verdict`, `HProfile`, `KnowsComparable`, `Hk`, `Hg`, `Hm`,
`meetGrain` and `noonOne` from 100; nothing is duplicated. Work by an independent research agent; scrutinised at integration (classification adjusted where marked) and in the stage-108 audit.*

## Plain-language summary

**The running example.** Two people are scheduling a meeting. The fine outcomes are "meet at noon",
"meet at one" and "do not meet". One wills noon, the other wills one. The coarse grain asks only
"do we meet?".

**Three readings (105.DEF1).** When a will drawn finely is judged at a coarser grain, there are three
ways to read it:
- **lenient**: "meet" is acceptable if *some* way of meeting is (the image);
- **strict**: "meet" is acceptable if *every* way of meeting is;
- **grain-respecting**: a reading is given only if the will already respects the grain (it never
  separates two outcomes that the grain lumps together); otherwise there is no reading.

On the noon/one example the three readings give **three different verdicts** (105.CEX1): lenient
says agree, strict says disagree, grain-respecting says incomparable. So the choice of reading is
not cosmetic.

**How they relate (105.THM1–4).** *[REV 109.REV10: read 105.THM1–3; there is no 105.THM4. REV 109.REV6: every "exactly when" and "always coincide" below assumes a surjective grain and at least one party (`strict_respecting_needs_surjective`).]*
- The strict reading of a will is always contained in its lenient reading, if every coarse outcome
  has a fine realisation (surjective grain).
- The grain-respecting reading is defined **exactly when** strict and lenient coincide.
- Strict agreement implies grain-respecting agreement (where defined), which implies lenient
  agreement.
- All three verdicts coincide **exactly when** every will respects the grain. Under a bijective
  grain they always coincide.
- The grain-respecting verdict is always either the fine verdict or "incomparable". It never invents
  agreement or disagreement.

**Claims name their frame (105.DEF2, THM5).** A claim is a record: fine space, coarse space, grain,
wills, reading. Its verdict depends on all of it. Changing only the reading can change the verdict,
for any two readings. Changing only the grain can change the verdict, under every reading.

**Relative incomparability (105.DEF3, THM6–7).** Three notions are now separate:
- (a) incomparable under one particular reading;
- (b) incomparable under every admissible reading;
- (c) the observer cannot tell whether the wills are comparable (an epistemic notion).

(b) gives (a) when there is at least one admissible reading; (a) does not give (b). (c) is
independent of both: all four combinations of (c) with (a)/(b) occur. Lenient and strict readings
never refuse, so if either is admissible, nothing is incomparable in sense (b). Incomparability has
content only relative to a stated set of readings that are allowed to refuse.

**Grain relative to a purpose (105.DEF4, THM8–11).** A purpose is stated as the distinctions it must
see, given by a map p from fine outcomes. A grain is **adequate** for the purpose if it never merges
two outcomes the purpose distinguishes. For example: if the purpose is to book a room, "noon or
one" matters and "do we meet?" is inadequate; if the purpose is to decide whether to travel, "do we
meet?" is adequate.
- An adequate grain preserves the verdict, under every reading, when the wills draw only
  distinctions the purpose requires.
  *[REV 109.REV6: with a surjective grain and at least one party (`adequate_preserves_verdict`); without surjectivity it fails, e.g. one coarse outcome with no fine realisation.]*
- Manufactured agreement always merges a distinction some will draws. If every will draws only
  purpose-required distinctions, that merged distinction is purpose-required, so the grain is
  inadequate.
- An adequate grain never reports lenient agreement that the purpose's own grain would deny; this
  characterises adequacy.
- But "changed the verdict" and "illegitimate" are different. A grain can be inadequate and change
  nothing. A grain can be adequate and still change the verdict, when the wills draw distinctions
  the purpose does not need.

The purpose is **stated data**, not derived from the wills or the grain. Legitimacy relative to
purpose is therefore a supported variation and an independent extension, not a foundational
correction.

---

## Results

**105.DEF1.** `Reading` (lenient, strict, respecting); `RespectsGrain q P` (every will saturated);
`respecting q P : Option (Profile ι Y)` (the image, or `none`); `readAt`; `toH` (a read or unread
coarse profile as an `HProfile`); `rverdict r q P` (100's `verdict` of the reading). ✓L

**105.THM0 [immediate; one unfolding].** `verdict_ofProfile`, `verdict_toH_none` (at least one
party), `rverdict_lenient`, `rverdict_lenient_frame` (the lenient reading is 100's `frameH`),
`rverdict_strict`, `rverdict_respecting_of`, `rverdict_respecting_of_not`, the three `*_agree_iff`
lemmas, `rverdict_ne_incomparable`. ✓L

**105.THM1 (definedness) [general].** ✓L
- `saturated_of_inner_eq_push`: where strict and lenient coincide, the will is saturated (no
  hypothesis).
- `saturated_iff_inner_eq_push`, `respects_iff_inner_eq_push` (surjective grain).
- `respecting_isSome_iff`: the grain-respecting reading is defined iff strict = lenient (surjective).
- CEX `defined_needs_surjective` (reuses 100's `saturated_needs_surjective`).

**105.THM2 (verdict ordering) [general].** ✓L
- `strict_agree_imp_lenient` (surjective).
- `respecting_agree_imp_lenient` [immediate].
- `strict_agree_imp_respecting` (surjective, wills respect the grain).
- `respecting_agree_imp_strict` (surjective).
- `respecting_agree_iff_fine`: grain-respecting agree iff the wills respect the grain and are jointly
  consistent finely (no surjectivity).
- `respecting_fine_or_incomparable`: the grain-respecting verdict is the fine verdict or incomparable.
- `strict_agree_imp_fine` (surjective).
- CEX `strict_respecting_needs_surjective`: without surjectivity, strict agrees vacuously on an
  unrealised coarse outcome while grain-respecting (defined) disagrees.

**105.THM3 (coincidence) [general].** ✓L
- `readings_coincide_of_respects`: on wills that respect the grain all three readings give the fine
  verdict (surjective, at least one party).
- `readings_coincide_iff`: all three verdicts coincide iff the wills respect the grain (same
  hypotheses).
- `respects_of_injective`; `readings_coincide_of_bijective`.

**105.CEX1 (`three_readings_diverge`) [computation].** Noon/one at the meeting grain: lenient agree,
strict disagree, grain-respecting incomparable. ✓L

**105.DEF2.** `Claim ι` = (X, Y, grain, will, reading); `claimVerdict`. The verdict is a function of
the whole record [by construction]. ✓L

**105.THM5 [models].** ✓L
- `reading_not_droppable`: for any two different readings there is one frame (same space, grain and
  wills) where their verdicts differ.
- `grain_not_droppable`: for each reading there is a space and wills where two grains give different
  verdicts.

**105.DEF3.** `IncomparableUnder ρ a` (a); `IncomparableAll ρ A` (b); `ComparableRel ρ A`;
`KnowsComparableRel`, `KnowsIncomparableRel`, `ComparabilityUndetermined` (c). Readings are any
family ρ : R → HProfile ι M, with A ⊆ R the stated admissible set. ✓L

**105.THM6 [immediate].** ✓L
- `incomparableAll_iff_not_comparableRel`.
- `under_of_all`: (b) ⇒ (a) for a nonempty admissible set; `all_of_empty` shows the hypothesis is
  needed.
- `not_all_of_homogeneous`: if a lenient or strict reading is admissible, (b) fails.
- `knowsComparableRel_unit`: with one admissible reading, (c)'s knowledge is 100's `KnowsComparable`.

**105.CEX2–3.** ✓L
- `under_not_all`: (a) without (b) (noon/one; grain-respecting refuses, lenient compares).
- `all_two_grains`: (b) with two distinct admissible readings (grain-respecting at the meeting grain
  and at the noon grain).

**105.THM7 (`undetermined_independent`) [models].** With 100's `Hm`, `Hg`, `Hk`: (c) with (b); (c)
without (a); (b) without (c); neither. ✓L
**105.CEX4 (`undetermined_by_wills`).** (c) arising from not knowing the wills rather than the
identification: the observer does not know whether the parties named exact times or only "meet".
✓L
*[REV 109.REV13: with one admissible reading (a) and (b) coincide, so this does not exhibit (c) together with (a)-without-(b).]*

**105.DEF4.** `Adequate q p` : q x = q x' → p x = p x' (ker q ⊆ ker p). The purpose p is stated
data. ✓L

**105.THM8 (adequacy as factoring).** `adequate_of_factor`; `factor_of_adequate` (codomain of p
nonempty); `adequate_id_iff_injective` [immediate, Iff.rfl; the statement names two different
predicates]; `saturated_of_adequate`. ✓L

**105.THM9 (adequate coarsening preserves the verdict) [general].** `adequate_preserves_verdict`
(every reading; surjective, at least one party, wills saturated for p); `concord_push_iff_of_respects`,
`adequate_preserves_concord` (concord, not only joint consistency). ✓L

**105.THM10 (manufactured concord) [general].** ✓L
- `manufacture_requires_merge`: lenient agreement without fine agreement merges a pair one will
  separates.
- `manufacture_merges_required`: if the wills are saturated for p, the merged pair is one p
  distinguishes, so the grain is inadequate.

**105.THM11 (`adequate_iff_no_false_agree`) [substantive].** A grain is adequate for p iff, for every
two-party profile, lenient agreement at the grain implies lenient agreement at p
(`jc_push_of_adequate` gives ⇒ for any nonempty party type). It generalises 100's
`push_reflects_iff_injective` (p = id). ✓L

**105.CEX5–6.** ✓L
- `inadequate_verdict_unchanged`: purpose = exact time; the meeting grain is inadequate; the wills
  do not separate noon from one; every reading gives the fine verdict (agree).
- `adequate_verdict_changes`: purpose = whether they meet; the meeting grain is adequate; noon/one
  disagree finely, agree leniently, and are incomparable under grain-respecting.

**105.PHIL1.** The purpose is a stated input, like the grain itself. Nothing in the wills fixes it,
and `grain_manufactures_concord` (100) shows the wills cannot police the grain alone. Adequacy is a
test of a grain against a stated purpose, not a derivation of the right grain.

**105.ARG1.** Under the grain-respecting reading the manipulation worry of 100.THM8 largely
dissolves: by `respecting_fine_or_incomparable`, no grain can manufacture agreement or disagreement,
only a refusal to give a verdict. A manipulator can still force "incomparable" by choosing a grain
coarser than the wills.

## Standing checks

- **Immediate:** THM0, `respecting_agree_imp_lenient`, THM6, `adequate_of_factor`,
  `adequate_id_iff_injective` (Iff.rfl; the two predicates are named differently in the statement),
  `saturated_of_inner_eq_push` (a few lines).
- **By construction:** DEF2's dependence on the record; `not_all_of_homogeneous` (homogeneous readings
  are built comparable).
- **Substantive:** THM1–3, THM9–11, CEX1–6, THM7.
- **CEX criteria could fail.** In THM7 each of the four combinations has its conjuncts failing in
  another combination. In CEX5, "inadequate" fails for adequate grains and "every reading gives the
  fine verdict" fails in CEX1. In CEX6, "adequate" fails for p = id (CEX5) and the verdict change
  fails under grain-respecting (it refuses instead).
- **Full hypotheses.** Surjectivity of the grain is needed for THM1 (⇒), `strict_agree_imp_respecting`
  and THM3 (CEXs `defined_needs_surjective`, `strict_respecting_needs_surjective`). At least one party
  is needed wherever "no reading" must count as incomparable. THM9 needs the wills saturated for p;
  CEX6 shows it fails otherwise.
- **No new primitives.** Readings, claims, admissible sets and purposes are parameters or definitions
  over existing ones. No `sorry`, no added axioms (`#print axioms`: propext, Classical.choice,
  Quot.sound).

## Classification

| Result | Classification |
|---|---|
| DEF1, three named readings | supported model variation (user decision 100.Q1) |
| THM1–3, CEX1 | derived mathematical property |
| DEF2, THM5 (claim names frame) | derived mathematical property: formalises a commitment CORE already states (CORE §frame: a claim names space, grain and reading). *[Adjusted on review: the draft said "necessary foundational correction"; CORE already made this commitment after 100.]* |
| DEF3, THM6, CEX2–3 (relative incomparability) | derived mathematical property: formalises CORE's existing clause "for 'incomparable', a class of admissible readings" (from 100.THM11). *[Adjusted on review, as above.]* |
| THM7, CEX4 (epistemic independence) | derived mathematical property |
| DEF4, THM8–11, CEX5–6 (adequacy to purpose) | independent extension; supported variation |
| *[REV 109.REV13: split per 108.DEF1: the purpose map is IE; the relations THM8–11 are DP over it.]* | |
| PHIL1 (purpose as stated data) | unresolved philosophical choice |
| ARG1 (grain-respecting resists manipulation) | derived property; choosing that reading remains a supported variation |
| *[REV 109.REV13: split: the fact (`respecting_fine_or_incomparable`) is DP; the choice of reading is SV.]* | |

## OPEN

- **105.OPEN1.** Which admissible set is the default? Keeping lenient or strict admissible makes (b)
  impossible for homogeneous frames; grain-respecting alone makes "incomparable" frequent.
- **105.OPEN2.** Purposes given by a relation rather than a map (non-transitive "must distinguish")
  are not formalised; the kernel model assumes the required distinctions form a partition.
- **105.OPEN3.** Partial adequacy: a grain may merge only distinctions no will draws (CEX5). A
  will-relative notion ("adequate for these wills and this purpose") is not defined.
- **105.OPEN4.** Heterogeneous spaces per party (100 case 6) are not treated under the three readings.
