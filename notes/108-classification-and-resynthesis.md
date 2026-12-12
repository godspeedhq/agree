# 108 — Classification of every remaining question; re-synthesis after 104–107

*Stage 108. Date: 2026-12-12. Consolidation, not exploration. It carries out item 5 of the user's
decisions after release 0.1.0: classify the resolution of each remaining question as a necessary
foundational correction, a derived mathematical property, an explicitly supported model variation,
an independent extension, or an unresolved philosophical choice; then resume the synthesis and the
adversarial audit. No new Lean module. CORE.md and SYNTHESIS.md are updated in place, with every
change marked [108]. The audit of this stage is recorded in 109.*

## Plain-language summary

After the first release, the user decided four groups of questions: degrees of will, the outcome
space, commitment, and changing parties. Stages 104–107 worked each out. This stage asks one thing of
every question still recorded anywhere in the log: **what kind of answer did it get?**
*[REV 109.REV7: overstated. 108.THM1–2 classify the questions decided after 103 and the items of SYNTHESIS §8, not every OPEN label in the log (213 distinct labels). The full table is notes/consolidation/open-classification.md (109).]*

There are five kinds.
1. **A necessary foundational correction**: something in the foundation was wrong or missing, and had
   to change.
2. **A derived mathematical property**: the answer follows from what was already there, and is proved.
3. **An explicitly supported model variation**: two or more readings are kept side by side, each
   named, none chosen by the mathematics.
4. **An independent extension**: new structure, added on top, that the foundation does not need.
5. **An unresolved philosophical choice**: the mathematics lays out the options and stops; choosing is
   not a mathematical act.

**The headline.** Stages 104–107 found **no necessary foundational correction**. Nothing proved before
became false. One thing the core *said about itself* was wrong: the first release listed "parties
joining and leaving" as something the theory cannot describe. Stage 107 showed that it can, with a
record of who is present at each time and the existing root applied to the present parties. That
corrects the stated **scope**, not the foundation. Splitting and merging do need new structure (a
rule of succession), and enter as an extension.

*[REV 109.REV1: the headline is withdrawn in part. The presence record is a new datum added to
CORE's primitive list (row 19), and changing parties is now a target, so by 108.DEF1's own test this
is a **minimal necessary foundational correction**: one conditional datum, no new law, and nothing
proved before becomes false (the fixed population is `Pres t = univ`). The rest of 104–107 needs no
foundational correction. See 109.]*

**Examples of each kind from these stages.**
- *Derived:* "a high total does not mean everyone is keen" (104); "the grain-respecting reading never
  manufactures a verdict, it can only refuse one" (105); "understanding a promise is knowing what it
  commits you to" (106) *[REV 110.REV4: not derived; a reading set by construction (109.REV2)]*; "leaving never ends agreement among those who stay" (107).
- *Supported variation:* the three meanings of "strong agreement"; the three readings of a fine will
  at a coarse grain; the three binding modes; the two kinds of sincerity; the heir rules at a split.
- *Independent extension:* agreement about a common scale; legitimacy of a grain relative to a
  purpose; capacity read as ability; coercion with a baseline; splitting and merging.
  *[REV 110.REV1–2: capacity as ability and coercion are expressible in B's choice structure given further data (an outcome map; for coercion also an acceptable set and a baseline); they stay IE, with DP over those data (110).]*
- *Unresolved choice:* which "strong" a speaker means; what purpose an agreement serves; whether
  insincere promises bind (the user prefers yes; the mathematics does not decide); what makes a club
  the same club.

## 108.DEF1 (the five classes)

| Code | Class | Test |
|---|---|---|
| NFC | necessary foundational correction | a CORE statement, definition or law was false or missing, and a target cannot be stated without changing it |
| DP | derived mathematical property | proved (✓L or a paper proof) from existing primitives, with no new datum |
| SV | explicitly supported model variation | two or more named constructions are kept; a stated result locates where they differ; none is chosen by proof |
| IE | independent extension | new structure or data, not required by the root or by any current target; the core is unchanged when it is absent |
| UPC | unresolved philosophical choice | the options are formally separated; choosing among them is not a theorem |

A question can get answers of more than one class: for example, the variation is SV and the relations
among its branches are DP. Each row below gives every class that applies, with the governing result.

## 108.THM1 (classification of the questions decided after 103)

| Question | Resolution | Class | Governing results |
|---|---|---|---|
| 95.Q1 binary or graded will | both kept; neither is the nature of will | SV | 95.DEF1; `jc_iff_agreeDeg_top` (binary = Bool-graded) |
| 99.Q1 meaning of "strong agreement" | three named properties S1, S2, S3 | SV | 104.DEF1 |
| — relations among S1–S3 | S1 ⇔ S2 under calibration; S2 ⇒ S3 only for c ≥ 0 *[REV 110.REV10: guaranteed for c ≥ 0; fails for every c < 0 with ≥ 2 parties (109.REV11)]*; S3 ⇏ S2 | DP | 104.THM4, THM8, CEX1–2 |
| — which "strong" a given use means | not decided by mathematics | UPC | 104 classification |
| 99.Q2 degrees beyond ranking | optional cardinal structure; S1 with anchors is ordinal; S2, S3 are not | SV + DP | 104.THM2, CEX3; 99.THM5 (act law sees only the ordering) *[REV 109.REV10: read 99.THM4, `guidesG_rescale`]* |
| 99.Q3 where a common scale comes from | supplied, established, or agreed; no universal prior agreement | SV + DP | 104.THM5, THM9, `external_without_agreement` |
| — agreement about alignments | a second agreement over a second outcome space | IE | `agreedMin_iff_jc` [immediate] |
| — agreed (∃) vs robust (∀) alignment | kept apart | SV | `agreed_not_robust` |
| interpersonal comparability | needed only by S2 (common levels) and S3 (common unit), and differently | DP | 104.THM1, THM6–7 |
| 100.Q1 reading at a coarser grain | lenient, strict, grain-respecting, named and kept | SV | 105.DEF1 |
| — their relations and coincidence | respecting defined iff strict = lenient (surjective grain); all coincide iff wills respect the grain | DP | 105.THM1–3, CEX1 |
| — claims name space, grain and reading | neither grain nor reading can be dropped | DP (formalises CORE F) | 105.THM5 |
| 100.Q2 relative incomparability | three notions (one reading; every admissible reading; insufficient knowledge) | DP (formalises CORE F) | 105.THM6–7, CEX2–4 |
| 100.Q3 grain manipulation | adequacy relative to a stated purpose; coarsening not illegitimate as such | IE | 105.DEF4, THM8–11, CEX5–6 |
| — what the purpose is | stated data, not derived | UPC | 105.PHIL1 |
| 101.Q1 does an insincere promise bind | ext is the **preferred normative model** (user decision); sinc, cont kept | UPC (settled by the user) + SV | 106.THM1 |
| — is the preference forced | no: the core laws hold in every mode | DP [immediate] | `coreLaws_hold`, `core_selects_no_mode` |
| 101.Q2 understanding, genuineness, sincerity | three independent conditions | DP [by construction] | 106.THM2, CEX1 |
| — actual validity vs anyone's assessment | the bond reads the fact; assessment can err; validity can be unobservable | DP | 106.THM3a–d |
| — a bond that tracks assessment | named, not adopted | SV | `BoundAssess`, 106.THM3e, CEX2 |
| — objective vs subjective understanding | if understanding is the promiser's knowledge, ext's bond is not fully public | UPC | 106.THM5f `und_private` |
| 101.Q3 present intention vs resolve | two sincerity variants, independent both ways; two lapse rules | SV + DP | 106.THM4, CEX3–5 |
| 101.Q4 capacity | as power: redundant with E; as ability: a real condition | DP (power) + IE (ability) | 106.THM5a–b *[REV 109.REV4: see 109; ability is re-examined against B's `Guarantees`]* |
| — freedom from coercion | not derivable from 34's freedoms; needs baseline and attribution | DP (non-derivability) + IE (`CoGround`) | 106.THM5c, CEX6 *[REV 109.REV3: the non-derivability holds by construction (`Coerced` does not read 34's data); REV 109.REV4: re-examined against B in 109]* |
| — understanding | derived from knowledge | DP | 106.THM5d–e *[REV 109.REV2: not derived. It **can be read** as the promiser's knowledge of the content, a definable reading set by construction (`und_derived`); its consequences (`undK_cell`, `und_private`) are DP over that reading; adopting it is UPC (106.OPEN1).]* |
| — genuineness | not derived; free data | UPC | 106.THM5g–h, ARG1 |
| 81.OPEN1 joining, leaving | a presence record and the root on the present parties | DP; corrects CORE's **scope text** | 107.THM1–2, CEX1 *[REV 109.REV1: NFC (minimal: the presence record, a conditional datum, added to CORE's list) + DP over it]* |
| — inheritance on joining | none without an act; membership duties pass | DP | 107.THM4, CEX4 *[REV 109.REV1: DP given the presence record; the membership-duty half is by construction (`MemberDuty` is presence)]* |
| — departure | ends membership duties; personal bonds persist | DP | 107.CEX3 |
| — absence vs leaving | not fixed by the record so far | UPC (needs an act or a status datum; IE if added) | 107.CEX2 *[REV 109.REV13: IE: it is missing data, not a philosophical choice]* |
| — ceasing to exist | bonds orphaned without a succession rule | DP | 107.THM3 |
| — splitting | succession relation plus heir rule (duplicate, designate, extinguish) | IE + SV | 107.THM5–6, CEX5 |
| — merging | succession, no rule choice *[REV 110.REV3: among total rules only]*; conflicts become incoherence | IE + DP | 107.THM6a, CEX6 |
| — collective identity | continuity criteria non-unique | UPC | 107.THM9, CEX7–8 |
| — role change | bonds follow the person, role authority the role | DP [by construction] | 107.THM10, CEX9 *[REV 109.REV1: role assignment is a datum: IE, with the results DP by construction over it]* |

**108.THM1 is a classification, not a theorem in the mathematical sense.** Each entry rests on the cited
result. Where that result is [immediate] or [by construction], the class says so.

## 108.THM2 (classification of the questions still open from earlier stages)

These were open before 104 and are not answered by 104–107. Their class records what kind of
answer is available, not that one has been given.

| Item | Class | Note |
|---|---|---|
| 84.OPEN1 honesty criterion stronger than uniformity | UPC (open) | the root's status as root of the thin senses stays conditional on it |
| J3′ rests on the act law L1 | UPC | L1 is stipulated (CORE §4.2) |
| cont has no bridge to 97's run | DP (argued, not proved) *[REV 109.REV13: DP requires proof; read OPEN-M (expected DP)]* | "no commitment primitive" stays proved for ext and sinc only |
| L4 (power-exercise law) vs intrinsic binding | UPC | the rival branch is unmodelled |
| frame given (ℕ-time) vs agreed all the way down (ℤ-time) | SV | 100.THM14–16 |
| 24.OPEN1 agreement for infinitely many parties | UPC | full intersection used, not chosen |
| "agree with" (endorsement); J6 source variants | IE | each would add a component to R |
| plausibility for belief | IE | not in the primitive list |
| 82.OPEN1 self-inclusive wills | IE | needs a hierarchy of W's material |
| 90.OPEN2 collective duties | IE | |
| 92.OPEN1 voting in the powers model | IE | |
| T_S / T_N, F-S / F-I, ac, accP, Hohfeld correlativity, direction, invalid promises | SV | SYNTHESIS §6, kept by instruction |
| Scripture gaps (consolidation/scripture.md §4) | UPC, or unrepresentable by construction | |
| Lean-audit leftovers (warnings, uncited names, F8, F11, F15–F18) | not questions of the theory | housekeeping |
| forgiveness and restoration | deferred by instruction | |

## 108.ARG1 (no foundational research to reopen)

The user's boundary was to reopen foundational research only where a substantive deficiency is
demonstrated. Stages 104–107 demonstrated none:
- 104 and 105 work entirely inside F and W, over existing definitions (`rescale`, `cut`, `push`,
  `inner`, `Saturated`).
- 106 works inside C. Of the four validity fields, one derives (understanding) *[REV 110.REV4: is a reading set by construction, 109.REV2]*, one is redundant in
  one reading and an extension in another (capacity), and two stay free (coercion, genuineness). The
  validity record's place in the primitive list changes in kind of evidence, not in count.
- 107 adds a presence record. It is a datum of the same kind as the wills, and the root applies to it
  unchanged (`jcon_iff_subtype`). The fixed population is its special case `Pres t = univ`
  (`jcon_univ_iff`). Splitting and merging enter by an extension of which 81's bijections are the
  special case (`breachH_recovers_81`).

*[REV 109.REV1: this argument does not establish "no necessary foundational correction": the added datum meets 108.DEF1's NFC test. Read: no law and no component changes; one minimal NFC to the primitive list.]*

So the core's components and laws are unchanged. Its primitive list gains one conditional datum (the
presence record, for variable-population targets only), and its scope statement is corrected.

## Changes made to CORE.md and SYNTHESIS.md (all marked [108])

- **CORE F:** the three named readings and their relations; claims name the frame; three notions of
  incomparability; purpose adequacy as an extension. The reading is reclassified from an open fork to a
  supported variation, per the user's decision.
- **CORE W:** S1–S3 and alignment as data; binary and graded both kept.
- **CORE P:** the presence record; the succession extension; inheritance and departure results.
- **CORE C:** ext as the preferred normative model, not forced; the validity fields classified one by
  one; fact vs assessment; the two sincerity variants.
- **CORE §4.1:** row 15 (validity record) re-described; row 19 (presence record) added. The count is now
  nineteen primitive data, five of them conditional.
- **CORE §4.3:** four derived notions added.
- **CORE §6:** item 2 and the fixed-populations scope boundary revised.
- **SYNTHESIS:** status line; §6 fork rows updated, four rows added; §8 user questions marked decided;
  §9 fission row and scope boundaries revised; new §11 summarising 104–107.

## Standing check

- (a) Free vs derived: the presence record is free data (107.OPEN6 asks whether it can be derived).
  The heir rule and the purpose are free data. Understanding is derived *[REV 110.REV4: read: understanding is a reading set by construction]*; genuineness is free.
- (b) Hypotheses: surjectivity of the grain (105.THM1–3), c ≥ 0 (104.THM8), clean start (107.THM4),
  `m ≠ .cont` where 101's results are reused (106.THM1, 107.THM3). *[REV 109.REV13: 106.THM1 (`coreLaws_hold`) holds for every mode, with no such hypothesis.]*
- (c) No Greek or Hebrew is used.
- (d) Immediate or by construction: `core_selects_no_mode`, `agreedMin_iff_jc`, 106.THM2, 107.THM10,
  `jcon_iff_fill`, 105.THM6.
- (e) No new module.
- (f) Not applicable: no counterexample here claims that every criterion holds.
- (g) Not applicable: no proof here.

## Doubts

- The five classes are not exclusive, and the boundary between DP and SV is a matter of emphasis: a
  variation always comes with derived relations. Rows give both where both apply.
- "Corrects CORE's scope text" is a judgement that the earlier limitation was a statement about the
  core, not part of it. A stricter reader might call it a foundational correction, because the
  release named it as a limit. Either way, nothing proved before is false.
- The presence record is counted as a primitive datum, though it generalises an assumption (fixed ι)
  that was never counted. The count therefore rises by one, while the theory's assumptions do not grow. *[REV 109.REV1: withdrawn: the presence record is a new assumption for variable-population targets.]*

## OPEN

- **108.OPEN1.** Whether the presence record can be derived from B (parties as holders of choice
  partitions at a moment) is 107.OPEN6. If it can, row 19 leaves the primitive list.
