# 73 — Indwelling, love, grounds, and learning a disposition (59.OPEN2, OPEN1, OPEN4, OPEN5)

*Stage 73. Date: 2026-12-10. The remaining Scripture questions from 59, as the user asked after 66.
Work by an independent research agent; I scrutinised it before admitting it. Lean: `Indwelling.lean`
(layer 2: it adds provenance channels and rules from wills to evaluations, as in 74.REV1). Results
that hold **by construction** or are **immediate from definitions** are marked as such (64.REV3,
74).*

## Plain-language summary

**Indwelling ("I am in the Father, and the Father in me").** Four precise readings of "a is in b and
b is in a" were tested:
- **Each has all the other's information.** This forces their partitions *[REV 83.REV5: "partitions",
  not "information": what each can distinguish is the same]* to be **identical**: it
  is sameness in one respect, like stage 01's agreement-as-sameness (73.THM1). The parties stay
  distinct only if they differ in something else, such as their wills (73.CEX1).
- **Each one's will contains the other's.** Then the wills are equal: one will (stage 12) (73.THM2).
- **Each one's will determines the other's.** This keeps the wills distinct, and they can even
  overlap at every profile without being equal (73.CEX2).
- **Each knows through the other's act** (stage 69's provenance, made mutual). This is the only
  reading that is symmetric, non-trivial, and **by itself** keeps the two distinct *[REV 83.REV3:
  overstated. Irreflexivity comes from assuming the two are distinct (a ≠ b); provenance then weakly
  discerns them, but it does not ground their distinctness, which is 10.OPEN2. Nor is it the only
  reading keeping them distinct: mutually determining wills can too (CEX2)]*: no one knows
  through themselves (73.THM3).

A general point: any "in" that also holds of each party with itself (reflexive) cannot by itself
tell two otherwise identical parties apart (73.THM4, immediate from definitions). Their distinctness
must then come from somewhere else: a difference of their own, an asymmetric relation such as
sending, a third party, or bare identity (H8).

**A precise "in without loss".** Combine "equal information" with "each has it through the other".
All of it is definable from existing structure. No new primitive is needed. This is a fit of
**shape**: the Greek ἐν is not a claim about information channels.

**Love beyond content.**
- Two situations can show the **same giving act**, and in one the giver values what the other
  wills, while in the other the giver is indifferent (73.CEX3). This holds by construction, because
  evaluation is already independent of action (25).
- More interesting: love as regard for **the person's will**, as opposed to its present content, is
  a rule about what j would value **if i willed otherwise**. It is invisible in any single situation
  (73.CEX4).
- If both parties have such regard, every common will is consistent. Mutual regard alone leaves the
  content open, as stage 06 found (73.THM5).

**Grounds ("Therefore doth my Father love me, because I lay down my life").**
- If the act could not have been otherwise, "the love depends on the act" reduces to "the love is
  constant". A **live** ground needs an act that could have been different (73.THM6).
- What is observed on the actual history cannot settle whether the ground is live (73.CEX5).
- So the framework separates three readings of "because":
  1. live dependence (needs a contingent act);
  2. a rule on kinds of act (extra structure if the act is necessary);
  3. explanation only.

  The mathematics does not choose between them.

**Learning obedience ("yet learned he obedience by the things which he suffered").**
- If dispositions follow from information, will and evaluation by a fixed rule, a change of
  disposition needs a change in one of those (73.THM7).
- Otherwise, learning a disposition can be defined with existing structure: the way of acting
  changes because of experience.
- Behaviour cannot distinguish **learning** obedience from **first exercising** an obedience that
  was always there (73.CEX6).
- Three readings remain: learning what obedience costs (information), a changed disposition, or an
  unchanged disposition shown in new situations. The text's "though he were a Son" fits the first
  and third at least as well as the second. This is noted, not forced.

---

## 1. Indwelling (59.OPEN2)

**73.DEF1.**
- `MutualIn s t`: each feature's kernel is contained in the other's (`KerLe`, both ways).
- `WeaklyDiscerns R a b`: R a b ∧ ¬R a a (10.THM6–7).
- `ProvN`: entities' acts and a channel src : E → E. `Through a b` means src a = b ("a knows
  through b's act").

**73.THM1 (`mutualIn_iff_same_partition`, `mutualIn_refl/symm/trans`) [general].** Mutual
informational containment is exactly equal partitions, and it is an equivalence relation. ✓L

**73.THM2 (`in_antisymm_collapse`, `in_collapse_injective`, `will_containment_collapse`)
[general].** Any reading of "in" as f a ≤ f b in a partial order forces f a = f b when it holds both
ways. Mutual will-containment is equal wills. ✓L (generalises 03.ARG1; immediate from
antisymmetry)

**73.CEX1 (`mutual_info_distinct_parties`) [model].** Equal partitions, different wills: the
parties stay distinct through a monadic difference, not through the relation. ✓L

**73.CEX2 (`codetermined_wills_opposed`, `codetermined_wills_compatible`) [model].** ✓L
- Mutually determining wills can be disjoint at every profile.
- They can also overlap at every profile without ever being equal.

**73.THM3 (`mutual_provenance_twins`, `twin_witness`) [general; model].** ✓L
- Twins with identical acts, each knowing through the other (a ≠ b), have equal information. So
  they are MutualIn.
- `Through` is symmetric between them and irreflexive. So it weakly discerns them.
- Witness on Bool: the swap preserves acts and channels. So they are weakly, not absolutely,
  discernible (08.THM5).

**73.THM4 (`reflexive_never_discerns`) [general; immediate from definitions].** A reflexive relation
never weakly discerns. ✓L
*Consequence:* no symmetric, reflexive "in" can by itself ground the distinctness of parties that
share every monadic property. This answers the question 10.REV2 left open. Whether the texts' "in"
is reflexive, they do not say.

**73.PHIL1.**
- "In without loss" = equal information + mutual provenance. It is definable from P2, P3 and the
  witness notion of 27.DEF4. In Lean, the channel is a further field (`ProvN.src`), as in 69's
  `Prov`; see 74.REV1 on what that makes it.
- **The texts extend the same "in" to the disciples** (John 17:21 "that they also may be one in
  us"). Every candidate here extends to many parties. None **explains** that extension.
- **73.OPEN1:** is there a symmetric, reflexive, inclusion-like "in" that **also** discerns? By
  THM4 it would have to discern by something other than itself.

## 2. Love beyond content (59.OPEN1)

**73.DEF2.**
- `ValuesWill W v`: every outcome i accepts is valued strictly above every outcome i refuses.
- `Tracks E`: E is a rule from i's will to j's evaluation with ValuesWill W (E W) for every W
  (regard *de dicto*).

**73.CEX3 (`love_not_from_acts`) [model; by construction].** Same giving act, optimal for j in both
models. One evaluation values i's will; the other is indifferent. ✓L

**73.CEX4 (`regard_not_from_actual`) [model].** Two rules agree on the actual will (so on actual
evaluation and acts). One tracks i's will; the other is the actual evaluation held fixed. ✓L
Regard for **the person's will**, as opposed to for its content, is a counterfactual rule over i's
possible wills, a dependence across profiles like 09's will-determination.

**73.THM5 (`mutual_regard_any_content`) [model: the rule `track`, threshold 1; 83.REV4].** *Not
general: E W x = if W x then 2 else 1 tracks every W, but its threshold-1 will is everything.* If each will is the threshold of an
evaluation that tracks the other's will, every common will is consistent (06.THM7(c) again). ✓L

**73.PHIL2.**
- **Shown:** within the framework, "love beyond content" has a precise meaning: the dependence of
  j's valuing on i's will, underdetermined by acts.
- **Not shown:**
  - that the texts' love **is** this;
  - that love is anything beyond its content.
- The texts pair love with content: John 14:31, "that I love the Father; and as the Father gave me
  commandment, even so I do". The model is consistent with that pairing.
- **Limit:** an evaluation is a ranking. The affective and personal content of love is not
  represented.

## 3. Grounds (59.OPEN4)

**73.THM6 (`dependence_needs_contingent_act`, `no_live_ground_if_act_necessary`) [general].** If the
act is the same in every history, "u depends on the act" reduces to "u is constant". A live ground
needs a contingent act. ✓L (immediate from definitions)

**73.CEX5 (`ground_not_observable`, `rule_not_from_histories`) [model].** ✓L
- On the actual history, act and evaluation agree across two models; one depends live on the act,
  the other is constant.
- When the act is necessary, two rules on act types agree on the only act ever done.

**73.PHIL3.**
- "Because" has three formal readings:
  1. live dependence (needs contingency, P1 branching);
  2. a rule on act types (extra structure when the act is necessary);
  3. explanation only.
- If the relationship is necessary (30.DEF1), reading 1 is unavailable. So 59.PHIL11's dichotomy is
  now a theorem.
- Which reading John 10:17 intends ("Therefore doth my Father love me, because I lay down my life";
  διὰ τοῦτο… ὅτι, TR 1894 and Nestle 1904) is not decided by the mathematics.

## 4. Learning a disposition (59.OPEN5)

**73.THM7 (`fixed_rule_needs_attitude_change`) [general; immediate].** If dispositions are a fixed
function of (information, will, evaluation), a change of disposition needs a change of one of them.
✓L

**73.DEF3.** Learning a disposition: d₁ = U(d₀, experience), d₁ ≠ d₀, U non-constant in experience.
It uses P2 (a disposition as a profile over situations, 69's D) and P1b (time). **No new
primitive.** Without a fixed rule, dispositions are independent of attitudes
(`disposition_not_from_attitudes`, by construction).

**73.CEX6 (`learning_vs_exercise`, `experience_driven`) [model].** ✓L
- Identical observed acts: one model changes its disposition, the other has constant obedience
  first exercised in a costly situation.
- Non-vacuous update witness.

**73.PHIL4.** Heb 5:8 (KJV): "Though he were a Son, yet learned he obedience by the things which he
suffered". Greek: ἔμαθεν ἀφ' ὧν ἔπαθε(ν) τὴν ὑπακοήν (TR 1894 ἔπαθε, Nestle 1904 ἔπαθεν). Three
readings, which the mathematics separates but does not choose between:
- (R1) information (learning what obedience costs);
- (R2) a changed disposition;
- (R3) a constant disposition realised in new situations.

καίπερ ὢν υἱός ("though he were a Son") fits R1 or R3 at least as well as R2. In 63's terms, R2 is
learning with a fixed space of dispositions, and changing that space would be reconceiving. Heb 5:9
(τελειωθείς) was not verified and is not used.

## 5. Scripture checked (KJV; Greek on Bible Hub, editions named)

- **John 14:10–11**, "I am in the Father, and the Father in me". ἐν…ἐν is the same in TR 1894 and
  Nestle 1904.
  - 14:10 differs between editions elsewhere: TR λαλῶ / αὐτὸς ποιεῖ τὰ ἔργα, Nestle λέγω / ποιεῖ τὰ
    ἔργα αὐτοῦ. Not relied on.
- **John 17:21**, "as thou, Father, art in me, and I in thee, that they also may be one in us". "art"
  is italic in the KJV. TR has ἓν before ὦσιν; Nestle omits it. The argument does not rest on ἓν.
- **John 10:17; 14:31; Heb 5:8** as quoted above.

## 6. Standing check (64.ARG1)

- **Free:** partitions, wills, channels, evaluation rules, dispositions, update rules.
- **Derived:** MutualIn, Through, WeaklyDiscerns, ValuesWill, Tracks, Live.
- **By construction:** CEX3, `disposition_not_from_attitudes`, `rule_not_from_histories`.
- **Immediate from definitions:** THM2 (antisymmetry), THM4, THM6, THM7.
- Their weight is in **which** existing primitive carries each notion, not in the separations
  themselves.

## 7. Limits of abstraction (73.LIM1)

- "In" is modelled only as relations between features (partitions, wills, channels). Nothing models
  presence or co-inherence of persons (69.LIM1).
- Love is modelled as an evaluation (a ranking).
- "Because" is modelled as dependence or as a rule, not as a reason.
- Learning is modelled as a change of function, not as the formation of character through
  suffering as lived.

These are recorded as limits of this framework. They are not claims about what the texts describe.

*[REV 96: indwelling (MutualIn) is closure across histories, not through time; "dwelleth" reads as
MutualIn that also abides (96.CEX2). Abiding in love is `Abides` of Tracks.]*
