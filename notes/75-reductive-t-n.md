# 75 — Can obligations be defined from attitudes? (reductive T_N, 67.OPEN1)

*Stage 75. Date: 2026-12-10. T_N alongside T_S, continued. Lean: `ReductiveTN.lean` (layer 2).*

## Plain-language summary

Stage 67 left two ways for obligations that no promise creates (T_N) to arise:
- **primitive:** a further ingredient, given and not defined;
- **reductive:** defined from what the parties already have, their wills or their evaluations, by a
  fixed rule. Example: "you must stay within the standard the rule computes from everyone's
  attitudes".

Stage 67 also showed what such a standard must be like to **anchor agreement**: it must be
**determinate**, picking one outcome (67.THM6). A standard that leaves room lets compliant parties
disagree completely (67.CEX1).

**This stage finds the price.** A determinate standard computed from attitudes cannot treat
outcomes even-handedly (75.THM1, THM3). It must prefer some outcome that **no party's will or
evaluation picks out**:
- when everyone is indifferent between two outcomes, the rule must still pick one;
- if it treated the outcomes alike, it couldn't.

An even-handed standard that permits a set of outcomes is **trivial** when everyone is indifferent:
it permits everything or nothing (75.THM2). So it cannot anchor agreement there (75.COR1).

**What this means for T_N.** A rule from attitudes can serve as an anchor only by building in an
asymmetry between outcomes that comes from **outside** the attitudes it reads. So the reductive
route does not escape a further ingredient. It moves it into the rule: a fixed preference among
outcomes. That is formally what the primitive route posits.

**What this does not mean.** It is not an argument that such a preference exists, or that it is
good. It says only what any anchoring standard must contain **if** there is one (67.PHIL1).

*Example.* Two people are indifferent between meeting at noon and at one o'clock. Any rule that
always names a time, and treats noon and one alike, contradicts itself: swapping the two times
changes nothing in their attitudes, so the rule would have to name both. A rule that says "noon, when
in doubt" works, but the preference for noon comes from the rule, not from them.

---

**75.DEF1 (reductive standard).**
- A **determinate standard** is a function std from will profiles to outcomes (or from evaluation
  profiles: ι → X → ℕ).
- A **set-valued standard** is F from will profiles to sets of outcomes.
- **Neutral:** relabelling outcomes relabels the result (09.DEF5; for set-valued rules, Roles'
  `NeutralSet`; for evaluations, `NeutralEval`).

*Free:* the rule. *Derived:* nothing else. No hypotheses on the number of parties.

**75.THM1 (`determinate_standard_not_neutral`) [general].** With two or more outcomes, no
determinate standard from will profiles is neutral. ✓L
*Immediate:* this is 17.THM1 (`no_neutral_resolute`) read as a standard. The content is the reading.

**75.THM2 (`neutral_standard_trivial`) [general].** A neutral set-valued standard permits everything
or nothing at the profile where every party wills everything. ✓L

**75.COR1 (`neutral_standard_no_forcing`) [general; immediate].** If it permits anything there, two
compliant wills can be disjoint singletons. ✓L

**75.THM3 (`determinate_eval_not_neutral`) [general].** With two or more outcomes, no determinate
standard from evaluation profiles is neutral. Same argument at the all-indifferent evaluation
profile. ✓L

**75.THM4 (`standard_forces`) [general; immediate from 67.THM6].** A determinate standard with
compliant non-empty wills forces all wills to its outcome. ✓L

**75.ARG1 (where the asymmetry comes from).**
- THM1 and THM3 use only neutrality, at the all-indifferent profile. Anonymity is not needed. So the
  asymmetry cannot be supplied by favouring a **party** (a leader): a leader's rule is still
  non-neutral at indifference, where the leader is indifferent too.
- The asymmetry must lie in the **outcomes**. Something distinguishes them that the attitudes do
  not.
- In the framework's terms, that is a non-neutral component over X: P7 "objective good" (DEPENDENCIES
  §4), or a P4b evaluation held by no party. *[REV 83.REV11: or a mere convention, e.g. a tie-break
  "noon when in doubt". A fixed outcome-asymmetry need not be an evaluation, nor "better"; PHIL1's
  "some content counts as better" should read "some content is singled out".]*
- So, for the anchoring role: **reductive T_N with a neutral rule cannot anchor; reductive T_N with a
  non-neutral rule has a primitive outcome-preference built into the rule.**

**75.ARG2 (scope).**
- **Anchoring is not the only role an independent obligation could play.** Obligations that do not
  pick out a single outcome (for example "do not prevent what all others will",
  `agreementSet`-style, which is anonymous and neutral; Roles) are reductive and coherent. They just
  do not force agreement.
- So the result is about **anchoring**, not about T_N as such.
- T_S faces the same constraint. A T_S anchor is someone's committed will, which is non-neutral
  because it comes from **that party**. That is 08.THM1's anchor list again: a source (T_S) or a
  non-neutral standard (T_N).

**75.PHIL1 (neither privileged).**
- Both routes to a determinate anchor involve an asymmetry:
  - T_S: an asymmetry of **parties**, someone's will counts as the source;
  - T_N: an asymmetry of **outcomes**, some content counts as better.
- The mathematics shows that one or the other is unavoidable wherever an anchor is needed and
  attitudes are symmetric. It does not choose between them, and it does not show that either kind of
  asymmetry is justified.

*Standing check (64.ARG1, 74.ARG1).*
- **Immediate:** THM1 (from 17.THM1), COR1, THM4.
- **Hypotheses:** two or more outcomes; neutrality.
- **Non-vacuity:** a non-neutral determinate standard exists (any constant rule). A neutral
  set-valued standard exists (`agreementSet`, 26.THM2).

**75.OPEN1.** *([REV] answered in 76.THM3.)* Partial neutrality: rules neutral only among outcomes some party distinguishes. Is the
residual asymmetry then confined to ties, as 26.THM5's authority was confined to residual
indeterminacy?

*[REV 103 (audit-102 A5): THM1 is immediate, a restatement of 17.THM1.]*
