# 37 — Roles re-examined: selection, facilitation and execution

*Stage 37. Date: 2026-12-10.*

## Plain-language summary

Stage 26 separated eight roles a party can play: authority, responsibility, influence, selection,
coordination, execution, testimony and verification. It claimed they are independent, giving for each
a model where it alone is present. Stage 31 accepted the one-way separations. The roles question of
31.OPEN2 (can they occur together on the same matter?) was still open.

Checking the definitions for that question found an error.

1. **As worded, "selection" and "execution" are the same thing.**
   - Selection: "i's choice makes a difference to which outcome is realised, others held fixed."
   - Execution: "i's choice is a but-for source of the outcome."

   At one moment these are word-for-word the same condition. So 26's model "selection, and no
   execution" cannot exist.

2. **The repair, and what it shows.** What 26 meant by selection is choosing **among agreed
   outcomes**. With that repair:
   - selection implies execution;
   - facilitation (making the difference between an outcome that fits and one that does not) also
     implies execution;
   - when the actual outcome fits, execution is **exactly** selection or facilitation.

   *Example:* a clerk who files the agreed contract, and could have not filed it, either chose
   which agreed version to file (selection) or made the difference between the deal going through
   and not (facilitation). There is no third way to be the one who carried it out.

3. **Exactly five of the eight on/off patterns for these three roles are possible**, and all five
   occur (machine-checked). "Execution alone" happens only when the outcome does **not** fit the
   agreement.

4. **Coordination has the same issue, depending on reading.** If the coordinating signal is a free
   choice that makes a difference to whether the parties fit, it is facilitation, and so execution.
   Coordination without execution needs a signal that is **not** freely chosen: one fixed by
   information, like a traffic light.

So **execution is not independent of the other roles.** It is the general "made a difference"
relation, and selection and (chosen) facilitation are special cases of it. The other roles, which
rest on commitments, information and wills, are untouched.

---

## 1. The definitions, side by side (26.DEF1)

At moment m, with the others' cells fixed and no nature (so that the cells determine the outcome):
- **Act-determination (selection), as worded:** some alternative cell of i gives a different outcome.
- **Execution:** i is a but-for source (14.DEF8) of "the outcome is x", where x is the actual
  outcome. That is: some alternative cell of i gives an outcome other than x.

These are the **same condition**. (Across time, with others' later choices open, 14.DEF8 is even
weaker: it needs only *some* history through the alternative cell where x fails.)

**37.REV1 (of 26.DEF1 and 26.THM1).**
- 26.THM1's row "selection, all others absent" is **impossible** under 26.DEF1: a model with
  selection has execution.
- The row "execution: … i neither selected x" assumes a narrower selection than the one defined.
- 26.THM1's claim that "the one-way separations are all shown" is **withdrawn** for the pair
  (selection, execution).

**37.DEF1 (selection, repaired).** i *selects* at m if some alternative cell of i gives a **different
outcome that also fits**, while the actual outcome fits: a choice among agreed outcomes. This is what
26's prose describes ("wills all accept X; i's act picks the outcome").

Facilitation is unchanged (26.DEF1): some alternative cell of i changes **whether** the outcome fits.

## 2. Results (one moment; `lean/Agree/Outcome.lean`)

**37.THM1 [general].**
- (a) (`sel_exec`) Selection ⇒ execution.
- (b) (`fac_exec`) Facilitation ⇒ execution.
- (c) (`five_combinations`) The five patterns (selection, facilitation, execution) permitted by (a)
  and (b) all occur:

| sel | fac | exec | Model (i's alternative gives …) |
|---|---|---|---|
| – | – | – | the same outcome |
| – | – | ✓ | a different outcome; neither fits |
| ✓ | – | ✓ | a different outcome; both fit |
| – | ✓ | ✓ | a non-fitting outcome instead of a fitting one |
| ✓ | ✓ | ✓ | one alternative gives another fitting outcome, a second a non-fitting one |

The three remaining patterns are excluded by (a) and (b). ✓L (all constructive)

**37.THM2 (`exec_iff_of_fits`) [general].** If the actual outcome fits, execution ⇔ selection or
facilitation. ✓L
*Proof:* an alternative giving a different outcome either fits (selection) or not (facilitation). ∎

**37.COR1.** "Execution alone" (no selection, no facilitation) happens **only** when the actual
outcome does not fit. Carrying out an agreement, when one could have done otherwise, always involves
choosing among agreed outcomes or making the difference to whether the agreement is met. 26's
execution row describes someone who "brings x about under an agreement others made". That is
facilitation, a role 26.DEF1 defines but does not count among the eight.

## 3. Coordination

**37.ARG1.** 26.DEF1: a coordination device is "an act of i that is a signal observed by others …
and correlates their choices so that the joint outcome fits". Two readings:
- **Chosen signal, counterfactual:** i could send another signal, and with the others' strategies
  held fixed it would lead to a different joint outcome. Then i is a but-for source of the outcome:
  **execution**. If the alternative signal leads to non-fit, it is also **facilitation**.
- **Unchosen signal (information-driven):** the signal is fixed by i's information, with no
  alternative cell, like a traffic light or a public announcement of a fact. Then there is no
  execution, and coordination is close to **testimony** (an act whose type depends on information,
  observed by others).

26.THM1's coordination row ("i's own act has no other effect") is coherent only on the second
reading, or if the alternative signals lead to the **same** outcome. In that case the signal does no
counterfactual work, and "correlates their choices" holds only of the actual run. **37.REV2:** the
coordination row is restricted to the unchosen reading. Aumann's correlation device (26, 28) is a
chance mechanism, not a chooser, so it fits that reading.

## 4. Co-occurrence on one matter (31.OPEN2, roles)

**37.ARG2 [sketch, not machine-checked].** The remaining roles are defined from separate
ingredients:

| Ingredient | Roles |
|---|---|
| commitments | authority, responsibility |
| changes in others' wills or evaluations | influence |
| information and observation | testimony, verification |
| outcome difference | selection, facilitation, execution (37.THM1) |
| signal | coordination (37.ARG1) |

Placing a model for each ingredient side by side at one moment, on one matter, gives every
combination that respects 37.THM1 and 37.ARG1, by the same method as 34.THM1. That is 5 outcome
patterns times 2⁵ for the other five roles, on the unchosen reading of coordination.

This is **sketched**: a full machine check needs the commitment and information machinery in one
model, which 34 had only in part. Recorded as 37.OPEN1.

**37.REV3 (of 31.OPEN2).** For the roles: co-occurrence on one matter is **sketched** (37.ARG2),
subject to the dependencies of 37.THM1 and 37.ARG1. It is not "all 256 combinations".

## 5. What this changes downstream

- **26.THM2** (facilitation without will-determination): unaffected. Its models do not use the
  selection–execution separation.
- **26.THM5** (residual discretion) and **26.THM4** (equal standing): unaffected.
- **26.REV1** ("leader" = will-determiner; act-determiner and facilitator are separate): unaffected,
  but "act-determiner" should be read as **executor**, with selection as the special case among agreed
  outcomes (37.DEF1).
- **DEPENDENCIES §3**: "execution, but-for source" stays derived from P1a and P2. Selection and
  facilitation are now listed as special cases of execution.

## 6. Audit

- **Is 37.THM1 a restatement?** (a) and (b) are one-line consequences of the definitions, recorded
  because 26 asserted the opposite. The content is the exhaustive table (c) and THM2.
- **One moment, no nature.** With nature, "outcome" is a distribution of histories, and "different
  outcome" needs care. Not examined.
- **Failed attempt (kept as history):** 26.THM1's selection row, an independence model that
  contradicted its own definitions. It went unnoticed in two audits (31 accepted the one-way
  separations). This is the same failure as 14.CEX1: a model described in words, never built.

## 7. Revisions

- **37.REV1**: 26.THM1's selection/execution separation withdrawn; selection repaired (37.DEF1).
- **37.REV2**: 26.THM1's coordination row restricted to unchosen signals.
- **37.REV3**: 31.OPEN2 for roles: sketched, with dependencies.
- **37.REV4 (of 31.REV3)**: "26.THM1 supplied all 56 one-way separations" is withdrawn. At least
  (selection, execution) fails, and (coordination, execution) fails on the chosen reading.

## 8. Open questions

- **37.OPEN1** Machine-check 37.ARG2 with commitments and information in one model.
- **37.OPEN2** With nature: is "execution" one notion, or does it split into raising the chance of
  the outcome and guaranteeing it (dstit)?
- *(Independence tables swept in 39.)* **37.OPEN3** Every model stated only in words in the log should be built, at least once, in Lean.
  Which remain? (A sweep is due.)
