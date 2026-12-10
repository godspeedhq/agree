# 63 — Trust from a history of interactions (60.OPEN1)

*Stage 63. Date: 2026-12-10. User's plan, step 2 (normative, excluding forgiveness). This concerns
**expectations** only. It says nothing about whether trust **ought** to be restored, and nothing about
forgiveness, which stays deferred.*

## Plain-language summary

Stage 60 found that trust in a free person is belief, not knowledge, and that belief needs more than
the record: it needs a sense of which explanations are more plausible. This stage asks how trust
changes as a record builds up, and what one breach does to it.

Picture Ben trying to work out **what kind of person** Ann is. He has some candidate kinds in mind,
ranked from most to least plausible. He believes the most plausible kind that fits what he has seen.

**1. Ben can recover his expectation after a breach only if he had already allowed for a kind of
person who is reliable but can fail.** If the only reliable kind Ben ever entertained was "never
fails", one failure rules it out for good, and no later record brings it back (63.THM1, COR1).
Learning from evidence cannot fix this. Only changing the list of kinds he considers can, and that is
a different operation from learning.

*Example.* Ben thinks Ann is either "always on time" or "never reliable". She is late once. Now
"always on time" is ruled out, and only "never reliable" fits. However punctual she is afterwards,
learning alone will not bring back his confidence. If Ben had also allowed for "punctual but
occasionally delayed", his confidence could return (63.CEX1).

**2. The more perfect the reliability Ben has in mind, the more one breach weighs.** In the
probability version:
- whatever Ann's past record, if Ben's "reliable" kind is close enough to perfect, a single breach
  almost wipes out his confidence in it (63.THM2);
- if Ben's "reliable" kind allows some failure, a long enough record outweighs any single breach
  (63.THM3).

So high standards make trust **brittle**, and tolerance of error makes it **resilient**. This is a
fact about the shape of expectations, not a recommendation.

---

## 1. Qualitative model (✓L, `Trust.lean`)

**63.DEF1.**
- **Kinds:** a set Θ of kinds, each predicting performance pred(θ, t) ∈ {yes, no} for each round t,
  with a plausibility rank.
- **Fits the record:** a kind fits a record of n rounds if it predicts every observed outcome.
- **Believed:** the kinds that fit and have minimal rank among those that fit. This is AGM-style
  conditioning on a plausibility order (35).
- **Expects performance in round n:** some kind is believed, and all believed kinds predict
  performance.

**63.THM1 (`restore_needs_fallible_kind`) [general].** If i failed in some round t < n and j expects
performance in round n, then j entertains a kind that fails at t and performs at n. ✓L

**63.COR1 (`no_restoration_without_fallible`) [general].** If every kind predicting performance in
round n predicts it in every round (only perfect keepers are expected to keep), then after any breach
j no longer expects performance. ✓L

**63.CEX1 (`model_restoration`) [model].**
- *The kinds:* perfect, fallible (fails once, in round 0, then performs) and unreliable, ranked in
  that order.
- *Findings:*
  - j expects performance before the breach, believing "perfect";
  - after the breach, j believes "fallible" and expects performance again;
  - without the fallible kind, j does not expect performance after the breach.
- *Not vacuous:* after the breach, "unreliable" also fits the record and is excluded only by rank.
  ✓L

*Caveat.* The fallible kind here fails at a specific round. A realistic hypothesis space has
"fails at some round", i.e. many kinds. THM1 covers any hypothesis space; the model is the minimal
illustration.

## 2. Probabilistic model (✓L)

**63.DEF2.** Two kinds: reliable (performs with chance a) and unreliable (chance b), with 0 < b < a.
After k performances and one breach, the odds of reliable against unreliable are multiplied by
(a/b)^k · (1 − a)/(1 − b).

**63.THM2 (`breach_decisive_as_perfect`) [general].** For any fixed k, as a → 1 from below, this
factor tends to 0. ✓L *[REV 74.REV15: read with 0 < b < 1; the Lean has no hypothesis on b, and
at b = 1 division by zero makes the factor 0, so the statement is degenerate there.]*

**63.THM3 (`record_outweighs_breach`) [general].** If b < a < 1 and 0 < b, the factor grows without
bound in k. ✓L

**63.ARG1.** COR1 is the qualitative limit of THM2: a = 1 is a "perfect keeper", and one breach is
decisive. THM3 is the qualitative CEX1: a fallible reliable kind lets a record outweigh a breach.

## 3. What it adds

**63.ARG2 (two kinds of change in trust).**
- **Learning:** conditioning on the record, within a fixed space of kinds.
- **Reconceiving:** changing the space of kinds, e.g. coming to allow that a reliable party can
  fail.

Restoring expectation after a breach of a party modelled as perfect requires reconceiving (COR1).
*[REV 74.REV16: precisely, when **every** kind j entertains that predicts performance is perfect. If
j believed "perfect" but also entertained "fallible" (lower ranked), learning suffices: CEX1.]*
The framework has learning (P3 with plausibility). It does not have reconceiving: the space of
possibilities is fixed in every model (P1a). That is a limit of the framework, recorded, not
repaired (63.OPEN1).

**63.ARG3 (relation to 60).**
- 60.ARG3 found that a breach changes expectations only through information, and only for a
  responsive j. 63 adds **how** a responsive j's expectations change, and when they can come back.
- 07.THM3 ("a relationship defined by an unbroken record cannot be restored") has an epistemic
  counterpart here: an **expectation** grounded in a perfect-keeper hypothesis cannot be restored by
  conditioning.

**63.ARG4 (scope).**
- This is about expectation, not entitlement or obligation. Whether j **should** keep a fallible kind
  in view (charity), or **ought** to restore trust, is normative and, where it concerns the moral side
  of restoration, deferred.
- The probabilistic model has two kinds and independent rounds. Correlated behaviour, more kinds,
  and strategic i (who knows j is watching) are not modelled.

**63.PHIL1 (no forced correspondence).** 59.PHIL13 recorded faithfulness that persists when the
other is unfaithful (2 Tim 2:13). 63 is about the **relier's expectations**, not the committed
party's faithfulness. It does not bear on that text, and none is claimed.

## 4. Open

- **63.OPEN1 (reconceiving).** *([REV] answered in 85: no new material; one new update law, awareness
  growth, derivable from conditioning only when surprise-driven in a fixed queue.)* Model changes in the space of possibilities themselves, e.g. as
  awareness growth. Does any established result depend on the space being fixed?
- **63.OPEN2 (strategic reliability).** *([REV] partly answered in 70 §2, for a non-strategic relier.)* If i knows j's expectations depend on i's record, i's
  performance becomes strategic (reputation). When does reputation make a commitment self-enforcing?
