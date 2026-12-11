# 60 — Trust, reliance, obligation and breach

*Stage 60. Date: 2026-12-10. The user's plan, step 2: the normative side, excluding forgiveness. Step
3 applies throughout: keep the normative distinguishable from the structural, test whether the
existing structures suffice, and state when the two compose.*

## Plain-language summary

The user asked us to keep apart six things:
- what a party **can** do;
- what it is **permitted** to do;
- what it has **committed** to do;
- what another is **entitled to rely on**;
- what another **actually expects**;
- what **changes** when a commitment is broken.

They also asked whether trust is a basic ingredient, and to separate trust from trustworthiness and
justified reliance from mere expectation.

**1. No new ingredient appears to be needed, on one condition** *(an argument, not a theorem;
64.REV3)*. Here T_S, the structural side of the fork kept open since stage 08 (no objective good
supplied), is **identified** with "obligations come only from commitments". If that holds, all six
can be defined with what the theory already has. The step "a commitment addressed to j entitles j"
is a definitional bridge principle (already presupposed in 26.DEF1). In the Lean model, entitlement
is a bare datum, and capability, permission and commitment are not modelled. The six notions use:
- choice (what one can do);
- information and belief (what one knows and expects);
- commitments (what one has bound oneself to);
- labelled acts (a promise is an act addressed **to** someone).

If there are obligations that no commitment creates ("T_N"), entitlement needs a further ingredient.
That fork stays open.

**2. You cannot know that a free person will keep their word.** Suppose they could still choose
otherwise, and nothing you observe reveals their choice in advance. Then you do not know what they
will do (60.THM1). So trust in a free person is never knowledge. It rests on two things:
- knowledge of the **past**: the promise was made, the record of keeping it;
- belief about the **future**.

*Example.* Ann promised Ben she would come tomorrow. Ben can know she promised; he heard her. He
cannot know she will come, because she can still choose not to, and nothing he observes reveals her
choice. What Ben has is justified reliance: he is entitled to rely on her, and he knows he is.
Whether he also **expects** her is a separate matter.

There are ways out, in which knowing becomes possible:
- the other is not free to do otherwise (noticed in 59.PHIL14, Heb 6:17, "immutability");
- the knower's information anticipates the choice by other means: evidence correlated with it, or a
  binding commitment that removes branches.

This is not a premise drawn from the text (64.REV3).

**3. The four attitudes come apart.** Entitlement, justified reliance, trustworthiness and trust
occur in every combination allowed by one link: you are justified only if you are entitled
(60.THM5).
- *Trusting someone who isn't trustworthy:* Ben expects Ann; she won't come.
- *Being entitled without being justified:* Ann promised, but Ben never heard it.
- *Trustworthy but not trusted:* Ann will come; Ben doesn't expect her.

**4. A breach changes some things and not others.**
- It always breaks the "commitments kept" part of the relationship. That is what a breach is.
- It changes the **agreement** only if some will narrows (58.THM2; possibly the other party's).
  Breaking a promise in act
  can leave the wills overlapping.
- It changes the other's **knowledge** only if they observe it.
- It changes the other's **obligations** only if their own commitment was conditional on the
  breaker's. A party whose commitment is unconditional stays bound.
- It changes the other's **expectations** only if they learn of it, and only if their expectations
  respond to evidence.

All 12 combinations allowed by "expectations change only with knowledge" occur (60.THM8).

*Example.* Ann and Ben agree to share driving; Ben's turn depends on Ann having driven. Ann secretly
fails to drive one day. Ben is now released from his turn, but he does not know it (60.THM3). His
expectations don't change, because he saw nothing (60.THM2). Their wills still agree on sharing.
Only the "commitments kept" part of the relationship has failed.

**5. When normative and structural compose.**
- (a) A party can always tell what it owes exactly when what it owes depends only on what it observes
  (60.THM9). Otherwise it can be bound or released without knowing.
- (b) Everyone's commitments can be honoured together, whatever they are, exactly when every
  combination of plans can be carried out (58.THM7–8). Where the world ties choices together,
  "ought" can outrun "can" through no fault of anyone's commitments.

---

## 1. Definitions (all from existing structures)

**60.DEF1.** Fix agents i (who commits) and j (who relies), a moment, and a content φ (a set of
histories, typically "i performs").

| Notion | Definition | Structure used |
|---|---|---|
| **capable** | i has a choice cell within φ (i can see to φ) | P2 (14.DEF5) |
| **permitted** (T_S) | i's act lies within all of i's commitments (29.DEF1) | P2, P4a |
| **committed** | i's will is restricted to φ, reflexively; i.e. self-consistency (58.DEF1, 59.OPEN6) | P4a |
| **entitled to rely** (T_S) | i committed to φ **by an act addressed to j** (a promise to j) | P2 (labelled act; 25.THM4 as corrected by 28.REV3), P4a; a bridge principle |
| **justified reliance** | entitled, and j **knows** it is entitled | + P3 |
| **expects (trust)** | j **believes** i will see to φ | P3 with belief (35) |
| **trustworthy** | i in fact sees to φ (on the actual history) | P1a, P2 |

**60.DEF2 (directedness).** The addressee of a commitment is not a new primitive. A promise is an act
type labelled with its addressee. *(Corrected in 64.REV3: 25.THM4 is a one-way embedding of labelled
actions into act types, not inter-translatability (28.REV3).)* This is a **definition**, not a
construction, and
the commitment it creates is the change of will that follows. Under **T_N**, an entitlement could
exist with no promise. Then a new primitive (P7, objective good or right) is needed (08.OPEN6,
29.OPEN1). **The fork stays open.**
*[REV 87.PHIL2: "not a new primitive" holds only if act types carry addressees; the addressee is
not recoverable from beneficiaries (87.CEX2).]*

**60.REV1 (of 59.OPEN6, answered in part).** "Commitment" (self-consistency) and "covenant" (making
another's reliance safe, 05.DEF6) separate as follows:
- **covenant to j = commitment + direction to j + disclosure to j** (justified reliance);
- a commitment kept but undisclosed makes reliance safe **in fact** (05.THM2) but not **justified**.

## 2. Results (all ✓L, `Normative.lean`)

**60.THM1 (`no_knowledge_of_free_choice`) [general].**
- Hypotheses:
  - at h, every choice cell of i is compatible with what j observes (j's information does not
    anticipate i's choice);
  - some cell of i avoids φ.
- Conclusion: j does not know φ at h.
- *Corollary (argued):* knowledge that a free agent will perform requires either that the agent is not
  free with respect to it, or that j's information anticipates the choice (by disclosure, correlated
  evidence or a commitment that removes branches). **Under the hypothesis that j's information does
  not anticipate i's choice**, trust in a free agent is belief, not knowledge. ✓L (THM1 itself; the
  corollary is argued). *(Scope restored in 64.REV3. THM1, THM2 and THM9 are immediate from the
  definitions; THM2 holds because Bel is a function of the observation.)*

**60.THM2 (`bel_constant_on_cells`) [general].** Belief determined by observation is the same at
histories j cannot tell apart. So an unobserved breach cannot change j's expectations. ✓L

**60.THM3 (`obligation_unknown`) [general].** Suppose j's commitment is conditional on i's
performance, and j cannot tell a history where i performed from one where i did not. Then j knows
neither that it is bound nor that it is released. ✓L

**60.THM9 (`always_knows_status_iff`) [general].** For any status φ: j can tell at every history
whether φ holds iff φ is constant on j's information cells. This is the composition condition for
normative statuses and knowledge. ✓L

**60.THM4–5 (`never_knows_performance`, `justified_entitled`, `all_combinations`,
`belief_consistent`) [model].**
- *The model:* histories record whether i promised j (past) and whether i will perform (future). j
  observes the promise or not, and never the performance.
- *Findings:*
  - j never knows the performance;
  - justified reliance needs entitlement and seeing the promise;
  - all 12 combinations of entitled / justified / trustworthy / expects allowed by "justified ⇒
    entitled" occur.
- *Not vacuous:* belief sets are non-empty, so "expects" is never true merely because j believes
  nothing. ✓L
- *(64.REV1: in the model, entitlement, performance and the expectation rule are independent
  coordinates. Trust is a free attitude that ignores what j observes; only "justified" is computed.
  So the independence here is largely by construction too.)*

**60.THM6–8 (`breach_changes_relationship`, `expectation_needs_knowledge`, `breach_consequences`,
`beliefAfter_nonempty`) [model].** The model evaluates each consequence through the structures
below. *(64.REV1: each is governed by a single free parameter, so the independence in THM8 holds by
construction, as in 56.NOTE1. The only derived link is THM7. Since 64, the wills concern
performance, and i was committed to it.)*
- agreement from the parties' wills (09.DEF1);
- knowledge from j's observation;
- obligation from whether j's commitment was conditional;
- expectation from j's belief rule (responsive or stable);
- relationship from the "commitments kept" layer.

Results:
- **THM6:** the relationship always changes, by definition of breach.
- **THM7:** expectation changes only if knowledge does.
- **THM8:** all 12 combinations of changes to agreement / knowledge / obligation / expectation
  allowed by THM7 occur. ✓L

## 3. Answers to the user's questions

**60.ARG1 (is trust primitive?).**
- **No new primitive:** trust is belief (P3 with plausibility, 35) about another's performance.
- **Not reducible to knowledge** while the other is free (THM1).
- It **can be grounded:**
  - in knowledge of the past (the promise, the record);
  - in entitlement (a directed commitment).
- Grounding is not derivation. Going from "she always kept her word" to "she will" needs the belief
  layer's plausibility ordering, which knowledge alone does not supply. How trust is **updated** by a
  history of interactions (a plausibility order revised by observed performance) is **not built**
  (60.OPEN1).

**60.ARG2 (trust vs trustworthiness; justified reliance vs expectation).**
- Trustworthiness is a fact about i (performance, or a disposition to perform). Trust is an attitude
  of j's.
- Justified reliance is entitlement plus knowledge of it. Expectation is belief.
- THM5 shows all four come apart, subject only to justified ⇒ entitled.

**60.ARG3 (what a breach changes; not equivalent).**
- Breach (13.DEF2): i acts outside a commitment i had.
- What it changes, by THM6–8:
  - the relationship's commitment layer: **always**;
  - the agreement of wills: only if i's will also narrows (58.THM2);
  - j's knowledge: only if observed;
  - j's obligations: only if j's commitment was conditional on i's;
  - j's expectations: only through j's information (THM2), and only for a responsive j.
- 07.DEF1's **Trust** layer ("each believes the other committed") is about expectation, so it need
  not change. 07.ARG1's "characteristic secondary effect" of a commitment-breach on the other's
  component is therefore **not automatic**. It needs observation and a responsive belief rule.
  *(Recorded as a refinement of 07.ARG1.)*

**60.ARG4 (what stays outside).**
- Whether a breach is **wrong**, what is **owed** after it (repair, apology), and forgiveness are
  not addressed.
- The model says only what changes, not what ought to follow.
- "Entitled" is defined under T_S. Under T_N it is not yet expressible.

## 4. Structural vs normative (step 3)

**60.ARG5 [ARG].** The normative notions above appear to use **no new primitive** under T_S, read as
above; directedness is supplied by definition (64.REV3). They compose with the
structure under two conditions:
1. **epistemic composition** (THM9): obligations should be measurable for the obliged party's
   information, or it may be bound unknowingly;
2. **practical composition** (58.THM7–8): commitments are jointly honourable, whatever their content,
   iff every profile is realisable (robustly: IA at every node). Otherwise one party's obligation can
   be made impossible by another's, through the world.

The core was **not modified**. The one place where a genuinely independent structure may be needed is
T_N's entitlements without commitment. That is the existing fork, not a new one.

## 5. Open

- **60.OPEN1 (trust from history).** *([REV] answered in part in 63.)* Build belief revision over time: a plausibility order over i's
  dispositions, revised by observed performance. When does a record of keeping justify expectation?
  When does one breach outweigh a long record?
- **60.OPEN2 (reciprocity).** *([REV] rings answered in 65.)* Conditional covenants ("I am bound if you are faithful") make
  obligations depend on the other's acts. THM3 then makes them unknowable without observation. Can a
  pair of conditional covenants be designed so that each party always knows its status (THM9)? Does
  this require mutual observation of performance?
- **60.OPEN3 (T_N).** *([REV] taken up in 67.)* What minimal structure would entitlement without promise need, and does it
  conflict with any established result?

*[REV 101.REV1: REV1's formula describes the *sincere* covenant (attitude ∧ bond); the bond alone is
101's ext model.]*
