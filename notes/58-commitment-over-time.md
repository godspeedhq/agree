# 58 — Commitment over time, built

*Stage 58. Date: 2026-12-10. The user accepted the recommended next phase: a model of commitment over
time and covenant.*

## Plain-language summary

Until now, commitment was described only in words. This stage builds it in Lean, with wills that
change from one moment to the next.

A party is **committed** (in the simplest sense) if it never withdraws an outcome it has once accepted.
Five things follow or are shown:

1. **If everyone keeps that commitment, agreement once reached lasts.** Whatever was acceptable to all
   stays acceptable to all.
2. **If agreement ends, someone withdrew something.** So if everyone was committed, the end of
   agreement is always somebody's breach. If nobody was committed, it is only a divergence (13.REV3).
3. **Deferring safely to someone needs that person to be committed**, unless you know exactly what the
   deferrer will choose. Then a weaker, tailored commitment is enough (05.THM2, 05.REM1).
4. **Stage 06's covenant table is now built.**
   - Two strangers can agree today and fall apart tomorrow.
   - Two committed parties can still act differently, since commitment keeps wills overlapping, not
     acts the same.
   - Agreement can last without anyone being committed in this sense: both may keep one agreed
     outcome while dropping others.
5. **Agreement can be secured without a fixed common outcome.** Two parties can each limit themselves
   to a few possible wills so that any will of one overlaps any will of the other. Agreement then
   lasts, however each changes, without coordinating. Yet no outcome is **guaranteed in advance** to
   stay acceptable. *(Corrected in 64.REV1: an earlier wording said "no single outcome stays
   acceptable", which is false for particular trajectories. "Anchor" in this stage is renamed
   "fixed common outcome", since 08 uses "anchor" in another sense.)*

   A single **act** relied on by another is different. To be safe in every case, it must fall in
   every will the other might hold, so it needs a common point (05.THM1).

*Example.* Three restaurants: 0, 1 and 2. Ann will only ever accept {0, 1} or {0, 2}; Ben only {0, 1}
or {1, 2}. Whatever each picks, there is a restaurant both accept, so they never fail to agree.
But no restaurant is safe in advance: 0 fails if Ben picks {1, 2}, 1 fails if Ann picks {0, 2}, and 2
fails if Ann picks {0, 1}. Someone who has to **book a table now**, on their behalf, cannot be sure of
getting it right.

Breaking and mending: agreement can be restored after a breach by widening wills again. But "has never
been broken" cannot be restored (07.THM3). Both facts are now machine-checked.

Nothing here says whether breaking a commitment is wrong. That question, and forgiveness, stay
deferred.

---

## 1. Definitions

**58.DEF1.** Time is ℕ. Party i's will at time t is a finite set L_i(t) of outcomes.
- **Agreement at t** (09.DEF1): some outcome lies in every L_i(t).
- **Non-narrowing commitment** (05.DEF5, 11.DEF1 K3a): L_i(t) ⊆ L_i(t+1) for every t.
- **Unbroken record up to t:** nobody narrowed before t.
- **Possible wills (a covenant as restriction, 05.DEF6):** a family F_i of wills party i may hold. A
  trajectory keeps the covenant if L_i(t) ∈ F_i for all t.

**58.REV1 (of 54.REV2).** 54.REV2 put the temporal model of commitment with the normative extension.
That was too broad. Commitment, breach and divergence are **structural**: commitment is already
derived (13.REV3, 14.DEF9), and no primitive is added here. What stays deferred is whether a breach
is *wrong*, what is owed after it, and forgiveness.

## 2. Results (all ✓L, `Commitment.lean`)

**58.THM1 (`covenant_endures`) [general].** If every party is non-narrowing, agreement at s gives
agreement at every t ≥ s. Any number of parties.

**58.THM2 (`end_needs_narrowing`) [general].** If agreement holds at t and fails at t+1, some party
narrowed between t and t+1. This proves 13.THM3(b): under K3a, ending agreement is a breach by the
narrower. With no commitments, it is a divergence (13.THM3(a), by definition).

**58.THM3 (`deference_safe_iff`) [general].** Delayed deference to L (the deferrer picks a best
outcome in L, for its own evaluation u) is safe for **every** u iff every possible next will of the
leader contains L. This is 05.THM2, machine-checked.
**58.CEX1 (`tailored_safe`) [model].** With a known evaluation, deference can be safe while the leader
is not committed (05.REM1).

**58.CEX2 (06.CEX3, built).**
- `strangers_model` (M6): agreement at 0, none at 1, no commitment.
- `covenant_without_act` (M7): both non-narrowing, each acting within its own will, wills agreeing at
  every time, acts different at every time.
- `endures_without_nonNarrowing` (new row): agreement at every time, both keep the outcome `true`,
  neither is non-narrowing.

So:
- the covenant (Rel₂, read as K3a, a **stipulated** reading, as with K3b in 56.REV1) gives lasting
  agreement **of wills** (THM1);
- it does not give agreement of acts (M7);
- lasting agreement does not need it (new row).

**58.THM4 (`record_stays_broken`, `restored_but_record_broken`) [general; model].** A broken record
stays broken (07.THM3). In the model, agreement at 0 is ended at 1 by narrowing and re-entered at 2 by
widening (07.DEF3): restored, with the record broken for ever after.

**58.THM5 (`cross_no_anchor`, `endures_without_anchor`) [model].** Two parties, outcomes {0, 1, 2},
families F₀ = {{0,1},{0,2}} and F₁ = {{0,1},{1,2}}.
- Every will in F₀ meets every will in F₁. So **any** trajectories keeping the covenant agree at
  every time, with no coordination between the parties.
- No outcome lies in every will of F₀ ∪ F₁.

## 3. What it shows

**58.ARG1 (two kinds of security).** Securing agreement against change can work in two ways:
- **anchored**: a fixed outcome stays acceptable to all (non-narrowing, or keeping one point);
- **cross-intersecting**: each party's possible wills always meet the other's possible wills, with
  nothing fixed (THM5).

Anchoring is necessary when something must be **done** on the strength of the agreement before the
wills are known: a deferrer's act, a booking (05.THM1). It is not necessary for the wills to keep
agreeing.

This refines 05.ARG1 ("commitment or disclosure"). For agreement **of wills** (not for a deferrer's
act, which 05.ARG1 concerned), a third route exists: a mutual restriction of possible futures, with
no fixed point. It is itself a form of self-restriction (05.DEF6). *(Scope added in 64.REV1.)*

**58.ARG2 (relation to 08.THM1).** 08.THM1 says pure mutual reference leaves content undetermined, so
content needs an anchor. THM5 is about something else: **persistence** of overlap, not
**determination** of content. They do not conflict. In THM5 the content at each time is fixed by the
parties' current wills.

**58.ARG3 (limits).**
- The layers trust and understanding (07.DEF1) are not modelled.
- Wills here are bare sets, with no evaluation.
- The honest-error variant of M7 stays withdrawn (39).
- THM5 is one model. Which families are cross-intersecting is a known combinatorial question
  (cross-intersecting families) and is not pursued.
- Commitment here is a property of the trajectory, i.e. of what is done, or a restriction to a
  family, i.e. of what may be done. Whether it **binds**, i.e. removes branches from the tree of 14,
  is not modelled. That needs time inside the tree (32 §5).

## 4. Open

**58.OPEN1.** Put commitment inside the branching tree: a commitment at m removes strategies (14.DEF9).
Does 58.THM1 then become "every history consistent with all commitments keeps agreement", and what
replaces THM5's families?

**58.OPEN2.** With more than two parties, do cross-intersecting families (every choice of one will
per party meets) ever need a common point? Helly-type conditions (11.THM5) suggest not in general.
*(Answered no, trivially, after writing: add to 58.THM5 a third party whose only possible will is the
whole set. The non-trivial version asks which n-party families admit no anchor when every party's
family is proper. That is a combinatorial question about cross-intersecting families and is not
pursued here.)*

---

## 5. Addendum: commitment inside the branching tree (58.OPEN1, in part)

*Plain language.* In the branching tree of stage 14, a commitment is a set of plans an agent binds
itself to. Three things are now proved:
- **Keeping everyone's commitments is one thing, not many.** A course of events is faithful to each
  person's commitment separately exactly when it carries out a combined plan.
- **My commitment can never be made impossible to keep by yours, whatever we commit to, exactly when
  every combination of plans can be carried out.** By stage 32, that means: when the tree is viable.
  With no chance branching, it means our choices are independent at every moment.
- **Without that, commitments can clash through the world.** Two people whose choices are tied, so
  that both choose yes or both choose no, can commit to "yes" and "no". Each commitment can be kept on
  its own. Together they cannot, although neither commitment is about the other.

**58.DEF2 (14.DEF9 in the tree).** At the root of a discrete tree, a commitment of i is a set K_i of
i's strategies. A history is **faithful** to a strategy of i if, at every node it passes, it lies in
the cell that strategy prescribes for i. The commitments are **jointly keepable** if some history is
faithful, for each i, to some strategy in K_i.

**58.THM6 (`realises_iff_faithful`) [general].** A history realises a profile iff it is faithful to
each agent's strategy. ✓L

**58.THM7 (`keepable_iff_allRealisable`) [general].** Every family of non-empty commitments is jointly
keepable iff every profile is realised. With 32.THM1–2:
- in well-formed trees, iff the tree is viable;
- with no nature, iff IA holds at every node. ✓L

**58.CEX3 (`conflict_through_world`) [model].** One node, two agents, successors "both yes" and "both
no". Commitments "0 chooses yes" and "1 chooses no" are each keepable, and not jointly keepable. ✓L

**58.ARG4.**
- (a) IA has a second reading: **no commitment can be defeated by another's commitment through the
  structure of the world.** This complements 14.THM5 (no one can guarantee what another can prevent).
- (b) 58.THM7 is about **some** faithful history existing. If nature may still choose, keeping
  commitments whatever nature does is the robust version. That is now proved:

  **58.THM8 (`robustlyKeepable_iff_iaAll`) [general].** In well-formed trees, every family of
  non-empty commitments can be kept together whatever nature does iff IA holds at every node, with
  or without nature (via 38.THM1). ✓L
- (c) The first half of 58.OPEN1 is not answered. Wills over histories, and "every history faithful
  to all commitments keeps agreement", are not yet modelled in the tree.

*[REV 95.CEX3: THM5's family is a genuine second-order will, not storable as one set.]*

*[REV 98.THM6: THM1 preserves joint consistency, not concord (`committed_breaks_concord`).]*
