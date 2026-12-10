# 26 — Leadership, authority and coordination, re-examined

*Stage 26. Date: 2026-12-10.*

## Plain-language summary

Stage 09 treated a leader as the only party whose will can change the outcome, a "difference-maker".
The user suspected this captures only one kind of leadership. They asked whether eight roles can come
apart, and whether one party can help bring about a collective outcome **without** fixing it by its own
preferences:
- authority;
- responsibility;
- influence;
- selection;
- coordination;
- execution;
- testimony;
- verification.

They also asked whether authority can be conditional, temporary and limited; whether parties can have
equal standing but different responsibilities; and under what conditions, if any, exclusive authority
becomes necessary. Neither leadership nor leaderlessness is to be preferred.

Findings:

1. **"Determining the outcome" has two meanings, and stage 09 used only one.**
   - A party can determine the outcome **through its will**: the outcome follows what it wants.
   - Or it can determine it **through its act**: the outcome follows what it does.

   A referee drawing lots, a chairperson applying an agreed procedure, a dispatcher assigning slots:
   each fixes *which* acceptable outcome happens, without its own wishes entering at all. That is
   facilitation without leadership in the stage-09 sense. Game theory knows this as the **mediator** of
   correlated equilibrium (Aumann 1974; being verified).
2. **All eight roles can come apart.** For each role there is a small model where that role is
   present and the others are absent. Several are relations between parties, not properties of one
   party (THM1).
3. **Authority is naturally limited in scope, conditional and temporary.** As defined (a commitment of
   some parties to accept another's choice), authority always has a matter, a period and possibly a
   condition. "She has authority" as a permanent trait is a summary that **throws information away**
   (THM3).
4. **Equal standing with different responsibilities is consistent, and common.** A structure can treat
   every party alike (any party could have had any role) while every actual arrangement is lopsided.
   Two people deciding who drives and who navigates are an example (THM4, machine-checked).
5. **When is exclusive authority forced?** Only in narrow conditions (THM5–6). Four demands together
   produce the impossibility of stages 10/17:
   - one single outcome;
   - picked by a fixed rule from wills alone;
   - treating outcomes even-handedly;
   - treating parties even-handedly.

   There are four exits, and **only one** of them is giving one party authority:
   - leave the choice open: defer, or return the whole agreeable set;
   - use a fixed default or convention;
   - use a lottery;
   - give someone discretion.

   Even then, a fair-minded rule gives that party discretion **only over what the others left open**,
   never over the whole matter (machine-checked). The one well-known setting where a single dictator
   *is* forced is **Arrow's theorem**: aggregating full rankings into a group ranking. Our framework
   does not require that, which is why the dictator does not appear (THM6).

---

## 1. The roles, defined in the existing structure

No new primitive is introduced: every role below is built from the tree, choices, ~ᵢ, wills and
evaluations (25). Fix a matter M with outcome space X, a moment m, and parties N.

**26.DEF1.**
- **Will-determination (09 leadership).** The outcome on M is a function of Lᵢ alone, over a domain
  of profiles (09.DEF3, with finitely many parties: 24.REV1).
- **Act-determination (selection).** Holding all wills fixed, i's choice at m makes a difference to
  which outcome is realised.
- **Facilitation.** i's choice at m makes a difference to **whether** the realised outcome lies in
  A(P), the agreement set (J1, joint fit). It is not required to make a difference to **which**
  element of A(P) is realised.
- **Coordination device.** An act of i that is a **signal** observed by others (it refines their ~)
  and correlates their choices so that the joint outcome fits. Compare the correlated-equilibrium
  mediator.
- **Influence (of i on j).** i's act or attitude is a but-for source (14.DEF8) of a change in Lⱼ or uⱼ.
  DeGroot weights quantify it (09.THM6).
- **Authority (of i over j, on M, during an interval I, under condition C).** j is committed
  (14.DEF9) to keeping, throughout I, its will on M within whatever i chooses, whenever C holds
  (10.DEF1, now indexed).
- **Responsibility (of i, for φ, owed to S).** i is committed **to S** to see to it that φ (dstit,
  14.DEF7). A breach of it is a breach of i's relationship with S (13.DEF2). It is directed: owed to
  someone.
- **Execution.** i's choice is a but-for source of the outcome (14.DEF8).
- **Testimony (by i, on φ, to j).** i performs an act whose type depends on i's information about φ,
  and j observes it. Stage 27 makes this precise.
- **Verification (by i, of φ).** After the outcome, i's information comes to settle whether φ holds:
  ~ᵢ refines the partition {φ, ¬φ}.

## 2. Independence

*(26.THM1: the one-way separations are all shown; that pairs co-occur needs the side-by-side combination; 31.REV3.)*
*(**[REV] 37.REV1–2.** Not all shown: selection as defined is the same condition as execution, so the
selection row is impossible. Selection repaired as choice among agreed outcomes (37.DEF1), which
implies execution (37.THM1). The coordination row holds only for unchosen signals.)*

**26.THM1 (the eight roles are pairwise independent) [model; one model per row].**

| Role present, all others absent | Model |
|---|---|
| Authority | j committed to accept i's choice on M, but M never arises in the interval. Authority is held and never exercised |
| Responsibility | i committed to S to keep the door locked. i has no say over others' wills and is no difference-maker for any joint outcome |
| Influence | i's remark changes j's will, but i makes no choice on M and has no commitments |
| Selection (act-determination) | wills all accept X; i's act picks the outcome; i has no will on M (indifferent), no commitments, and influences no one |
| Coordination | i posts a signal; the others condition on it; i's own act has no other effect, and i has no will on M |
| Execution | i's act brings x about under an agreement others made; i neither selected x nor holds any commitment about it |
| Testimony | i reports φ to j; i has no choice on M at all |
| Verification | i observes whether φ after the fact; i reports to no one and makes no choice on M |

*Proof.* Each row is a one-moment or two-moment finite model in the style of 14–15. In each, the
listed role's definition is satisfied and the other definitions fail by inspection. ∎

**26.THM2 (facilitation without will-determination) [general; part machine-checked].**
- (a) There are models in which i is an act-determiner (selection) and a facilitator, and the outcome
  is **not** a function of Lᵢ or uᵢ. i may have no attitude on M at all.
- (b) On the set-valued side, the rule P ↦ A(P) is anonymous and neutral (`agreementSet_anonymous`,
  `agreementSet_neutral`). Resoluteness alone forces some departure from even-handedness
  (`no_neutral_resolute`).

*Proof.* (a): the coordination and selection rows of THM1. (b): machine-checked. ∎

**26.PHIL1.** THM2 separates two things the word "leadership" runs together:
- **determining what is done**, a matter of acts;
- **determining according to one's own will**, a matter of wills.

The first is compatible with complete deference: a party can be decisive in act while its will is
entirely conformed to the others' agreement. Stage 13's "self-giving" and stage 21's executive
faithfulness had this shape; it now has a precise definition.

## 3. Authority: relational, scoped, conditional, temporary

**26.THM3 (authority as a relation; the monadic summary loses information) [general].**
- (a) Authority, as in DEF1, is a relation Auth(i, j, M, I, C). Nothing in the definition requires
  M = all matters, I = all time, or C = always.
- (b) "i has authority", defined as ∃ j, M, I, C. Auth(i, j, M, I, C), is a property of i alone.
  Two structures can agree on it while differing in every component.
- (c) Mutual authority on **different** matters is consistent: Auth(i, j, M₁) and Auth(j, i, M₂) with
  M₁ ≠ M₂. On the **same** matter it collapses to committed sameness (10.THM2).

*Proof.* (a) by inspection of the definition. (b) is a Padoa pair (25.DEF1): the same monadic projection
with different scopes. (c) is a two-matter model, plus 10.THM2. ∎

## 4. Equal standing, different responsibilities

**26.DEF2 (standing).** The **constitutive structure** is everything fixed before roles are assigned:
the parties, their capabilities, the commitments that define the joint activity, and the set R of
admissible role assignments. Parties have **equal standing** if every permutation of parties maps the
constitutive structure to itself. In particular it maps R to R.

**26.THM4 (equal standing is compatible with every realised state being asymmetric) [general;
machine-checked in the smallest case].** With two parties and two distinct roles, R (the bijections)
is invariant under the swap, but no element of R is (`assignments_swap_closed`,
`no_assignment_swap_fixed`).

*Proof.* For the general n-party case: if every assignment in R is injective (no two parties share a
role), then a ∘ π = a with a injective gives π = id. So no non-trivial permutation of parties fixes
any assignment, while R itself can be closed under all permutations (for example, R = all injective
assignments). ∎

**26.ARG1.** The structure is recognisable as **symmetry breaking**. Symmetric games with asymmetric
equilibria (for example, two drivers on a narrow road) are the standard examples **[REF? — recognised,
not checked]**.
- Symmetry can be restored **across time** by rotation: the roles swap at the next occasion.
- It can be restored **ex ante** by lottery: each party is equally likely to receive each role.

Neither restoration is necessary for equal standing in the sense of DEF2. Note also that
`assignments_swap_closed` is close to trivial: composition of permutations. The content of THM4 lies in
the second half, that no assignment is fixed.

## 5. When does exclusive authority become necessary?

**26.DEF3.** i has **exclusive authority on M** over a domain D if i is the sole will-difference-maker
for M on D (09.DEF3).

**26.THM5 (discretion is confined to residual indeterminacy) [general; machine-checked].** For any
fitting rule f, whenever A(P) is a singleton {x}, f(P) = x (`fitting_forced_on_singleton`). So no party
can make a difference between profiles with the same singleton agreement set
(`no_discretion_on_singletons`). Any authority a fitting rule confers is exercised only on profiles
where |A(P)| ≥ 2 (what the parties left open) or where A(P) = ∅ (where fitting imposes nothing).

*(26.THM6(d) refined for infinitely many voters, and the mediator wording corrected: 28.REV4–5.)*

**26.THM6 (conditions for exclusive authority) [general; relative to 17.THM1 and 24.REV2].**
- (a) A deterministic, resolute rule on will profiles cannot be neutral when |X| ≥ 2 (24.REV2).
- (b) The available responses are, exhaustively for rules that take wills as input:
  - (i) give up resoluteness: defer, or return A(P) (anonymous and neutral, THM2(b));
  - (ii) give up neutrality: a default or convention favouring some outcome, still anonymous;
  - (iii) give up determinism: a lottery over A(P), anonymous and neutral in distribution;
  - (iv) give up anonymity: some party's will counts differently.
- (c) Even under (iv), a fitting rule confines that party's discretion to profiles with |A(P)| ≠ 1
  (THM5). Exclusive authority over the **whole** matter is never forced by resoluteness.
- (d) Exclusive authority over a whole domain **is** forced by Arrow's theorem when the task is to
  aggregate complete **rankings** into a social ranking, under unrestricted domain, the Pareto
  condition and independence of irrelevant alternatives, with three or more alternatives and finitely
  many voters **[REF? — Arrow 1951; standard]**. With infinitely many voters, ultrafilter
  "invisible dictators" replace dictators **[REF? — Fishburn 1970; Kirman & Sondermann 1972; being
  verified]**. This matches 24.REV1.

*Proof.* (a) machine-checked. (b) The four conditions are those of (a) together with determinism, and
each listed option drops exactly one. (c) THM5. (d) cited. ∎

**26.ARG2 (why Arrow does not apply here, and when it would).** The framework of 09 aggregates **wills**
(sets) into an **outcome**, not rankings into a ranking. Arrow's hypotheses are therefore not met, and
its dictator does not appear. If a later stage requires the group to form a **joint evaluation**, a
social ranking, from individual evaluations (20's second role), Arrow applies in full. Exclusive
authority, or one of Arrow's escape routes, would then be forced. This is a precise answer to "could the
need for exclusive authority emerge only under particular conditions": **yes, it emerges when a joint
ranking, not merely a joint outcome, is required.**

## 6. Individuals, relations, collectives

**26.THM7 (where each notion lives) [classification].**

| Kind | Notions |
|---|---|
| Property of one party at a moment | capability (available cells), will, evaluation, information (~ᵢ) |
| Relation between parties | influence, authority, responsibility (owed to), testimony (to an audience) |
| Relation between a party and an outcome or proposition | execution, selection, verification |
| Property of the collective | the agreement set, gluing (17), equal standing (DEF2), distributed knowledge (27) |
| Derived monadic summaries (lossy) | "leader", "has authority", "is responsible" |

**26.PHIL2.** In the present structure, every role the user listed is either a relation, or a
monadic property derived from a relation with loss of information. Leadership in the stage-09 sense is
itself a property of a **rule over a domain of profiles**, that is, of the collective arrangement, not
of the party considered alone. This supports the user's hypothesis that leadership is an emergent
responsibility rather than a fundamental property. It does not show leadership to be **only** that: a
primitive asymmetry among parties (08's rejected primitive direction) remains logically possible, and
is simply not needed for anything defined so far.

## 7. Revisions

- **26.REV1 (of 09.DEF4):** "leader" is now *will-determiner*. *Act-determiner* (selection) and
  *facilitator* are separate notions (THM2, PHIL1).
- **26.REV2 (of 10.DEF1):** authority is indexed by matter, interval and condition (THM3).

## 8. Open questions

- **26.OPEN1** *([REV] answered in 87: under T_S, commitment plus an addressee map; under T_N(obl),
  a direction datum.)* Is responsibility derivable without "owed to"? That is, is directedness itself a
  relation of commitment, or a further primitive?
- **26.OPEN2** If the group must form a joint evaluation, which of Arrow's escape routes fit the
  investigation's constraints? Candidates are restricted domains (single-peakedness), cardinal
  information, and giving up IIA.
- **26.OPEN3** Can facilitation by signal (coordination device) achieve every agreeable outcome as a
  correlated choice, without any party having authority? Correlated equilibrium suggests yes for
  outcomes that are self-enforcing. What about the rest?
