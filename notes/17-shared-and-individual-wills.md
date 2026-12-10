# 17 — Shared and individual wills together; membership; overlapping wholes

*Stage 17. Date: 2026-12-10.*

## Plain-language summary

Stage 12 found that a purely shared will cannot express disagreement. A theory that wants both unity
and disagreement must have **both** a shared will and individual wills. This stage asks how the two can
relate, who may join or leave, and what happens with several overlapping shared wills. It also settles
a loose end from stage 10.

1. **Four ways a shared will W and individual wills can relate.**
   - **Frame:** each individual will stays inside the shared will. Individuals may differ within it,
     never outside it.
   - **Choice:** the shared will stays inside every individual will. It is a joint pick from what
     everyone accepts.
   - **Both at once:** every individual will *is* the shared will.
   - **Free:** individuals may dissent.

   Only the last allows dissent. The shared will does real work in the first two, either as an outer
   frame or as an inner selection.

2. **A dilemma whenever dissent is possible.** If a member can dissent from the shared will, then
   either that member can end its own participation alone (a veto on the unity), or it can be held to
   a will it rejects. There is no third option. Neither horn arises only where dissent is impossible.

3. **Overlapping shared wills can be locally consistent but globally impossible.** *Example:*
   - Ann and Ben share the will "we do the same";
   - Ben and Cat share the will "we do the same";
   - Cat and Ann share the will "we do differently".

   Each pair's will is fine, and any two of the three wills are compatible, yet no outcome satisfies
   all three. This is a genuinely many-party phenomenon. It cannot arise with one will per person,
   because it is about a person taking part in several wholes. A participant can also be caught
   between two shared wills that pull it different ways ("divided loyalty").

4. **Breaking ties is not a problem of plurality.** Stage 10 found that treating everyone and
   everything alike rules out always deciding. With wills as sets, that is true **even for one
   agent**. An agent equally content with two options cannot pick one without favouring it: this is
   the old puzzle of Buridan's ass. So the need for a tie-breaker, which a leader can supply, does not
   come from there being many parties at all.

---

## 1. The tie-breaking theorem for wills (10.OPEN1)

*(17.THM1 strengthened: neutrality and resoluteness suffice, for any number of parties including none; machine-checked as `no_neutral_resolute`: 24.REV2.)*

**17.THM1 (no anonymous, neutral, fitting, resolute rule on will profiles) [general].** For any number
of parties n ≥ 1 and any outcome set X with |X| ≥ 2, no rule on will profiles is anonymous, neutral,
fitting and resolute.
*Proof.* Take the profile in which every Lᵢ = X. Every permutation σ of X maps this profile to itself.
Neutrality gives f(P) = σ f(P) for every σ, so f(P) is fixed by every permutation of X. But a
transposition moving f(P) exists when |X| ≥ 2. ∎

**Contrast with rankings.** For strict rankings, Moulin's condition (10.THM8) allows such rules for some
n and m (e.g. majority for n = 3, m = 2). The difference is that will sets permit **full indifference**,
which strict rankings exclude. So the impossibility is driven by indifference, not by the number of
parties.

**17.COR1 (Buridan) [general].** The case n = 1: a single agent whose will admits two options equally
cannot neutrally and resolutely pick one. The traditional name is "Buridan's ass" (**[REF?]** for the
attribution history). Leadership cannot be what solves this, since there is no one else to lead. A
single agent solves it as a group does: by convention (a private order), chance, default, or giving up
resoluteness.

**17.REV1 (of 10.REV3 and 09 §9 point 4).** The need to break ties is **not** a consequence of
plurality. Leadership is one tie-breaker among several, and it is available only when there are at
least two parties. Its necessity in 09 was an artefact of demanding resoluteness (10.REV3). Its
connection with plurality was also an artefact: the problem exists already for one.

---

## 2. The mixed model (12.OPEN1)

**17.DEF1.** On a matter, outcomes are joint (X), there is a shared will W ⊆ X, and there are individual
wills Lᵢ ⊆ X, which may have joint content. Possible standing relations:
- **(M1) frame:** Lᵢ ⊆ W for all i, at every moment;
- **(M2) choice:** W ⊆ Lᵢ for all i, at every moment;
- **(M1 ∧ M2) identity:** Lᵢ = W for all i;
- **(M3) free:** no standing relation.

i **dissents** from W at m if W ⊄ Lᵢ (partial dissent) or W ∩ Lᵢ = ∅ (total dissent).

**17.THM2 (what each relation allows) [general].**
- (a) Dissent is impossible under M2, and therefore under M1 ∧ M2. Under M1, partial dissent is
  possible (Lᵢ ⊊ W); total dissent is impossible when Lᵢ ≠ ∅.
- (b) Under M1, ⋂Lᵢ ⊆ W: the shared will is an **outer frame**. It is non-redundant iff ⋂Lᵢ ⊊ W can
  occur. Within the frame, individuals remain difference-makers (09.DEF3).
- (c) Under M2, W ⊆ A(P): the shared will is an **inner selection** from the agreement set. It is
  non-redundant iff W ⊊ A(P) can occur. It then answers 09's selection problem jointly. But the
  trilemma (THM1) reappears in how W is formed.
- (d) Under M1 ∧ M2, every Lᵢ = W. This is necessary coincidence (12.DEF1(c)). By 12.THM2 it differs
  from F-I only through the three switches: interventions, role restriction and change rules.

*Proof:* by the definitions. ∎

**17.PHIL1.** M1 is structurally the 04/10 authority relation with the **group's** will as the reference:
Auth(W, i) for every i (10.DEF1). So "deference to the shared will" is authority without a leader: the
reference point is not any party. This is a fourth relation to set beside the leader case (04), joint
agreement (09) and the shared will (12). It is anonymous if W's formation is.

---

## 3. Membership (13.OPEN2)

**17.DEF2.** A shared will has a **membership** (who participates), with rules for **entry** (by the
entrant alone, by the members jointly, or by invitation of some members) and **exit** (by the leaver
alone, or jointly).

**17.THM3 (the dissent dilemma) [general].** In any mixed model in which a member i can dissent (M3, or
partial dissent under M1), consider a state in which i dissents. Exactly one holds:
- (a) i can end its participation by its own act: a **unilateral veto** over its membership in the
  unity; or
- (b) i cannot, and is **held to** a shared will it dissents from.

*Proof:* the exit rule either permits i's unilateral exit at that state or does not. ∎

**17.COR2.**
- Unilateral exit relocates F-I's fragility (11.THM9: every party is a veto player) from the will level
  to the **membership** level. Joint exit removes the veto but produces (b).
- Under M2 or M1 ∧ M2, dissent never arises, and neither horn applies.

**17.ARG1 (synthesis, structural only).** Combining 15.ARG2 (necessity can be in the will while acts
stay free) with THM3:
- a configuration in which **(i)** the unity cannot be broken unilaterally at the level of will,
  **(ii)** no participant is held to a will it rejects, and **(iii)** acts remain free (IA), exists;
- it requires **dissent to be impossible** (M2 or M1 ∧ M2), with necessity located in the will;
- under M1 ∧ M2 this is the common-source shared will of 12.COR2.

Its costs:
- individual wills cannot differ from W, so no individual is a difference-maker in will (12.COR1);
- distinction among participants lies only in **roles** (projections or conditional expressions, 12 §4)
  and in **acts**;
- breach is possible only in act (12.THM9(c)).

This is recorded because it is the configuration the investigation's own theorems single out when
(i)–(iii) are required together. It is **not** offered as a description of the source material, and
requiring (i)–(iii) is a choice. The alternatives, recorded alongside it, are the F-I configurations
with covenant (freedom to dissent, unity by commitment) and the configurations under (a) or (b) of
THM3.

---

## 4. Overlapping shared wills (12.OPEN3)

*(17.DEF3 "glue" is global existence (GE); the stronger global consistency (GK) is separate: 28.REV2.)*

**17.DEF3.** For sub-groups S ⊆ N, let W_S be a shared will of S, over the joint acts of S's members. A
family (W_S) **glues** if some global joint outcome x has its restriction to S in W_S for every S.

**17.CEX1 (the frustrated triangle) [general].** Members A, B, C each choose 0 or 1.
- W_AB = {x_A = x_B};
- W_BC = {x_B = x_C};
- W_CA = {x_C ≠ x_A}.

Each is non-empty. Any two are jointly satisfiable: for example, W_AB and W_BC by all-equal, and W_AB
and W_CA by x_A = x_B ≠ x_C. But no x satisfies all three, since equality around the cycle contradicts
inequality. ✔

**17.THM4 (local consistency does not imply global) [general].** For any cycle of length k ≥ 3 there are
shared wills on its edges, every k − 1 of which are jointly satisfiable, whose whole family does not
glue.
*Proof:* "equal" on k − 1 edges and "different" on the remaining edge, with binary choices. Dropping any
one edge makes the rest satisfiable. ∎

**17.PHIL2.** This is the shared-will analogue of 11.THM4, but it is a different phenomenon. There, the
individual wills had no common point. Here, every participant takes part in **several** wholes, and the
wholes cannot be combined. In constraint satisfaction this is the gap between local and global
consistency. In mathematics more broadly it resembles the failure of locally compatible data to glue
(a known theme in sheaf-theoretic treatments of contextuality, e.g. Abramsky & Brandenburger 2011
**[REF?]**). Like 11.PHIL2, it first appears at three participants and recurs for every larger cycle.
So three is the first size, not a privileged one.

**17.DEF4 (divided loyalty).** A participant i is **divided** if it takes part in W_S and W_T whose
conditional expressions for i (12.DEF5) give disjoint sets of acts for i, for some acts of the others.

**17.THM5 [general].** With one individual will per participant, divided loyalty cannot arise (one will
gives one set of acts). With overlapping shared wills, it can. *Proof:* CEX1: given x_A = 0, W_AB
requires x_B = 0; given x_C = 1, W_BC requires x_B = 1. ∎

So the shared-first foundation acquires a consistency obligation that the individual-first foundation
does not have: **overlapping wholes must glue**.

## 5. Revisions

- **17.REV1**: tie-breaking is independent of plurality (THM1, COR1); answers 10.OPEN1.
- **17.REV2 (of 12.OPEN1, 13.OPEN2, 12.OPEN3)**: answered in part (§2–4).

## 6. Open questions

- **17.OPEN1** Under M2 (W as a joint selection), how is W formed, given THM1? By convention, default
  or chance (anonymous), or by one party (leadership)? Or is W's formation itself a further shared will
  (regress)?
- *(17.OPEN2 answered in 18.THM1: iff the overlap pattern is acyclic.)*
- **17.OPEN2** Is there a characterisation of families of shared wills that always glue (for example,
  when the overlap pattern has no cycles), analogous to Helly for individual wills (11.THM5)?
- *(17.OPEN3 answered in 21.REV1.)*
- **17.OPEN3** In 17.ARG1, does the impossibility of dissent conflict with J6⁺ (16.THM2) or with the
  "freedom to do otherwise" of 15.ARG2(i)? Freedom in act is kept; freedom in will is not. Is freedom in
  will a separate dimension that the theory must represent?
