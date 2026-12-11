# 28 — Local and collective agreement

*Stage 28. Date: 2026-12-10.*

## Plain-language summary

Stages 17–18 found that overlapping shared wills can fail to combine. For example, "Ann and Ben do the
same; Ben and Cat do the same; Ann and Cat differ" has no solution. Stage 18 connected this to a
database theorem: local agreement guarantees collective agreement exactly when the overlaps contain no
loop.

The user asked us to examine the limits of that theorem before generalising it, to state its original
assumptions, and to check the exact correspondence with our definitions. We have now checked the theorem
against a careful secondary statement (the original paper could not be reached). **The correspondence in
stage 18 was too loose.** The theorem uses a stronger notion than ours on both sides.
- **Its "local" condition:** any two groups' wills allow exactly the same options for their common
  members. This is stronger than "any two can be met together".
- **Its "collective" conclusion:** every option any group accepts can be completed to a full joint
  outcome. This is stronger than "some joint outcome exists".

With the notions made precise, the findings are:

1. **One direction survives, and is machine-checked in its basic step.** If groups' wills match on
   their overlaps and the overlap pattern has no loops, a joint outcome exists. Indeed every locally
   acceptable option can be completed. The basic two-group step needs no finiteness at all, and only a
   one-way match (THM1).
2. **The weaker local condition is not enough, even without loops.** Four people in a line: "Ben
   chooses no", "Ben and Cat choose alike", "Cat chooses yes". Any two of these can be met together;
   all three cannot. There is no loop in the pattern (THM3, machine-checked). So the precise local
   condition matters.
3. **The other direction, for our weaker notion, is now an open question.** Stage 18 claimed: "whenever
   the pattern has a loop, there are matching wills with no joint outcome". The theorem guarantees only
   a *dead option*, one that cannot be completed. It does not guarantee *no joint outcome at all*. The
   triangle shows that no joint outcome at all is possible for three groups in a loop. In general it is
   unproved (CONJ1).
4. **Existing, finding and doing are three different problems.**
   - A joint outcome can *exist* while being hard to *find*. In general, finding one is as hard as
     the hardest scheduling puzzles; for loop-free patterns it is easy.
   - Even when one is found, independent participants may fail to *realise* it. Acting separately is
     safe exactly when the agreeable set is a "rectangle", with each person's options independent of
     the others' (THM5, machine-checked).
   - Otherwise some coordination is needed: a signal, or an order in which people choose. Here
     **direction appears as a means of realising agreement, not as a condition of its existence**.
     This bears on the user's question about leadership.
5. **Collective agreement does not need every pair to be related.** People who share no group need
   have no relationship at all. But wherever relationships exist, collective agreement forces each of
   them to be locally compatible (THM4).

---

## 1. The theorem as it actually is (verification log)

**28.REF1 (Beeri, Fagin, Maier & Yannakakis 1983).** "On the desirability of acyclic database
schemes", *J. ACM* 30(3):479–513 **[REF✓ for citation]**. The original was not reached. The statement
used here is as given in Atserias & Kolaitis, "Structure and complexity of bag consistency" (arXiv
2012.12126), Theorem 3.4 there, attributed to BFMY. It is corroborated by Kolaitis (arXiv 2603.00448)
**[REF✓ via secondary sources]**.

Its terms, for **finite** relations, which are **sets** (not bags):
- *globally consistent:* there is a relation R whose projection onto each Rᵢ's attributes **equals**
  Rᵢ;
- *pairwise consistent:* every two are globally consistent;
- *acyclic:* α-acyclic in later terminology. The labelling is from secondary sources; BFMY's own
  wording is not confirmed.

For a hypergraph H, the following are equivalent:
- (a) H is acyclic;
- (b) H is conformal and chordal;
- (c) H has the running-intersection property;
- (d) H has a join tree;
- (e) every pairwise consistent collection over H is globally consistent.

Further equivalents attributed to BFMY: the GYO (Graham) reduction succeeds; a **full reducer** (a
program of semijoins) exists.

**28.REF2 (other sources checked in this round).**

| Reference | Status | Note |
|---|---|---|
| Bernstein & Goodman, "Power of natural semijoins", *SIAM J. Comput.* 10(4):751–771, 1981 | citation ✓; abstract read | characterises queries with full reducers. The exact "iff" statement is not read in full |
| Yannakakis, "Algorithms for acyclic database schemes", VLDB 1981, 82–94 | citation ✓; content secondary | polynomial evaluation of acyclic joins |
| Broersen, Herzig & Troquard, *J. Logic & Computation* 16(5):559–578, 2006 | **original read** | a **one-way** embedding of ATL into strategic stit (satisfiability preserved). It assumes histories isomorphic to ℕ and determinism. **Corrects 25.THM4**: see REV3 |
| Aumann, *J. Math. Econ.* 1(1):67–96, 1974 | **original read** | the correlation device is a **chance mechanism**, not an agent. "Mediator" and "correlated equilibrium" are not used there (the 1987 *Econometrica* paper speaks of chance "suggesting" actions). **Corrects 26** wording: see REV4 |
| Fishburn, *JET* 2(1):103–106, 1970; Kirman & Sondermann, *JET* 5(2):267–277, 1972 | citations ✓; content secondary (Eastaugh, arXiv 2306.06471) | with **infinitely many** voters, Arrow's conditions **can** be met without a dictator (Fishburn). The decisive coalitions form an ultrafilter, principal iff the rule is dictatorial (K–S). Eastaugh: Fishburn's theorem needs non-principal ultrafilters, so it is non-constructive. **Refines 26.THM6(d)**: see REV5 |
| Halpern & Moses, *JACM* 37(3), 1990 | **original read** | distributed knowledge as intersection of indistinguishability (there "implicit knowledge" earlier). Handbook of Epistemic Logic ch. 1 adds that the "pooling by communication" reading **fails in models that are not bisimulation-contracted**. **Caveat for 27.DEF1**: see REV6 |
| Dietrich & Spiekermann, SEP "Jury Theorems", 2021 | secondary, reliable | Condorcet jury theorem under unconditional independence and competence p > 1/2. Correlation through common causes breaks it (Ladha 1992; Dietrich & Spiekermann, *Mind* 2013). Supports 27.ARG2 |
| Gupta & Mackereth, SEP "Definitions", 2023 | secondary | Padoa's method: two expansions of one interpretation that differ on X. Beth (1953, *Indag. Math.* 15:330–339): implicit definability gives explicit definability in **first-order** logic. The converse of Padoa's method fails for second-order. Our use (25) needs only Padoa's **soundness**, which is elementary and machine-checked (`padoa`) |
| Groenendijk & Stokhof 1984 dissertation | **original read** | "questions as partitions of the set of indices"; the lattice of partitions. Supports 27.PHIL1 |
| Blackwell 1951 (Berkeley Symp., 93–102); "Equivalent comparisons of experiments", *Ann. Math. Statist.* 24(2):265–272, 1953 | citations ✓; content secondary | more informative ⇔ never worse for any decision problem ⇔ garbling. 27's `sufficient_of_finer` is the elementary half, in the partition (deterministic) case |
| van Benthem & Pacuit, *Studia Logica* 99:61–92, 2011 | preprint read | evidence model ⟨W, E, V⟩, with E(w) a family of sets; evidence may be mutually inconsistent; finite models. Supports 27.OPEN2 |

## 2. Definitions

Parties N, outcomes X, joint outcomes X^N. A **relation over S ⊆ N** (a sub-group's shared will, 17) is
represented as a cylinder: a set of joint outcomes that depends only on the coordinates in S (`Cyl`).
Join is intersection; projection onto S is `proj`.

**28.DEF1 (four local and collective notions).** For a family (W_S) over a hypergraph H:
- **(LC) local compatibility:** every two relations have a common joint outcome;
- **(LK) local consistency (BFMY pairwise):** every two give equal projections onto their common
  parties;
- **(GE) global existence (17.DEF3 "gluing"):** ⋂ W_S ≠ ∅;
- **(GK) global consistency (BFMY):** every option of every W_S extends to a member of ⋂ W_S.

Implications:
- GK ⇒ GE, when some W_S is non-empty;
- GK ⇒ LK;
- GE ⇒ LC;
- LK ⇒ LC for non-empty relations: take any member of one relation; by LK its restriction to the
  overlap is matched by a member of the other, and THM1 splices the two.

None of the reverse implications holds in general (THM2, THM3).

## 3. Results

**28.THM1 (the two-relation step) [general; machine-checked].** If W is over S, V is over T, and
proj_{S∩T}(W) ⊆ proj_{S∩T}(V), then every member of W extends to a member of W ∩ V that agrees with it
on S (`extends_of_consistent`).
- Finiteness is **not** needed.
- Only **one** inclusion is needed, for W's options to extend. Both inclusions together give BFMY
  pairwise consistency, and with it the extension of both relations' options.

**28.COR1 (acyclic patterns) [REF✓ via secondary; the step is ours].** For finitely many relations
over an acyclic H, LK ⇒ GK ⇒ GE. *Proof sketch:* order the relations along a join tree and apply
THM1 repeatedly. The running-intersection property makes each new relation's overlap with everything
before it equal to its overlap with its parent. This is the standard argument, not yet machine-checked
(28.OPEN1).

**28.THM2 (cyclic: LK without GE) [model; machine-checked].** The frustrated triangle (17.CEX1): each
relation allows every value for each single party, so LK holds (`triangle_full_projections`), yet ⋂ = ∅
(`triangle_no_joint`).

**28.THM3 (acyclic: LC without GE) [model; machine-checked].** The path 0–1–2–3 with relations "1 =
no", "1 = 2", "2 = yes" over {0,1}, {1,2}, {2,3}. Any two can be met together
(`path_pairwise_compatible`), and the three cannot (`path_no_joint`). So BFMY's hypothesis must be read
as LK. With LC instead, acyclicity is not enough.

**28.THM4 (collective implies local, not conversely) [general; machine-checked].**
- (a) For individual wills, a non-empty collective agreement set implies that every two wills meet
  (`pairwise_of_collective`). The converse fails: the hollow simplex (`hollow_simplex`, 11.COR1).
- (b) For relations on sub-groups, GE ⇒ LC for every pair of **existing** relations. Nothing is
  required of pairs of parties that share no relation.

**28.ARG1 (answer to "can collective agreement exist without every pairwise relationship exhibiting
agreement?").** It depends on what "pairwise relationship" means.
- *Pairs of existing relations:* no. Collective existence forces each pair of them to be compatible
  (THM4b).
- *Pairs of parties:* yes. Two parties with no shared will need have no relationship at all, and the
  collective can still agree (the hypergraph need not be complete).
- *Pairs of individual wills:* every pair meets (THM4a).

## 4. Composition and decomposition

**28.THM5 (uncoordinated realisation succeeds iff the agreeable set is a product) [general;
machine-checked].** Let J be the set of agreeable joint outcomes, and let each party choose any value
it sees in some member of J. Every such combination lies in J iff J is the product of its coordinate
options (`safe_iff_product`). "Do the same" is agreeable but not safe (`same_not_safe`).

This is 12.THM4 (rectangles) and 15.THM2 (non-interference) seen from the side of **realisation**.
The agreeable set factorises exactly when the parties can succeed without coordinating.

**28.DEF2 (lossless decomposition).** A joint will W over N **decomposes losslessly** over H if W =
⋂_{S∈H} proj_S(W). This is a join dependency in database theory **[REF? — standard; not checked]**.

**28.ARG2 (what decomposition preserves and loses).**
- Lossless decomposition preserves the **set** of agreeable outcomes.
- It does not preserve:
  - which group **originated** which part (JO, 22);
  - whether the parts are held as **one** will or as several (JC and DW, 22);
  - the **commitments** binding the parts together (13).
- So agreement "decomposed without losing essential properties" is possible for the extensional
  content, and is never automatic for the relational structure.
- Composition (join) is associative and commutative on the extensional content. Whether composed
  agreements form a **joint** agreement is J3′/J6 again (16), not a matter of the join.

## 5. Existing, finding, realising

**28.THM6 (three problems) [classification; with recognised results].**
- **Existence:** GE.
- **Discovery:** computing a member of ⋂ W_S, or deciding GE.
  - In general this is a constraint-satisfaction problem, NP-complete. For example, graph
    3-colouring is binary "differ" relations on a cyclic pattern **[REF? — standard]**.
  - For acyclic patterns it is polynomial (Yannakakis 1981, secondary).
  - Local discovery, by passing semijoins between neighbouring groups, removes every dead option
    iff the pattern is acyclic (full reducer; BFMY list, secondary).
- **Realisation:** the parties actually acting so as to land in ⋂ W_S.
  - Without coordination, success is guaranteed iff ⋂ W_S is a product (THM5).
  - Otherwise some coordination is needed: a public signal (a chance device, as in Aumann 1974;
    26.THM2), or an **order of choosing**. For acyclic patterns, choosing along a join tree, each group
    seeing its parent's choice, realises a member of ⋂ under GK (by THM1 applied step by step;
    informal argument).

**28.PHIL1 (direction as a means of realisation).** THM6 gives a precise sense in which an asymmetry
of order, someone choosing first, can be **needed** without being a condition of the agreement's
**existence**. It is needed for realisation without coordination signals when the agreeable set is not
a product. This matches the user's suggestion that leadership may be an emergent responsibility arising
under particular conditions. It also shows that a lottery or public signal can do the same job, so the
order is not the only option.

## 6. Limits of the database results

**28.ARG3.**
- (i) **Finiteness.** BFMY assume finite relations. Their acyclic direction rests on the two-relation
  step, which needs none (THM1), and finitely many relations. With **infinitely many** relations
  (infinitely many groups), the step-by-step argument needs a limit, and compactness can fail over
  infinite outcome sets. Status: open (28.OPEN2).
- (ii) **Sets vs bags.** Our wills are sets, so BFMY applies. Multiplicities (degrees of acceptance)
  would need the bag theory of Atserias & Kolaitis, where the picture changes.
- (iii) **Projections must be exact.** LK is a strong requirement: each group's will must contain no
  option that its neighbours' wills exclude on the overlap. In agreement terms, no group may hold an
  option that a neighbouring group rules out. Our earlier notion GE does not demand this.

## 7. Revisions

- **28.REV1 (of 18.THM1):** the correspondence was stated loosely.
  - Correct reading: under BFMY's definitions, LK ⇒ GK for every family over H iff H is acyclic.
  - For our notions: LK ⇒ GE over acyclic H (COR1). LK ⇏ GE over the triangle (THM2). LC ⇏ GE even
    over a path (THM3).
  - "LK ⇒ GE over every family iff H acyclic" is **not** established in the "only if" direction.
    That is CONJ1.
- **28.REV2 (of 17.DEF3):** "gluing" is GE. The stronger GK is now named separately.
- **28.REV3 (of 25.THM4):** Broersen, Herzig & Troquard give a one-way embedding of ATL into stit,
  under determinism and ℕ-like histories, not inter-translatability. The representational point of
  25.THM4 (labels carry act types) does not depend on it, but the literature support is weaker than
  stated.
- **28.REV4 (of 26 summary, 26.DEF1, 26.ARG on mediators):** Aumann's 1974 correlation device is a
  chance mechanism. "Mediator" is later terminology (not checked). The claim that a selecting device
  need have no preferences is supported. The attribution of the word is not.
- **28.REV5 (of 26.THM6(d)):** with infinitely many voters, Arrow's conditions are satisfiable without a
  dictator (Fishburn 1970), through non-principal ultrafilters (non-constructive, Eastaugh). The
  "invisible dictator" phrase (Kirman & Sondermann) refers to the ultrafilter of decisive coalitions,
  not to a party. Exclusive authority of a single party is therefore **not** forced by Arrow's
  conditions with infinitely many voters. This parallels 24.REV1.
- **28.REV6 (of 27.DEF1, distributed knowledge):** "what G would know by sharing everything" is an
  intuitive gloss that can fail in models that are not bisimulation-contracted. The definition (the
  intersection of indistinguishability) stands.

## 8. Open questions

- *(**Proved in 41.THM0**; gadgets machine-checked. The K4^(3) case needs values mod 3.)* **28.CONJ1** For every cyclic (non-α-acyclic) H, there is a locally consistent (LK) family over H with
  ⋂ W_S = ∅. *Status: conjecture.*
  - **Proved for graph cycles of every length k ≥ 3 (28.THM2′, informal proof):** binary choices;
    "equal" on k − 1 edges and "differ" on one. Each relation allows every value for each single
    party, so LK holds. Going round the cycle, the values would have to change parity an odd number of
    times and still return to the start, which is impossible, so ⋂ = ∅. The triangle is the case
    k = 3, and is machine-checked.
  - **A failed attempt, recorded:** the same parity trick does not work for the hypergraph of all
    three-element subsets of four parties, which is cyclic because it is not conformal. Each party
    lies in three relations, an odd number, so summing the parity constraints yields no
    contradiction. A different construction, perhaps over a larger outcome set, would be needed.
- **28.OPEN1** Formalise COR1 (join trees) in Lean. Mathlib has no hypergraph acyclicity; a
  definition would be needed and documented.
- *(Answered for infinite paths in 50.THM1; argued for join trees, 50.COR1.)* **28.OPEN2** With infinitely many groups (24.REV1 again), does LK over an acyclic pattern still
  give GE?

*[REV 95.THM3: ARG3(ii) conflated degrees (ordinal, min) with bags (multiplicities); cuts commute with
min-join and max-projection, so BFMY applies degree by degree; only bags are a different structure.]*
