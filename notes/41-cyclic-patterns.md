# 41 — Every cyclic pattern can be locally consistent with no joint outcome

*Stage 41. Date: 2026-12-10.*

## Plain-language summary

Stage 28 studied groups whose wills overlap. Picture several committees with overlapping members,
each with its own will about what its members do.
- **Local consistency:** any two committees allow exactly the same options for the people they share.
- **Collective agreement:** some joint outcome is acceptable to every committee.

Stage 28 showed that when the overlap pattern is **acyclic** (tree-like), local consistency always
gives collective agreement. Its conjecture 28.CONJ1 was the converse: for **every** pattern that is
not tree-like, some locally consistent wills have **no** joint outcome at all.
- Proved for simple rings of committees.
- Open in general, after a failed attempt on "every three out of four people form a committee".

**This stage proves it.** The proof rests on a known characterisation, imported: a pattern fails to
be tree-like exactly when it has either
- (i) a **ring** of four or more people with no shortcuts (each committee sees at most two
  neighbours on the ring); or
- (ii) a **clique gap**: a set of people, every two of whom share a committee, while no committee
  contains them all.

For each case there is a gadget:
- **Ring:** each neighbouring pair wills "our values differ by this much". The amounts add up to
  something nonzero round the ring, which is impossible to satisfy all the way round.
- **Clique gap (k people):** each group of k − 1 of them wills "our values add up to this", counting
  modulo k − 1. Adding all these equations makes every person count k − 1 times, which is zero
  modulo k − 1. Yet the targets add up to something nonzero.

Both gadgets are machine-checked in general. The failed attempt in 28 used "modulo 2" for four
people; the gadget needs "modulo 3" there. That is why parity could not work: with four people each
person is counted three times, and 3 is not zero modulo 2.

*Example (the failed case):* four people, values 0, 1, 2.
- Committee {2, 3, 4} wills "sum ≡ 1 (mod 3)".
- The other three committees of three will "sum ≡ 0".

Any two committees share two people, and each will allows any values for any two of its members, so
the committees are locally consistent. But adding the four equations gives 3 × (everyone's total) ≡ 1
(mod 3), and the left side is always 0.

---

## 1. Statement

**41.THM0 (28.CONJ1 proved)** *([REV] 61: embedding machine-checked; 61.REV1 adds the ≥ 2-member
hypothesis and other omissions)* **[theorem; gadgets machine-checked (`Cyclic.lean`); embedding argued
below; one imported equivalence].** Let H be a hypergraph (a finite set of parties, with groups as
hyperedges) in which every party lies in some group. If H is not α-acyclic, there is a family of
finite, non-empty group wills over H that is **locally consistent** (28.DEF1 LK: any two have equal
projections on their common parties) and has **no joint outcome** (⋂ = ∅).

**Imported (28.REF1, via secondary sources):** BFMY: H is α-acyclic ⇔ H is conformal and chordal.
- *Conformal:* every clique of the primal graph lies in some hyperedge.
- *Chordal:* every cycle of length ≥ 4 in the primal graph has a chord.

So a cyclic H has (i) a chordless cycle of length ≥ 4, or (ii) a primal clique in no hyperedge.

## 2. The gadgets (machine-checked)

**41.THM1 (clique gadget).** Parties C, with |C| = k, values in ℤ/(k − 1). For each v ∈ C, the group
C ∖ {v} wills Σ_{u ≠ v} t_u = b_v.
- (a) `clique_locally_consistent`: for v ≠ w, the two wills project onto their common parties
  C ∖ {v, w} as everything. Each common set misses a variable of each equation, which can absorb any
  values. So the projections are equal.
- (b) `clique_no_joint`: if Σ_v b_v ≠ 0, no outcome satisfies every will. Summing the equations gives
  (k − 1)·Σ_u t_u = Σ_v b_v, and the left side is 0 in ℤ/(k − 1).
- `k43_no_joint`: the case k = 4 (values mod 3), where 28's parity attempt failed. ✓L

**41.THM2 (cycle gadget).** Parties ℤ/k (k ≥ 3), values in any additive group. The pair {i, i + 1}
wills t_{i+1} = t_i + d_i.
- (a) `cycle_locally_consistent`: for k ≥ 3, two different pairs share at most one party, and each
  pair's will projects onto that party as everything.
- (b) `cycle_no_joint`: if Σ d_i ≠ 0, no outcome satisfies every will. The differences telescope to
  zero round the cycle. ✓L

## 3. Embedding a gadget into H (argued)

**Case (ii), a clique gap.** Choose a primal clique C contained in no hyperedge, minimal under
inclusion.
- Every pair of parties lies in a hyperedge (primal edges), so |C| ≥ 3.
- By minimality, each C ∖ {v} is a clique contained in some hyperedge.
- A hyperedge e contains C ∖ {v} for **at most one** v; otherwise it would contain C.

Assign to e the will "Σ_{u ∈ C∖{v}} t_u = b_v" if e ⊇ C ∖ {v}, and "anything" if e contains no such set.

*Local consistency.* Take hyperedges e and f, with common parties S.
- **Same v:** both carry the same equation. Either S contains its variables (equal projections) or
  it misses one (both are everything).
- **Different v and w:** S ∩ C ⊆ C ∖ {v, w}. Each equation has a variable outside S, so both
  projections are everything.
- **f carries "anything":** if S contained all of e's variables C ∖ {v}, then f ⊇ C ∖ {v}, and f
  would carry an equation, a contradiction. So e's projection onto S is everything, as is f's.

*No joint outcome:* every v has a hyperedge containing C ∖ {v}, so a joint outcome would satisfy all
of THM1's equations. Impossible by THM1(b).

**Case (i), a chordless cycle** v₀, …, v_{k−1} (k ≥ 4) in the primal graph.
- A hyperedge containing two non-consecutive cycle vertices would make them adjacent: a chord. So
  every hyperedge meets the cycle in at most one vertex, or in one consecutive pair.
- Each consecutive pair lies in some hyperedge.
- Assign "t_{i+1} = t_i + d_i" to every hyperedge meeting the cycle in {v_i, v_{i+1}}, and "anything"
  to the rest, with values in ℤ/2 and d = (1, 0, …, 0).

*Local consistency:* the same three-case argument, using THM2(a). *No joint outcome:* THM2(b).

All wills are finite and non-empty, as BFMY assume. ∎

**41.COR1 (BFMY's converse, strengthened).** For every hypergraph H:

  LK ⇒ (a joint outcome exists) for **every** family over H  ⇔  H is α-acyclic.

- (⇐) is 28.COR1. (⇒) is 41.THM0.
- This is stronger than BFMY's own "only if" direction. BFMY ask only that some family fail
  **global consistency** (some option does not extend). Here the family has **no** joint outcome at
  all.

## 4. What it means

**41.ARG1.** The shape of the overlaps decides whether local agreement can be trusted to add up.
- **Tree-like pattern:** every committee-by-committee check that passes guarantees an outcome everyone
  accepts (28.COR1).
- **Any other pattern:** there are wills that pass every committee-by-committee check and still admit
  no outcome at all.

This is the n-party version of 00.CEX1 (pairwise ≠ collective), now exact. **Collective agreement is
a property of the whole pattern; no local test can certify it unless the pattern is a tree.**

*(**[REV] 42.REV1.** Binary wills always suffice, using the non-linear will "exactly one of us".)*

**41.ARG2 (the modulus).** The clique gadget needs values modulo k − 1. With two values (yes or no),
the case k − 1 even (for example k = 3) works by parity. Case k = 4 does not, which is where 28's
attempt failed. Whether **binary** wills always suffice for every cyclic pattern is a separate
question (41.OPEN1). It is a question about how many options a matter needs before such failures
become possible.

## 5. Audit

- **Imported:** BFMY's (a) ⇔ (b), via secondary sources (28.REF1). The embedding argument is
  informal, but finite and elementary. The gadgets are machine-checked.
- **Hypotheses:** every party lies in some group (else trivial isolated parties); finitely many
  parties (for minimal cliques). Infinite patterns are 28.OPEN2.
- **Failed attempt, now explained:** 28's parity construction on K₄⁽³⁾ fails because the count
  k − 1 = 3 is invertible mod 2.

## 6. Revisions

- **41.REV1 (of 28.CONJ1):** proved (THM0), with gadgets machine-checked.
- **41.REV2 (of 28.REV1):** "LK ⇒ GE over every family iff H acyclic" now holds in both directions
  (COR1).

## 7. Open questions

- *(Answered in 42: always.)* **41.OPEN1** For which cyclic H do **binary** wills suffice? (Cycles: always. Clique gaps of odd
  size: yes, by parity. K₄⁽³⁾ with binary values: unknown.)
- **41.OPEN2** Formalise the embedding (hypergraphs, primal graph, conformal, chordal) and BFMY's
  equivalence in Lean (28.OPEN1).
