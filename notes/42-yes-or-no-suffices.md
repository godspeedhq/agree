# 42 — Yes-or-no wills suffice

*Stage 42. Date: 2026-12-10.*

## Plain-language summary

Stage 41 showed that whenever groups overlap in a pattern that is not tree-like, some wills agree
group by group yet admit no joint outcome. For four people, each group of three, its gadget needed
**three** possible values per person. It left open whether simple yes-or-no choices are always enough
(41.OPEN1).

**They are.** Each group of all-but-one wills **"exactly one of us says yes"**.
- **Any two groups agree on their common members.** Each allows "at most one yes" among them, since
  a missing member can make up the count.
- **No joint outcome.** If nobody says yes, every group has none. If somebody says yes, the group
  without that person needs its own single yes-sayer. Then some third person's group contains both
  yes-sayers.

A computer search first found this. It checked every yes-or-no family for four people: 1,893,897 are
locally consistent, and 720 of them have no joint outcome. The proof below covers every size. It is
machine-checked.

*Example:* four friends, and each three of them agree that "exactly one of us brings the cake". Any
two of the three-person groups share two friends, and both say about those two: "not both". Yet
whoever brings the cake, some three-person group has none or two.

So the failure of local-to-collective agreement in non-tree-like patterns needs only the poorest
possible kind of choice. It is not an artefact of rich option sets.

---

## 1. Result

**42.THM1 (binary clique gadget) [general; machine-checked, `Cyclic.lean`].** Let C be a finite set
of parties with |C| ≥ 3 and values in {yes, no}. For v ∈ C, the group C ∖ {v} wills
"exactly one yes".
- (a) `oneWill_proj`: projected onto a set S that misses some member u of C ∖ {v}, this will is
  "at most one yes among (C ∖ {v}) ∩ S". *Proof:* u says yes exactly when no one in S does.
- (a′) `oneWill_locally_consistent`: for v ≠ w, both projections onto C ∖ {v, w} are "at most one
  yes there". They are equal.
- (b) `oneWill_no_joint`: no joint outcome satisfies all the wills (argument in the summary). ✓L

**42.COR1 (`k43_binary_no_joint`).** The four-party case of 28's failed attempt, with two values. ✓L

**42.THM2 (41.THM0 with binary wills) [theorem; gadgets ✓L, embedding argued].** For every cyclic H,
a locally consistent family of **binary** wills over H with no joint outcome exists.
*Proof (repaired in 47.THM3):* 41's embedding, with 42.THM1 for a clique gap in place of the sum
gadget, and 41.THM2 over ℤ/2 for a chordless cycle. **But** for a clique gap, the hyperedges that
carry no equation must not will "anything". They must will "at most one yes among my members in C".
With "anything", local consistency fails for |C| ≥ 4 (47.CEX1). ∎

## 2. Remarks

**42.ARG1 (why parity failed and this works).** 28's attempt and 41's sum gadget used **linear**
constraints. Summing them is a counting argument, and modulo 2 it fails when each party is counted an
odd number of times. "Exactly one" is not linear over ℤ/2. Its impossibility is a pigeonhole
argument, not a parity one. That is why the poorer value set works with the non-linear will.

**42.ARG2 (connection with the frustrated triangle).** For three parties, "exactly one of us two"
over each pair is "we differ" (the triangle of 17.CEX1 with all three relations "differ"). So 42.THM1
generalises the odd cycle of disagreements to any clique gap.

**42.ARG3 (what it means).** "Exactly one of us" is a common shape of real wills: who brings the cake,
who speaks for the group, who takes the night shift. Overlapping groups that each settle "exactly one
of us" can be pairwise consistent and jointly impossible. This can happen whenever the groups form a
clique gap, the other groups willing "at most one of us" (47.THM3).

## 3. Revisions

- **42.REV1 (of 41.OPEN1, 41.ARG2):** answered. Binary wills always suffice. 41.ARG2's suggestion
  that the number of options might matter is withdrawn: it matters only for **linear** gadgets.

## 4. Open questions

- **42.OPEN1** 41.OPEN2 (formalising the embedding and BFMY's equivalence) remains.
