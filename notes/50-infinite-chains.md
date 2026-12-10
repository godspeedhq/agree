# 50 — Infinite chains: local agreement and plans still add up

*Stage 50. Date: 2026-12-10.*

## Plain-language summary

Most of the log's results assume finitely many parties, groups or steps. Two open questions asked what
happens with infinitely many:
- **28.OPEN2:** with infinitely many overlapping groups in a tree-like pattern, does agreement group
  by group still add up to an outcome everyone accepts?
- **14.OPEN1:** with histories that go on forever, if at every moment the agents' choices are
  independent, is every combination of plans still carried out?

**Both answers are yes**, for the infinite chains (sequences that go on step by step without end)
treated here. The tool is the same in both: make one choice, then the next, then the next, forever.
Mathematicians call this "dependent choice", a weak form of the axiom of choice. Both are
machine-checked.

*Example (groups):* an endless queue of people where each neighbouring pair agrees on how the two of
them will stand. If whatever a pair allows the second person, the next pair also allows that
person, then everyone in the queue can be placed, all pairs satisfied.

*Example (histories):* a game that never ends, where at each turn every player's move is free of the
others' (any combination of moves is possible). Then any combination of strategies is played out
over the infinite game.

What this does **not** settle: histories with "limit moments", points that come after infinitely many
steps (as in 14's general order-theoretic trees). Those remain open (32.OPEN3).

---

## 1. Results (`Infinite.lean`)

**50.THM1 (`path_glues`) [general; dependent choice].** Parties 0, 1, 2, …; the group {n, n + 1}
wills a set Wₙ of pairs.
- *Assumption:* for each n, every pair in Wₙ has its second member's value continued by some pair in
  Wₙ₊₁. This is one inclusion of 28.DEF1's LK.
- *Conclusion:* every pair in W₀ extends to an infinite outcome t with (tₙ, tₙ₊₁) ∈ Wₙ for all n.

No finiteness of outcomes is needed. ✓L

**50.COR1 (28.OPEN2 for acyclic patterns with a join tree) [argued].** For any join tree, finite or
infinite, root it and extend from the root outwards one group at a time, as in THM1. Each child is
extended independently of its siblings, so the general case needs choice for each node (the full
axiom of choice for trees that branch infinitely; dependent choice along each branch). The path is
the machine-checked case.

**50.THM2 [general; machine-checked].** A branching structure: moments, the successors of each moment,
each agent's cell of each successor, and the next moment. It need not be finite, or even a tree.
Strategies pick a cell for each agent at each moment. A profile is *realised* from m by an infinite
history starting at m that follows every agent's strategy at every step.
- (a) `realised_of_ia`: IA at every moment ⇒ every profile is realised from every moment.
- (b) `ia_of_realised`: every profile realised from m ⇒ IA at m (given non-empty cell sets). ✓L

So the analogue of 32's finite-tree characterisation holds for infinite discrete histories: every
profile realised from every moment ⇔ IA at every moment. *(56.REV1: viability and robust realisation
are not defined in `Infinite.lean`, so 32's theorems do not literally carry over. Cells need not
separate successors, so nature is **allowed**. IA everywhere also gives robust realisation along any
successor consistent with the profile, argued.)*

## 2. Remarks

**50.ARG1 (where choice enters).** Both proofs choose infinitely often, each choice depending on the
last. Lean's `Classical.choice` supplies this. That is visible in the axiom report: `path_glues` and
`realised_of_ia` use `Classical.choice` and nothing else. In set theory without choice, dependent
choice is exactly the principle needed. So the infinite results rest on a stated, standard principle,
not on anything about agreement.

**50.ARG2 (limits).**
- 14.OPEN1 is answered for **ω-histories** (each history is an endless sequence of steps).
- It is not answered for histories with limit moments, where "the moment after all these steps"
  exists and could fail to be reached. That case is 32.OPEN3.
- 38.OPEN1 (robust realisation with nature): argued yes (56.REV1). Since IA holds at every moment,
  every successor consistent with the profile leads to a moment where a consistent successor exists
  again. Not machine-checked.
- *Choice (56.REV1):* `realised_of_ia` picks a successor at every moment at once, which is full
  choice in strength. "Dependent choice suffices" is argued, not shown. For countably branching
  trees, countable choice suffices in 50.COR1, not full AC.

## 3. Revisions

- **50.REV1 (of 28.OPEN2):** answered for infinite paths (THM1, machine-checked) and argued for join
  trees (COR1).
- **50.REV2 (of 14.OPEN1):** answered for ω-histories without nature (THM2). Limit moments remain
  open.

## 4. Open questions

- **50.OPEN1** 38.OPEN1 with nature: is robust realisation along ω-histories still equivalent to IA
  at every moment?
