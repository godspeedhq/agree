# 77 — One theory of the branching tree (68.OPEN2, 71.OPEN2)

*Stage 77. Date: 2026-12-10. Consolidation of the core, as the user asked after 66 (protect the
core; components should compose). Work by an independent research agent; I scrutinised it before
admitting it. Lean: `TreeBridge.lean` (integration layer).*

## Plain-language summary

The log had formalised branching time twice:
- `Tree` (stage 32): finite trees built up step by step *[REV 83.REV12: finite-**depth**: any number of
  successors is allowed]*;
- `Chains` (stage 71): any partial order, with histories as maximal chains (14.DEF1 as written).

This stage proves the first is a special case of the second. The positions in a finite tree, ordered
by "comes before", form a tree in the general sense. Its histories are exactly the maximal chains.
Choices, independence of agents and the carrying out of plans mean the same thing in both. Stage
32's main theorem (14.THM2) is re-derived from stage 71's general one.

**One condition is needed: no dead ends.** A position with no way forward is a history in the general
sense (14.DEF1), but `Tree` counts nothing through it. This is a small mismatch between `Tree` and
the definition it formalises, found by the bridge. It is harmless where it matters: a well-formed
tree with independence of agents everywhere has no dead ends.

---

**77.DEF1.** Positions `Pos t` (root, or a step to a successor followed by a position in its
subtree), ordered by prefix. `Live t`: every node has a successor. The cell of agent i at position m
for a history H is i's cell of the step H takes after m.

*Free (encoding choices):* positions, the prefix order, the cell function, which takes an arbitrary
default value where H takes no step (never read under `Live`), and trivial cells at leaves.

**77.THM1 (`Pos.isTree`, `Pos.wf`, `wo`) [general, no hypotheses].** Positions form a tree in
14.DEF1's sense (no backward branching, common root). `<` is well-founded, so every history is
well-ordered. ✓L

**77.THM2 (`path_isHistory`, `path_injective`, `exists_path_eq`, `path_bijective`) [general].**
- Every `Tree` history gives a maximal chain, injectively.
- Under `Live`, every maximal chain is one. ✓L

**77.CEX1 (`dead_end`) [model].** A node with no successors has no `Tree` history, but {root} is a
maximal chain. `Live` cannot be dropped. ✓L

**77.THM3 (`nc`, `ia_iff`, `iaAll_iff`) [general, under `Live`].**
- NC holds.
- Chains' IA at a position ⇔ IA at that node of the tree.
- So `IAAll` ⇔ IA at every position. ✓L

**77.THM4 (`realises_iff`, `allRealisable_iff`) [general, under `Live`].** A history realises a
strategy profile in `Tree` iff its chain realises the corresponding profile in `Chains`. So
"every profile realised" means the same in both. ✓L

**77.COR1 (`allRealisable_of_iaAll_via_chains`, `_wf`) [general].** 14.THM2 (IA everywhere ⇒ every
profile realised) follows from 71.THM2, given `Live`, or given well-formedness (which with IA implies
`Live`). ✓L

**77.ARG1 (what this does for the core).**
- The tree of P1a/P2 is now **one** theory. `Tree` is its finite, inductive fragment, and every theorem of 32 and 38 about it is, via the bridge, a theorem about maximal chains. *[REV
  83.REV12: overstated; the bridge covers NC, IA, realisation and 14.THM2. 38's robust realisation is
  not bridged (77.OPEN1).]*
- 68.OPEN2 and 71.OPEN2 are answered.
- **Remaining:**
  - GlobalNoNature ⇔ `NoNature` (which would let 71.THM5 be read on finite trees);
  - 38's robust realisation ⇔ 71's good partial runs.

  Both are left open (77.OPEN1).
- Being definitional, the bridge adds no primitive.

*Standing check.*
- **Immediate:** `commonRoot`, `iaAll_iff_iaAt`, `stratAt_ofFun`, `live_of_wellFormed_iaAll`,
  `path_bijective` (packaging), `_wf`.
- **Real content:** comparability within a chain, `exists_path_eq`, `exists_step_mem`, `ia_iff`,
  `realises_iff`.
- **Hypothesis:** `Live` throughout, except THM1 and the injectivity half of THM2.
- **Universe:** positions live one universe above the tree, which is harmless.

**77.OPEN1.** NoNature ⇔ GlobalNoNature on finite trees; `AllRobust` (38) ⇔ every good run
extends (71).
