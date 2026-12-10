# 61 — The cyclic-pattern embedding, built (47.OPEN1)

*Stage 61. Date: 2026-12-10. User's plan, step 4. Done by a research agent; reconciled and checked
here.*

## Plain-language summary

Stage 41 showed that when groups overlap in a "cyclic" pattern, everyone can agree within every
group and still have no outcome acceptable to all. Two small patterns were machine-checked: a triangle
of groups, and a ring. The step that **plants** these small patterns inside any larger cyclic arrangement
was argued in words. That step is now machine-checked, with yes/no choices only.

**So the "only if" direction is now proved in Lean, modulo one imported fact.** Lean has no
definition of α-acyclicity; the imported fact is stated for finite hypergraphs (64.REV4). For any arrangement of
overlapping groups that is not tree-like, there are yes/no wills that pass every local check and admit
no common outcome. The imported fact is the classical theorem (Beeri, Fagin, Maier and Yannakakis)
that every non-tree-like arrangement contains a chordless cycle or a clique gap.

The checking found three omissions in the wording of stage 41. None is a mathematical error.

---

**61.THM1 (`Embedding.embedding`) [general].** Let H be a hypergraph, with any vertex and hyperedge
index types and no finiteness assumed. Suppose H has either:
- (i) a chordless cycle of length ≥ 4 in its primal graph; or
- (ii) a primal clique, with at least two members, contained in no hyperedge.

Then there is a family of **yes/no** wills, one non-empty cylinder per hyperedge, that is locally
consistent (any two wills have equal projections onto their common parties) and has **no joint
outcome**. ✓L

Components, each ✓L:
- **the generic embedding** (`embed_locally_consistent`, `embed_noJoint`, `embed_isFamily`): one
  lemma covers 41's cycle case, 41's sum case and 47.THM3's binary case. They differ only in the
  reference projection Q;
- **`cycle_embedding`**: case (i), with values ZMod 2;
- **`clique_embedding_sum`**: case (ii), 41's sum gadget;
- **`clique_embedding_binary`**: case (ii), 47.THM3's "exactly one yes" with "at most one yes" on
  other groups;
- **`exists_minimalGap`**: a clique gap contains a minimal one;
- **`transport`**: wills relabel along any bijection of values, so ZMod 2 becomes Bool.

**61.REV1 (of 41 §3, 41.COR1, 47.THM3; omissions, not errors).**
1. **Hidden hypothesis.**
   - 41 §3 derives |C| ≥ 3 for a minimal clique gap from "every pair is in a hyperedge". That
     excludes size 2 only.
   - A gap of size 1 is a vertex in no hyperedge; size 0 is the case of no hyperedges at all.
   - The argument needs the clique to have **at least two members**, or equivalently the usual
     convention that hyperedges cover the vertices. BFMY's dichotomy presumably assumes that
     convention. It is now explicit (`CliqueGap.two`).
2. **The modulus.** After minimising, the values are ZMod(|C′| − 1) for the **minimal** clique C′,
   not for the original one.
3. **Where k ≥ 4 is used.** The essential step in case (i) is that a hyperedge contains **at most
   one** consecutive pair of the cycle. This needs 1, 2, 3 ≠ 0 in ZMod k, i.e. exactly k ≥ 4. With
   k = 3, a hyperedge could contain the whole triangle, which is case (ii).

47.THM3's steps check out. Its step (iv) had stated only one inclusion of a projection equality;
both are now proved (`atMostOne_proj`).

**61.REV2 (of DEPENDENCIES §4, 41.THM0).** 41.THM0 is now machine-checked except for BFMY's (a)⇔(b)
(imported: not α-acyclic ⇒ chordless cycle or clique gap). Since 57.REV1 the synthesis had said "only
the gadgets are ✓L". That is now out of date. *[REV] 57 §2(10): the embedding is ✓L as of 61.*

**61.NOTE1.** The construction uses no finiteness of vertices or hyperedges. 28.COR1's other
direction ("tree-like ⇒ local suffices") remains a finite proof sketch (28.OPEN1).
