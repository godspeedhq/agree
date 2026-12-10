# 47 — Fifth audit (stages 39–45)

*Stage 47. Date: 2026-12-10.*

## Plain-language summary

An independent reviewer, not told the expected answers, checked stages 39–45: the notes, the Lean
files, and whether each Lean definition captures what the note says. It found one real error in a
proof, three places where a definition was quietly changed or tested only vacuously, and several
overstatements. All are repaired here. No machine-checked theorem was wrong, but in two places the
machine check was of a weaker statement than the note claimed.

The main ones:

1. **Stage 42's "yes or no suffices" proof had a hole.** The construction gave groups outside the
   gadget the will "anything". With yes/no wills, that breaks local consistency once four or more
   people are involved: a group of three says "not both of you two", while a group containing just
   those two says "anything". The fix is to let those other groups will "at most one of us says
   yes". The conclusion stands.

2. **The stage 43 witness tested one of its conditions vacuously.** "Had either will been
   different, the outcome would still fit, whenever anything fits." In the first model, every
   alternative will left nothing that fits, so the condition was empty. The model now has a third
   will ("either way, as long as we go together") that leaves something fitting. The condition holds
   non-vacuously, machine-checked.

3. **"Achievement" was silently redefined.** Stage 30 defined it as "the parties could have broken
   it" in the but-for sense: some alternative act of one party, with the others as they were,
   *could* lead to failure. Stage 45's Lean used a stronger sense: some act *guarantees* failure. The
   stage 45 results are now re-checked with the original definition, and they hold.

4. **One stage 45 link depends on the model.** "If it could have failed, it rules something out"
   holds when the wills are fixed at the moment. If wills may change later, it fails. It is now
   tagged accordingly.

---

## 1. Findings and repairs

**47.CEX1 (the hole in 42.THM2) [model].** C = {1, 2, 3, 4}. The hyperedges are the four triples
plus f = {1, 2}. This H is cyclic (a clique gap). Give each triple "exactly one yes" and f
"anything". On S = {1, 2}, the triple {1, 2, 3} projects to "not both yes", and f projects to
everything. LK fails.

**47.THM3 (42.THM2, repaired) [theorem; gadgets ✓L, embedding argued].** In 41's clique-gap
embedding with binary values:
- each hyperedge e ⊇ C ∖ {v} carries "exactly one yes among C ∖ {v}";
- every other hyperedge g carries "at most one yes among g ∩ C".

Then the family is locally consistent and has no joint outcome.

*Proof.* Every will is non-empty, and the equations alone admit no joint outcome (42.THM1(b)). For
local consistency, take hyperedges e and f with common parties S. Every projection onto S below is
"at most one yes among C ∩ S", except in case (i).
- **(i) Both carry the equation for the same v, and S ⊇ C ∖ {v}:** the two wills impose the same
  constraint on S.
- **(ii) e carries v's equation and S misses some u ∈ C ∖ {v}:** e's projection is "at most one yes
  among (C ∖ {v}) ∩ S" (42.THM1(a)). Since v ∉ e ⊇ S, this is C ∩ S.
- **(iii) e carries v's equation and S ⊇ C ∖ {v}:** then f ⊇ C ∖ {v}, so f carries v's equation
  (at most one v per hyperedge, 41 §3). This is case (i).
- **(iv) g carries "at most one":** "at most one yes" is closed under turning yeses to no. So its
  projection onto any S is "at most one yes among g ∩ C ∩ S", which is C ∩ S since S ⊆ g.

In every case other than (i), both sides are "at most one yes among C ∩ S". ∎

For a chordless cycle, 41's "anything" is fine. The difference gadget projects to everything on any
set missing a variable (audit, checked).

**47.REV1 (corrections, by note).**

| Where | Was | Now |
|---|---|---|
| 42.THM2, 42.ARG3 | "uses only (a)"; "as soon as" | 47.THM3; "can, whenever" |
| 43.THM1 | J3 vacuous; only the cross-responsiveness half of J3′ checked | three wills; J3 and cross-responsiveness both ✓L (`gj_without_ck`, `j3_nonvacuous`) |
| 43.ARG1 | "the only one" | under J4 as written; no party may have the coarsest information; caveat for weak J4 |
| 45.THM1 | [general] | [model class: wills fixed at m, act level]; M5 ⇒ M1 fails if wills change later |
| 45.ARG1 | "not at all for M1 and M4" | M4 needs preference to differ from will only |
| 44, 45 (M3) | agentive (23.DEF4) without a revision entry | but-for M3 (14.DEF8, 30.DEF2) added: `M3b`, `m3b_m5`, `readings_combinations_butFor` ✓L. 45.THM2 holds under both readings |
| 39.REV10 | complete graph "needed" | a ring need not suffice; the complete graph does |
| 39 summary example | incoherent (Saturday and Sunday) | the three-situation example |
| 39.REV3 | "forces Lⱼ = {x}" | for non-empty Lⱼ |
| 40 summary example | dependants presented as free parties | two friends, each copied by a sibling |
| 40.DEF1 | "some τ" | one τ for every w |
| Belief.lean, Cyclic.lean | labels "39.THM1", "41.COR1" | "39.THM5", "41.THM1, instance" |
| 42 summary | search counts without code | `lean/scripts/k43_binary_search.py` committed |

**47.NOTE1 (recorded, not changed).**
- `TotalDifferenceMaker` is difference-making of f ∘ gen over the free wills. "Ben, having no free
  will, cannot be one" holds by the typing, not by a theorem.
- Senses.lean's M4 covers party i at the actual branch. "Some party" is the evident extension.
- `agentive_practical` assumes a particular history is available, which is slightly stronger than the
  note's "some history".
- 39.REV5's reading of 16's N2 as nested information is an interpretation of 16's wording.

## 2. What held up (reviewer's checks)

- 41's embedding for chordless cycles and, with the sum gadget, for clique gaps (all three cases).
- 41.COR1's statement against BFMY.
- The Cyclic.lean gadgets.
- Deference.lean and 40.COR1's hypotheses.
- `coarsest_knowledge_common`'s direction.
- The Witness partitions and the fit event.
- The belief ring.
- The Senses.lean `Agentive` against 23.DEF4, and the combination counts.
- 39.THM0 and 39.THM4.

## 3. Lesson

**47.ARG1.** The hole in 42.THM2 is 39.ARG3's pattern once more: a construction was **refined**
(the sum gadget replaced by a non-linear one), and an argument built for the old construction was
reused without rechecking ("uses only (a)"). The vacuous J3 is a different failure: a machine check
can pass because its hypothesis is never met. **Every conditional clause in a witness should be
shown to fire at least once** (as `j3_nonvacuous` now does).

## 4. Open questions

- **47.OPEN1** *([REV] done in 61, ✓L)* Formalise 41's embedding (41.OPEN2), now including 47.THM3's "at most one" wills.
