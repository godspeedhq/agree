# 56 — Sixth audit (stages 46, 48–54)

*Stage 56. Date: 2026-12-10.*

## Plain-language summary

A second independent reviewer checked stages 46 and 48–54: the notes, the Lean, and whether each
Lean definition matches the note. No machine-checked theorem was wrong. The reviewer found two
mathematical overstatements, one missing dependency, two claims of "built" that were only argued,
and several wording errors. All are repaired here.

The main ones:

1. **"Carrying out without originating means someone else also makes sure of it" (53) holds for two
   people, not in general.** With three people, "Ann, or else both Ben and Cara" can be made sure of
   by Ann without her making the difference, while neither Ben nor Cara alone makes sure of it. The
   correct statement is that **the others together** make sure of it. The three-person example is
   now machine-checked.

2. **The threshold in stage 49 is not always near one half.** It is (1 − ε)/(2 − ε), which is near ½
   only when messages are rarely lost (about 0.09 when 90% are lost). Also, only **one** party, the
   sender at the start of the chain, needs to accept the low confidence. The "why" explanation
   pointed at the wrong party and has been rewritten. And the result is for intentions that start
   only after the first message arrives. Under stage 46's weaker condition, the threshold can be much
   higher.

3. **Stage 11's second dependency was dropped.** Supporting each other's parts (K4a) presupposes a
   joint activity that is at least intended. The Lean model now includes this, and the combination
   count changes from 96 to 128 (the model gained the "intended" switch).

4. **Stage 54 said every table was built.** Two are only argued: 06.CEX3 (covenant) and the
   non-central rows of 16.CEX4. This is now stated plainly.

---

## 1. Findings and repairs

**56.CEX1 (`Source.three_agents`) [model; machine-checked].** Three agents; φ = i ∨ (j ∧ k); all choose
yes. Then:
- i executes φ and is not its origin;
- neither j nor k alone guarantees φ.

53.THM1 holds for two agents only. In general, execution without origin means that the others' actual
choices **jointly** guarantee φ. ✓L

**56.REV1 (corrections).**

| Where | Was | Now |
|---|---|---|
| 53 summary, THM1, COR1 | "someone else also makes sure", [general] | others jointly; [general for two agents] |
| 53.THM2 model | "neither" row realised by an act that never happens | φ realised by the other agent alone (`model`, `else d`) |
| 49 summary | "always a little under ½"; "each party" content with low odds; "why one half" about the receiver | below ½, near ½ only for small ε; **at least one** party (the sender at the start); explanation rewritten; scope "after the first message" stated |
| 11.THM1 / 54 | K4a's presupposition dropped; 96 | `Intended` added; K2 ⇒ intended, K4a ⇒ intended; 128 |
| 54 "links" | "person-support must be mutual" listed as a link | a reading of the definition, not a link |
| 54 status | "every independence table built"; 06.CEX1–3 built | 06.CEX3 and 16.CEX4's non-central rows argued, not built |
| 50 | 32's theorems "carry over"; "without nature"; "dependent choice exactly" | analogue only; nature allowed; robust realisation argued; `pick` is full choice in strength; countable choice for countable branching |
| 46.THM2 | "general n not proved" | THM3 proves it |
| 51.DEF1 | cites 23.DEF2 | 23.DEF5 |
| 52 summary | "can always act alike" | some such pairs exist |

**56.NOTE1 (recorded, not changed).**
- **Data, not derivation:** in Direction.lean, authority, rank and information are free relations. In
  Levels.lean, the levels above K2 are data. In Perfections.lean, G, C and W are free subsets.
  Independence there holds by construction, as 48.ARG1 and 54.ARG1 say. The machine checks confirm
  only the definitional links.
- **48's example:** if Ben **honours** his promise to stay within Ann's will, unanimity no longer
  lets Ann make a difference directly on the honoured domain (39.THM1). 48's independence is for
  authority as commitment (48.ARG1).
- **52's W** is "disjoint from a stipulated harmful set", weaker than 06's "directed to the good of
  those under it".

## 2. What held up (reviewer's checks)

- The Messenger observations and the chain argument; `eit_exact` (one level per message).
- PBelief's weights, cells, crit, Ben's singleton cell, and THM1–3.
- `Realised` against 14.DEF5; `path_glues` assuming one inclusion of LK.
- Perfections' R and affine P-Pref; `thm8`; the seven models.
- Source's execution as the deliberative stit; THM1 and COR1 for two agents.
- `Lead` against 09.DEF3.
- The chess and "releasing" repairs in 54.

## 3. Lesson

**56.ARG1.** Both audits of the rebuild phase (47, 56) found the same two things:
- **summaries outrun theorems.** A two-agent theorem is described in general words, and a "near ½"
  holds only in a limit;
- **"built" is said of things only argued.**

The remedy is the one 47 gave, applied to prose: each plain-language claim should name the theorem
it rests on, with that theorem's scope.
