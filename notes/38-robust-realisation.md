# 38 — Carrying out a plan whatever nature does

*Stage 38. Date: 2026-12-10.*

## Plain-language summary

Stage 32 found that "every combination of plans can be carried out" has two readings when there is
chance branching ("nature"):
- **with luck:** some course of events carries the plans out;
- **robustly:** the plans are carried out whatever nature does.

Under the first reading, nature can rescue plans that the agents could not secure themselves.
Stage 32 asked whether the second reading is exactly independence of agents at every moment
(32.OPEN2).

**It is.** In every tree of stage 32's kind, with or without nature, every plan can be carried out
robustly **iff** independence of agents holds at every moment (machine-checked). So:
- independence everywhere = every plan robustly achievable (this stage);
- "viable" = every plan achievable with luck (32.THM1);
- the two coincide when there is no nature (32.THM2), and come apart in `natureRescue`.

*Example:* two singers choose keys while the weather decides which room they enter. If one room
forces their keys to match, the plan "sing in different keys" is achievable with luck (good weather
keeps them out of that room) but not robustly. Independence at every moment is exactly what
removes such rooms.

This gives stage 30's distinction between **alternative action** (what the agents can secure) and
**alternative outcome** (what can happen) an exact form in the tree.

---

## 1. Definition

**38.DEF1 (robust realisation).** A profile of strategies is *robustly realised* at a node if:
- the profile's cells at that node are jointly possible (some successor lies in all of them); and
- **every** successor in them leads to a subtree where the rest of the profile is again robustly
  realised.

At a leaf it holds trivially. Compare 32's "realised by some history", which needs only **some**
successor at each step.

## 2. Result

**38.THM1 (`allRobust_iff_iaAll`) [general, discrete trees with finite histories (32.ASM1), every agent
with at least one cell].** Every profile is robustly realised **iff** IA holds at every node.
*Proof.*
- (⇐, `allRobust_of_iaAll`, constructive) At each node IA gives a successor in the profile's cells.
  Every subtree again has IA everywhere, so induction applies.
- (⇒, `iaAll_of_allRobust`) Surjectivity at the root: robust realisation of a profile whose first
  cells are a given selection k gives a successor in k. IA in the subtree at a successor s: given any
  profile τ there, build a root profile with s's own cells, τ at s, and anything elsewhere. Robust
  realisation must cover s, because s lies in its own cells, so τ is robustly realised in the
  subtree. Induction. ∎ ✓L

**38.COR1 (`natureRescue_not_robust`).** In 32.CEX1, every profile is realised by some history, but not
robustly. ✓L

**38.REV1 (of 32.OPEN2).** Answered: yes, robust realisability is exactly IA at every node, for
every tree, with or without nature. The conjectured form in 32.OPEN2 ("every history that follows the
profile's cells stays inside them") is replaced by 38.DEF1. The conjecture's reading was ill-posed: a
history that follows the cells is by definition inside them.

## 3. Where this sits

| Condition on the tree | Meaning | Equivalent to |
|---|---|---|
| IA at every node | at each moment, any combination of choices is possible | every plan robustly achievable (38.THM1) |
| viable (32.DEF3) | every plan achievable with nature's cooperation | every plan realised by some history (32.THM1) |
| both, without nature | — | each other (32.THM2) |

**38.ARG1 (link to 30).** "Some history realises the plan" is the possibility of an **outcome**.
"Every history consistent with the plan realises it" is what the **agents** can secure. 30.DEF1
separated alternative action from alternative outcome at one moment. 38.THM1 carries the separation
across time: plans rescued by nature are possible outcomes, not available actions. *(This refines
36.REV1, which located 32's nature case in 30's table.)*

**38.ARG2 (bearing on 15.ARG2's trilemma).** 15.ARG2 used IA at a moment. By 38.THM1, IA at **every**
moment is the same as robust achievability of every plan. So the trilemma's first horn
("independence") can be read either way: as a condition on moments, or as "every plan of the agents
is achievable by them". The two readings are now provably the same.

## 4. Audit

- **Hypotheses:** WellFormed (every agent has a cell at every node) is used only in (⇒), to build
  profiles. Without it the strategy types can be empty and (⇒) can fail vacuously, as in 32.REV2.
- **Not a restatement:** robust realisation is about whole strategies across time; IA is about one
  moment at a time. The (⇒) direction needs the construction with `Function.update` and choice.
- **Scope:** finite histories (32.ASM1). Infinite histories are 14.OPEN1.

## 5. Open questions

- **38.OPEN1** With infinite histories, robust realisation would be a greatest fixed point. Does
  38.THM1 survive (dependent choice for ⇐, as sketched in 32 §5)?
