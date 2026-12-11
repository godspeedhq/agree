# 15 — Re-deriving stages 01–07 in the branching structure

*Stage 15. Date: 2026-12-10.*

## Plain-language summary

Stage 14 checked that the tree of possible histories can express all the earlier ideas. This stage
checks the **results**. Do the theorems of stages 01–07 still hold when restated in the tree? This was
08.OPEN9.

Most do, unchanged, because they are facts about functions, sets or orders and never depended on the
older settings. Three things are new.

1. **Under independence, unity of response can flip meaning freely.** Stage 01 found that two
   entities can be perfectly *bound together* (each responds to exactly what the other responds to)
   while one obeys and the other defies. In the tree, with independence of agents, if they are bound
   together in *every* possible combination of plans, each can still switch **on its own** between
   obeying and defying. Being bound together, even necessarily, does not make them one.

2. **Under independence, the only agreement in action that cannot fail is non-interference.** If some
   combination of available choices would conflict, then independence says that combination is
   possible, so the agreement can fail. Agreement in action that cannot fail, on a matter where
   conflict is possible, needs either linked possibilities (stage 02's β) or unity located in the
   **wills** rather than in the acts (stage 12). This is a sharp, general statement of a choice the
   project has circled since stage 02: **freedom to do otherwise, or necessity of agreement in act,
   not both, unless the unity lives somewhere other than the act.**

3. **"Restoration is never a return" splits in two.** In the tree, no moment ever recurs, so no
   restoration returns to the *same moment*, with or without memory. Whether it can return to the *same
   condition* (same wills, knowledge, trust) depends on memory: with perfect recall it cannot; with
   forgetting it can.

---

## 1. Results that transfer verbatim

These are facts about functions, sets, orders or evaluations. In the tree they apply to a fixed profile
of strategies (14.DEF5), through response functions sᵢ = τᵢ ∘ σᵢ on a set of moments M₀ (14 §2).

| Result | Why it transfers |
|---|---|
| 01.THM1 (factorisation), THM2 (each carries the whole ⇔ co-determination), THM3 (equal discernment), THM4, THM5 (authority not recoverable from kernels), THM6 (meaning-blindness), THM7; CEX1–4 | pure function theory on M₀ |
| 02.THM1 (extensional collapse), THM4 (giving without loss), THM5 (faithful transmission), CEX1 | set and function theory |
| 03.THM1 (equal and greater need two relations) | order theory |
| 04.THM3 (ε), THM4–5 (coordination results, 09.REV3) | stated for choices from X; X := act-type profiles at a moment |
| 05.THM1 (guarantee iff ⋂𝓛 ≠ ∅), THM2–3 (lag and commitment; generalised in 09.THM5), CEX1–2, THM4 | 𝓛 and Next as in 14 §2 |
| 05.THM5–7 (symmetric rules, impartiality), 06.THM6–7 (regard) | concern evaluations only |
| 05.THM8 (knowledge vs belief come apart) | information sets := ~ᵢ-classes of moments (14.DEF6) |
| 06.THM1–5, CEX1 (as restated in 13) | Cap, Next, commitment as in 14 §4 |
| 06.THM8 (Pref ∧ Know ∧ R ⇒ joint fit, 13.THM2) | needs a **common probability over nature's branching**: hidden assumption H4 stays |
| 07.THM1, THM3, THM5–9; CEX1–4 | epistemic and reachability facts; "reachable" := reachable by moves in the tree |

## 2. Results with a modal reading: what changes

Stage 01 had one fixed response per scenario (H1). In the tree, each agent has a set of strategies,
and the realisable combinations are, under IA, the full product (14.THM2). A property of a profile can
then be **actual** (of the strategies chosen) or **necessary** (of every realisable profile).

**15.THM1 (necessary co-determination under independence) [general].** Let the realisable profiles be
a product R₁ × R₂ (IA, 14.THM2). Every realisable profile is co-determined (equal kernels) **iff**
every strategy of both agents has one and the same kernel κ.
*Proof.* (⇐) is immediate. (⇒) Fix s₁ ∈ R₁: every s₂ ∈ R₂ has ker s₂ = ker s₁. Fix any s₂: every
s₁′ ∈ R₁ has ker s₁′ = ker s₂ = ker s₁. ∎

> **[REV] 32.REV2.** Needs R₁ and R₂ non-empty (the proof fixes an element of each). Machine-checked
> as `necessary_codetermination`, with the vacuous counterexample.

**15.COR1 (bound together, yet free to oppose) [general].** Under the conditions of THM1, alternatives
remain possible, but only alternatives that **relabel** outputs with the same kernel. By 01.THM6
(meaning-blindness), these include switching between obedience and defiance. *Model:* R₂ contains both
01.CEX1's entity 2 (obeys) and CEX2's entity 2′ (defies). Both have the same kernel as entity 1, so
every realisable profile is co-determined, and entity 2 can choose, independently of entity 1, which
meaning its responses carry. ✔

**15.ARG1.** 01.PHIL3 ("being bound together is not being one") is strengthened: even **necessary**
co-determination, under independence, leaves each party free to choose friendship or enmity. So
co-determination cannot be the core of unity in the tree. It can at most be a necessary component
(01.CONJ1), with the **meaning** supplied by a shared reading and a will (09–12).

**15.DEF1.** A matter at moment m is **contested** if some combination of available cells (one per
agent) realises an outcome outside some agent's will, or outside a shared standard of fit. Otherwise it
is **non-interfering**, like colour and shape in 02.CEX1.

**15.THM2 (necessary agreement in act under independence is non-interference) [general].** If IA holds
at m, agreement in act at m (joint fit, J1) is **necessary**, true on every history through m, **iff**
the matter is non-interfering at m.
*Proof.* (⇐) Every combination fits. (⇒) If the matter is contested, some combination of cells fails to
fit. By IA, that combination's intersection is non-empty, so some history realises it. ∎

**15.ARG2 (the trilemma located).** On a contested matter, at most two of the following hold together:
- (i) **independence**: each agent could choose otherwise, whatever the others choose (IA);
- (ii) **necessary agreement in act**;
- (iii) **unity located in act**: no further structure beyond the acts and their fit.

The ways out, each already met in the log:
- **give up (i):** linked possibilities, 02's β. The cost is that individual counterfactual source is
  undefined (14.THM4, 04.THM2);
- **give up (ii):** agreement in act is contingent and breachable. Agreement endures by commitment,
  covenant and faithfulness (05, 09.THM5, 13);
- **give up (iii):** necessity is placed in the **will** (a shared will W necessary at every moment,
  12), while acts remain independent and contingent. Then breach is possible in act but not in will
  (12.THM9(c)).

**15.PHIL1.** This makes precise a tension the brief raised at the outset: "is agreement meaningful
without the possibility of disagreement?" (02.DEF3, 02.OPEN1). The theorem does not answer that
question. It shows that, given independence, the answer must take one of three forms, and that each
form has already appeared in the source material as modelled: freedom with covenant, linkage, or one
will with free acts. Which of these the texts describe is not decided here.

**15.REV1 (of 02.OPEN1).** The question is sharpened: under IA, necessary agreement in act on a
contested matter is impossible. Necessary agreement is either non-interference, or not in act.

## 3. Restoration and return

**15.THM3 (no moment recurs) [general].** In the tree, no history contains a moment twice, and no
later moment equals an earlier one. *Proof:* < is a strict partial order. ∎

**15.DEF2.** Two moments are **label-equivalent** if all the attitude labels (wills, evaluations,
knowledge classes, commitments, trust) agree at them, up to relabelling of the tree.

**15.THM4 (splitting 07.THM2) [general].**
- (a) Restoration never returns to the same **moment**, with or without memory (THM3).
- (b) Under perfect recall, as a condition on ~ᵢ (an agent never confuses moments with different
  observed pasts), restoration after an observed breach never reaches a moment label-equivalent to one
  before the breach. The knowledge labels differ (07.THM1).
- (c) Without perfect recall, label-return is possible: the observation can be lost.

*Proof:* (a) THM3. (b) as 07.THM2, with knowledge read off ~ᵢ. (c) A model where the injured party's
~ᵢ merges the pre- and post-breach classes. ∎

**15.REV2 (of 07.THM2).** 07.THM2 conflated (a) and (b). In the tree, (a) is structural and costs no
assumption. (b) is the part that depends on perfect recall. This bears on 07.OPEN2 (dropping recall) and
on 07.ARG2's two readings of "not remembering", which remain deferred (08.OPEN10):
- forgetting = (c);
- non-imputation = (b) together with a commitment not to condition on the difference.

## 4. Results that need restating

| Result | Restatement |
|---|---|
| 02.THM2–3 (necessary sameness and independence) | per moment via 14.THM1; across time via 14.THM2 (finite discrete trees) |
| 04.THM2 (source undefined under β) | 14.THM4 |
| 07.ASM2 (ownership) | each agent's labels at the successors of m depend only on its own cell at m (and nature). This is a measurability condition on labels |
| 07.THM2 | split, THM4 |
| 05's linear time T | instants (sets of simultaneous moments across histories) are needed for "time t" in a tree. Belnap et al. use such instants (**[REF?]** for the exact construction); for our results, "time t" can be read as "depth t" in a discrete tree |

## 5. Results that no longer hold

None of the proved results of 01–07 fails in the tree, beyond those already withdrawn (04.THM1) or
restated (13). What fails are **interpretations** that assumed determinism (H1):
- **01's reading of co-determination as "intrinsic unity"** (already rejected as sufficient by 01.REJ2)
  fails even as a *necessary-and-robust* unity under independence (COR1).
- **02's hope that the modal level separates "one will" from "two equal wills"** (02 §3) holds for acts
  only through failure of IA (14.THM3), and for wills only under the three switches of 12.

## 6. Revisions

- **15.REV1**: 02.OPEN1 sharpened (THM2, ARG2).
- **15.REV2**: 07.THM2 split into structural and memory-dependent parts (THM4).
- **15.REV3 (of 08.OPEN9)**: answered for stages 01–07 (§1–5).

## 7. Open questions

- *(15.OPEN1 answered in 21.REV2.)*
- **15.OPEN1** In ARG2's third way out, a necessary shared will with contingent acts: is there a
  principled reason acts should follow the will, other than commitment? If not, does it collapse into
  the second way out at the level of acts?
- **15.OPEN2** Label-equivalence "up to relabelling of the tree": should it count the history (the path
  taken), or only present attitudes? The answer decides whether 07.THM3 (history-defined relationships
  are unrestorable) is a choice or a necessity.

*[REV 98.REV1: THM2's necessary fit is separable, i.e. coincidence-type (16.THM1).]*
