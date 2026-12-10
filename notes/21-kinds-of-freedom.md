# 21 — Kinds of freedom, and the possibility of disagreement

*Stage 21. Date: 2026-12-10.*

## Plain-language summary

From the beginning the brief asked whether agreement means anything without the **possibility of
disagreement**. Stages 15 and 17 sharpened this: the theory now has several places where "could have
been otherwise" can live. This stage separates them:
- **in act:** I could do otherwise;
- **in preference:** I could prefer otherwise, or already do;
- **in will, alone:** I could change what I will by myself;
- **in will, together:** we could change what we will, but only together;
- **open, not merely possible:** I am able to do otherwise *and* have not bound myself against it.

These are **independent**: each can be present while the others are absent. The question "is agreement
meaningful without the possibility of disagreement?" therefore splits into five questions, and the
answers differ.

The configuration singled out in stage 17 (one will, no one held against their will, acts free) is
checked against this list. It is **not** a configuration without freedom. It keeps freedom in act and in
preference, and moves freedom of will from each individual to the group together. What it lacks is
only individual freedom to change the shared will alone.

---

## 1. Definitions

In the tree (14), with the two attitude roles (20) and shared wills where present (12, 17).

**21.DEF1 (five freedoms of agent i at moment m).**
- **F-act:** i has at least two cells at m with different act types (it could do otherwise).
- **F-pref:** i's evaluation can be otherwise: some reachable moment has a different ≿ᵢ. Also *actual
  divergence*: ≿ᵢ already differs from what the will expresses (costly restraint, 20.DEF3).
- **F-will-alone:** Capᵢ(m) contains a will different from i's current will, reachable by i's choices
  alone (others' choices arbitrary).
- **F-will-joint:** some group S ∋ i can, by a joint act, reach a moment with a different shared will
  W_S, while i cannot alone.
- **F-open:** F-will-alone and Nextᵢ(m) = the open part after commitments (14.DEF9) contains a
  different will (able and not bound).

*(21.THM1 overclaims: only 7 of the 19 needed separations are exhibited; downgraded in 31.REV3.)*
*(Recount: 11 of 19 (34.REV1). All 24 permitted combinations now shown on one matter, machine-checked
(34.THM1); upgraded in 34.REV2.)*

**21.THM1 (independence) [general].** The five are pairwise independent, apart from the definitional
dependence F-open ⇒ F-will-alone.

| Has | Lacks | Model |
|---|---|---|
| F-act | F-will-alone | a committed participant under a joint change rule (17, M1 ∧ M2) who can still act in breach |
| F-will-alone | F-act | an agent whose will can change while a single act type is available now (the act is settled) |
| F-will-alone | F-open | voluntary commitment: able to change, bound not to (06.DEF2, voluntary restraint) |
| F-pref | F-will-alone | costly assent under a joint change rule (20.THM5) |
| F-will-joint | F-will-alone | any shared will under a joint change rule (12.THM6(b)) |
| F-will-alone | F-will-joint | F-I with no shared will |
| F-act, F-pref | F-will-alone, F-will-joint | a shared will that no one, alone or together, can change (intrinsic, 06.DEF2) |

*Proof:* each row is a small model built from the cited constructions. ∎

## 2. The possibility of disagreement, five ways

**21.DEF2.** Agreement at m is **contingent in dimension D** if some reachable alternative, of the kind
D allows, would fail it:
- **D = act:** joint fit could fail by some combination of choices. Under IA this holds exactly on
  contested matters (15.THM2).
- **D = pref:** the parties' preferences could differ, or already do.
- **D = will-alone:** some party could alone make its will dissent.
- **D = will-joint:** the group could together change its shared will to one that some member (or a
  standard) would not accept.

**21.THM2 (the original question, decomposed) [model; proof sketched].** For each subset of the four
dimensions {act, pref, will-alone, will-joint}, there is an agreement that is contingent in exactly
those dimensions. *Proof sketch:* each dimension is controlled by a separate feature of the model:
- act: the choice cells, together with whether the matter is contested;
- pref: the reachable evaluations;
- will-alone: Cap for unilateral will change;
- will-joint: the change rule.

These features can be set independently, so the rows of THM1 combine. A full construction for all
sixteen cases has not been written out. ∎

**21.ARG1.** The brief's question "is agreement meaningful without the possibility of disagreement?"
cannot be answered as one question. It is sixteen questions, one for each subset. Some cases:
- **Contingent in none** (α, 02): no alternatives anywhere. Earlier stages doubted that this is
  agreement rather than identity of a single mechanism (02.OPEN1). It remains doubtful, and
  "agreement" may be the wrong word there.
- **Contingent in act only:** covenant-type agreement in which wills are fixed and acts free (15.ARG2,
  third way out). Breach in act is possible.
- **Contingent in act and preference, not in will-alone, possibly in will-joint:** the configuration
  of 17.ARG1.
- **Contingent in all four:** ordinary human agreement (Ann and Ben choosing Thai).

## 3. The configuration of 17.ARG1, checked

**21.THM3 [general].** In the configuration of 17.ARG1 (M1 ∧ M2, a joint change rule, IA, and a shared
will W formed by joint act under the JO convention):
- F-act holds for every participant (IA);
- F-pref holds (20.THM5: evaluations may differ from W);
- F-will-alone fails for each participant (by the joint change rule);
- F-will-joint holds iff the change rule permits some joint change;
- J6⁺ holds under JO (19.THM3).

*Proof:* by the definitions and the cited results. ∎

**21.REV1 (of 17.OPEN3).** Answered. The configuration does **not** conflict with freedom in act
(15.ARG2(i)), nor with J6⁺ under JO. It lacks exactly one freedom: individual freedom to change the
shared will alone. Whether that freedom is required is a choice. It is the same choice as whether
unilateral exit or unilateral narrowing should be possible (17.THM3, 11.THM9).

**21.REV2 (of 15.OPEN1).** "Is there a principled reason acts should follow the will, other than
commitment?" In the tree, an agent's choosing a cell whose type lies in its own will is a condition
linking two labels (acts and will). It is the agent's **executive faithfulness**, analogous to common
rationality R (06.ASM1). It is not derivable from the tree. It can be:
- **assumed** (an executive-rationality condition, like R);
- **committed to** (a commitment whose content is "act within my will");
- **left variable**, in which case acts outside one's own will (akrasia) are representable.

So acts follow the will either by an assumption, by commitment, or not at all. There is no fourth
structural source. This is recorded as an answer of the form "no principled reason within the
structure".

**21.PHIL1.** Ordinary speech uses "free" for all five freedoms at once, and so does the brief's
question. The decomposition shows where each part of the original intuition lives:
- that agreement must be **able to fail** (F-act, contingency in act);
- that it must be **one's own** (J6, F-will-joint under JO);
- that it must be **not coerced** (J5);
- that it may **cost** something (F-pref with costly restraint).

These come apart, and a relationship may have some without others.

## 4. Revisions

- **21.REV1**: 17.OPEN3 answered.
- **21.REV2**: 15.OPEN1 answered (no structural source; assumption, commitment, or variable).
- **21.REV3 (of 02.OPEN1)**: decomposed into sixteen cases (THM2, ARG1).

## 5. Open questions

- *(21.OPEN1 addressed by properties rather than words in 23.REV1.)*
- **21.OPEN1** Which subsets of contingency dimensions make "agreement" the right word, and which make
  "unity", "identity" or "coexistence" better (02.OPEN1, continued)? This is partly a question about
  words, and should be decided only with the user.
- *(Decided by the user in 51: a hypothesis, never a core assumption.)* **21.OPEN2** Executive faithfulness (REV2): should it be an assumption of the core, like R, or left
  variable so that akrasia is representable?
