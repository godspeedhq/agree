# 20 — Will and evaluation: is one enough?

*Stage 20. Date: 2026-12-10.*

## Plain-language summary

Since stage 08 two foundations have been kept side by side:
- **evaluation-first:** each party ranks outcomes, and its will is derived from the ranking, as "the
  options good enough";
- **will-first:** each party's will (the set of options it accepts) is basic, and a ranking refines
  it.

08.OPEN5 asked whether some case can be represented by only one of them.

**Answer: yes.** **Costly restraint** cannot be represented by evaluation alone. It is accepting an
option while excluding one you rank higher, for example keeping a promise you would rather break.
*Example:* I promised to help you move on Saturday. I would rather go to the match. My will is "help
you move", and my ranking puts the match first. If my will were just "the options ranked high enough",
it would have to include the match.

What happens if we try to rescue evaluation-first by folding the promise into the ranking (an
"all things considered" ranking)? Then the will is recovered, but the **cost** disappears: the theory
can no longer say that I gave up something I preferred.

So any theory that can express costly restraint, which this investigation has used since stage 04, has
**two** attitudes that can come apart: a will and an evaluation. This is not two kinds of primitive,
though. A ranking is the same thing as a nested list of "acceptable" sets, from the strictest to the
loosest. So both are made of the same material, sets of acceptable outcomes, playing **two roles**:
what I prefer, and what I will.

---

## 1. Definitions

**20.DEF1.** For agent i: an ordinal evaluation ≿ᵢ on X (a total preorder), and a will Lᵢ ⊆ X.
- An **upper set** of ≿ᵢ is a set U such that x ∈ U and y ≿ᵢ x imply y ∈ U.
- The **top set** is the set of ≿ᵢ-maximal elements.

**20.DEF2 (three versions of evaluation-first).**
- **E-max:** Lᵢ := the top set.
- **E-thr:** Lᵢ := an upper set of ≿ᵢ (a threshold; 08.ARG3).
- **E-atc:** ≿ᵢ is "all things considered", including commitments, and Lᵢ := its top set.

**20.DEF3 (two ways will and evaluation diverge).**
- **Costly restraint:** some y ∉ Lᵢ and x ∈ Lᵢ with y ≻ᵢ x. An option ranked higher is excluded
  (08.REV4 "costly").
- **Generous admission:** Lᵢ strictly contains the top set. Options not ranked highest are admitted
  (delegation out of trust, 08 §5.4).

## 2. Results

**20.THM1 (what E-thr can represent) [general].** Under E-thr with ≿ᵢ the agent's own (pre-commitment)
evaluation, the representable wills are exactly the upper sets of ≿ᵢ. Generous admission is
representable. **Costly restraint is not.**
*Proof.* By definition, wills are upper sets. A will with costly restraint contains x and omits some
y ≻ᵢ x, so it is not an upper set. Generous admission: any upper set larger than the top set. ∎

E-max represents neither: its will is always the top set.

**20.CEX1 (cases that require costly restraint).**
- **Promise-keeping** (the Saturday example): L = {help}, match ≻ help.
- **Deference against preference** (04.DEF3): the deferrer's will lies within the leader's will L
  while its own ranking puts an outcome outside L higher. 04.THM3(c) recorded exactly this restraint.
- **Commitment by a relied-upon party** (09.THM5): non-narrowing of a will can keep in it an option the
  party has come to rank lower, while it ranks some excluded option higher.
- **Self-giving under regard** (06.THM6–7) can, depending on the model, produce wills that exclude
  outcomes the agent's *base* good ranks higher.

**20.THM2 (E-atc recovers the will and loses the cost) [general].**
- (a) For every will L there is an all-things-considered ranking whose top set is L (rank L above
  everything else).
- (b) Under E-atc, "i excludes an option it prefers" is not expressible: by construction the excluded
  options are ranked lower.
- (c) Under E-atc, P-Pref (equal evaluations, 06.DEF7) implies equal wills **by definition**, so
  06.THM8's "preference and knowledge generate agreement in act" becomes circular.

*Proof.* (a) Rank L at the top, the rest below. (b) There is only one ranking, and the will is its top.
(c) Equal rankings have equal top sets. ∎

*(20.THM3 sharpened: the admissibility role may take relational content; the reflexive capacity to commit is what cannot be derived; 29.REV1.)*

**20.THM3 (costly restraint needs two attitudes) [general].** Any theory that represents costly
restraint contains, for each agent, two attitudes that can diverge: an evaluation and an admissibility
attitude (a will or a commitment) **not** determined by that evaluation.
*Proof.* Costly restraint is defined (DEF3) by the will not being an upper set of the evaluation. If
the will were determined by the evaluation as an upper set (E-thr) or a top set (E-max), it would be an
upper set (THM1). Under E-atc, the evaluation is no longer the one relative to which the restraint is
costly (THM2(b)). ∎

**20.REM1 (commitment does not rescue evaluation-first).** One could keep E-thr and add commitment (14.DEF9)
to exclude preferred options. But a commitment is itself an admissibility attitude: a set of permitted
strategies. That is F-W's will under another name. So "E-thr + commitment" is F-W + evaluation.

## 3. One material, two roles

**20.THM4 (an ordinal evaluation is a chain of wills) [general, standard].** On a finite X, a total
preorder ≿ is determined by its chain of non-empty upper sets U₁ ⊊ U₂ ⊊ … ⊊ U_k = X, and every such
chain of sets determines a total preorder (x ≿ y iff every Uⱼ containing y contains x).
*Proof.* Standard. Each upper set is "everything at least as good as some x", and they are nested
because ≿ is total. ∎

**20.ARG1 (verdict on the fork).** Under F-W with ordinal evaluation:
- attitudes are all **admissibility sets**;
- an evaluation is a **nested chain** of them ("what I would accept at each level of demand");
- a will is a **single** such set, which need not belong to the chain (costly restraint) and may be
  larger than its top (generous admission).

So P4 (08 §12, 18 §2) is refined: **one kind of attitude (admissible sets), in two roles, preference and
will**, which can diverge. **Numerical** evaluations (H3, a common numerical scale), used in 05.THM6 and
06.THM7, remain an **extra** ingredient beyond this, needed only where weights or averages appear.

**20.REV1 (of 08.ARG3 and the 08 §11 fork "Will vs evaluation").** The fork is resolved **in favour of
neither alone**. Evaluation-first cannot express costly restraint. Will-first without evaluation cannot
express that restraint is *costly*, nor preference-based results (04.THM3's choice within L, 05.THM5–7,
06.THM6–8). The core needs both roles. They are made of one material (THM4), so this adds no new kind
of primitive. 08.OPEN5 is answered.

**20.PHIL1.** The distinction between what is preferred and what is willed is the formal home of
several of the brief's themes:
- restraint and self-giving (excluding what one prefers);
- covenant (binding the will against future preference, 05.DEF6);
- humility (admitting options one does not rank highest).

Stage 04 §4c recorded Gethsemane as a challenge (Matthew 26:39, verified KJV: "let this cup pass from
me: nevertheless not as I will, but as thou wilt"). Structurally such texts **state a divergence between a preference and a will**. Stage 04
noted that none of α, β and γ had room for "a differing wish that is real yet never becomes a differing
act". THM3 shows why: any theory without two attitudes cannot represent it. This is a structural
observation about what a theory must contain to represent such a statement. It is not a reading of the
text.

**20.LING1 (terminology caution).** The verse's own word for what is *not* followed is "will": Greek
οὐχ ὡς ἐγὼ θέλω ἀλλ’ ὡς σύ (θέλω, present active indicative, 1st singular; verified against MorphGNT
SBLGNT). The second verb is elided ("as thou", with θέλεις understood; the KJV supplies "wilt"). So the
text uses one verb, θέλω, for both the wish that is set aside and the will that is followed. This note's
two roles ("preference" and "will") are **technical labels of this investigation**, not translations.
Mapping θέλω onto either role would be interpretation, and none is offered.

**20.REV2 (of 04 §4c, the observation that α, β, γ cannot represent a differing wish that never becomes a
differing act).** Explained: α, β and γ had one attitude per entity. With two roles (THM3), the
differing wish is a preference, and the non-differing act follows the will.

## 4. Consequences for earlier stages

| Earlier item | Effect |
|---|---|
| 08 §11 fork F-E / F-W | closed by REV1: both roles, one material |
| 16.ARG2 (J5-narrow vs J5-wide; act vs motive) | motive is now the preference role; J5-wide constrains the relation between the two roles |
| 17.DEF1 (dissent) | dissent is a relation between a party's **will** and W. A party may also **prefer** otherwise without dissenting (costly assent) |
| 12 one will | a shared will W can coexist with divergent **preferences** among participants. Necessary coincidence of wills does not require coincidence of preferences |

**20.THM5 (one will, different preferences) [general].** A model in which every participant's will
equals W at every moment (M1 ∧ M2, 17.DEF1), while participants' evaluations differ, is consistent.
*Proof:* the two roles are independent (THM3). Take W and any evaluations. ∎

**20.PHIL2.** THM5 separates two meanings of "one will" that ordinary language runs together:
**one will** (what is accepted and done) and **one preference** (what is ranked highest). The texts
studied include both "one" statements and a recorded divergence of wish ("not as I will"). THM5 shows
that a structure in which both are true is consistent. Whether the texts describe that structure is not
decided here.

## 5. Revisions

- **20.REV1**: the will/evaluation fork resolved: both roles needed, one material (THM3, THM4).
- **20.REV2**: 04 §4c's observation explained.

## 6. Open questions

- **20.OPEN1** *([REV] answered in 82: a set without loss, given the graph enrichment.)* Is the will always a set, or must it sometimes carry structure (conditions, reasons,
  08 H10)? Does costly restraint for a *reason* need more than two sets?
- **20.OPEN2** Can numerical evaluation (H3) be avoided in 05.THM6 and 06.THM7 by an ordinal argument,
  or are weights essential to self-giving and impartiality?
- **20.OPEN3** With two roles, is there a third divergence beyond costly restraint and generous
  admission? For example, a will that is not even comparable with the evaluation (a will about matters
  the evaluation does not rank).
