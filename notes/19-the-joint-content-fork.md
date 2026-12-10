# 19 — The joint-content fork

*Stage 19. Date: 2026-12-10.*

## Plain-language summary

Stage 18 conjectured (18.CONJ1) that the choice between an **individual-first** theory (only each
party's own will) and a **shared-first** theory (a will that belongs to the group) comes down to one
question: may an individual's attitude be *about us* ("I will that we go to the beach")? This stage
tests that.

**Result: the conjecture is almost right, and the "almost" is informative.**

1. **The translation works.** Allow individuals to hold attitudes about the group, and give each person
   a commitment not to change their "we"-attitude unilaterally. Then every shared-will model can be
   translated into an individual-first model that agrees on:
   - what everyone accepts;
   - who dissents;
   - whose will makes a difference;
   - what happens under "what if?" questions;
   - when reliance is safe.

2. **Two things survive the translation, and both are named.**
   - **Disagreement about the shared will itself.** In the individual-first theory, each person
     carries their own version of "what we will". These can differ, and when they do, they are
     different *wills*. Changing one's version against a commitment is a **breach**. In the
     shared-first theory there is only one shared will, so the same situation can only be someone
     being **mistaken** about it, which is an error, not a breach. *Example:* Ann thinks "we agreed
     on the beach" and Ben thinks "we agreed on the park". Individual-first: two conflicting
     we-wills, and perhaps a broken promise. Shared-first: one of them is wrong about what we agreed.
   - **Whether choosing together counts as choosing for oneself.** This decides whether a will that
     came from a group decision is "one's own" (stage 16's condition against manipulation).

3. **So the fork is three small choices, not one large one:**
   - may attitudes be about us?
   - does joint choice count as one's own?
   - are disagreements about "our" will disagreements of will, or mistakes?

   Fix all three in the same direction and the two theories say the same things in different words.
   Fix them differently and each difference has a precise consequence.

---

## 1. The two kinds of model

**19.DEF1 (shared-first model 𝔐ˢ).** The tree (14). Agents with individual wills Lᵢ (possibly absent,
in pure F-S). Groups S with shared wills W_S ⊆ X_S. A **mechanism** W_S := g_S(parents), where parents
may be agents' cells, other variables, or exogenous inputs. A **change rule**: W_S changes only through
specified group acts. **Membership** rules (17.DEF2). Optionally, each agent's **belief** about W_S,
Bᵢ(W_S).

**19.DEF2 (individual-first model with joint content 𝔐ᴵ).** The same tree and agents. Each agent i has:
- a personal will Lᵢ ⊆ X;
- for each group S ∋ i, a **we-attitude** Cᵢˢ ⊆ X_S, an individual will with joint content;
- **commitments** (14.DEF9), which may have joint content ("I will not change Cᵢˢ unless S so acts");
- mechanisms Cᵢˢ := gᵢˢ(parents). Parents may include non-attitudinal variables, such as a common
  cause V_S.

**19.DEF3 (the translation E).** Given 𝔐ˢ, define E(𝔐ˢ) ∈ 𝔐ᴵ:
- the same tree, agents and personal wills Lᵢ;
- a new non-attitudinal variable V_S := g_S(parents of W_S);
- Cᵢˢ := V_S for every i ∈ S;
- each i ∈ S holds the joint-content commitment: "Cᵢˢ changes only when V_S changes", where V_S changes
  only by the group acts named in the change rule of 𝔐ˢ.

---

## 2. What the translation preserves

**19.THM1 (preservation) [general].** For every 𝔐ˢ, the translation E(𝔐ˢ) agrees with 𝔐ˢ on:
- (a) **agreement sets and joint fit**: A(P) and fit computed with W_S in 𝔐ˢ equal those computed with
  any Cᵢˢ in E(𝔐ˢ);
- (b) **dissent** (17.DEF1): i dissents from W_S in 𝔐ˢ iff i's personal will Lᵢ dissents from Cᵢˢ in
  E(𝔐ˢ);
- (c) **difference-making** on the shared will (09.DEF3): i makes a difference to W_S iff i makes a
  difference to V_S. The mechanisms are the same;
- (d) **intervention structure** (12.THM3): the causal graph of 𝔐ˢ, with W_S renamed V_S and arrows
  V_S → Cᵢˢ added, gives the same effects of every intervention on agents' cells and exogenous inputs;
- (e) **reliance safety** (06.THM3–4, 09.THM5): j's reliance on the shared will is safe in 𝔐ˢ iff it is
  safe in E(𝔐ˢ), provided the commitments in E(𝔐ˢ) are kept.

*Proof.* (a)–(c): Cᵢˢ = V_S = W_S as sets at every moment, and the mechanism is copied. (d): every
intervention on a variable of 𝔐ˢ other than W_S acts identically; an intervention on W_S corresponds to
one on V_S. (e): 06.THM4: safety depends only on the possible futures (Next), which coincide when the
commitments are kept. ∎

## 3. What the translation does not preserve

### 3a. Divergent we-attitudes: will or mistake

In E(𝔐ˢ) the commitments are **voluntary** in general (06.DEF2: Next ⊊ Cap). Agent i *can* change Cᵢˢ
unilaterally, in breach of its commitment. That yields states in which Cᵢˢ ≠ Cⱼˢ: **divergent
we-attitudes**.

**19.THM2 (the residue) [general].**
- (a) If every agent's capability excludes unilateral change of Cᵢˢ (an *intrinsic* constraint,
  06.DEF2), then E(𝔐ˢ) has no states that 𝔐ˢ lacks, and the breach/divergence classification (13.DEF2)
  agrees in both.
- (b) Otherwise E(𝔐ˢ) has states with divergent we-attitudes. 𝔐ˢ can represent the corresponding
  situation only as **false belief**: Bᵢ(W_S) ≠ W_S for some i. The same situation is then classified:
  - in 𝔐ᴵ: as a **breach** by i (a changed we-will, against i's commitment), or a **divergence** if
    there was no commitment;
  - in 𝔐ˢ: as an **error** (a failure without a participant as its source in the will layer, 07.DEF2),
    possibly followed by acts that are breaches.

*Proof.* (a): with no unilateral change in Cap, the only reachable states have Cᵢˢ = V_S for all i, as
in 𝔐ˢ. (b): a state with Cᵢˢ ≠ Cⱼˢ has no single W_S matching both. Representing it in 𝔐ˢ requires
choosing one as W_S and treating the other agent's attitude as a belief about W_S. ∎

**19.COR1 (the converse translation is not unique).** An individual-first model whose we-attitudes
**persistently diverge** has no canonical shared-first counterpart. Any shared-first rendering must
choose which version is "the" shared will, or declare that there is none. *Proof:* from THM2(b). ∎

**19.PHIL1.** This is a real difference, and it is about **where disagreement about unity lives**.
- **Individual-first:** "what we will" can itself be contested, as a disagreement of wills. Unity of
  the we-will is an achievement that can be broken.
- **Shared-first:** "what we will" is one thing. Disagreement about it is ignorance or error, and
  unity of the shared will is not breakable by any one participant (12.THM6(b)). What can break is
  acts and beliefs.

The texts studied speak of "one" and of knowing ("as the Father knoweth me", 10:15; "all things that the
Father hath are mine", 16:15, both verified earlier). No reading of them is offered here. The structural
point is that the two foundations put disagreement about unity in **different layers**: will in one,
knowledge in the other.

### 3b. Joint origination

**19.THM3 [general].** In E(𝔐ˢ), if V_S's mechanism has a group act of S as its parent, then each i ∈ S
is part of a joint but-for source of Cᵢˢ (14.DEF8 applied to the group). J6⁺ (16.DEF2) holds in E(𝔐ˢ)
iff joint origination in which i takes part counts as "through i's own choices". In 𝔐ˢ the same
convention decides whether W_S is "i's own". So J6 verdicts agree across the translation iff the same
convention (JO) is used in both. *Proof:* 16.THM2 in both models. ∎

---

## 4. The verdict on 18.CONJ1

**19.THM4 (the fork decomposed) [general, relative to the notions defined in 00–18].** The structural
differences between individual-first and shared-first foundations found so far are exhausted by three
choices:
- **(JC)** Individual attitudes may have joint content. Without it, non-rectangular shared wills and
  joint change rules are irreducible (12.THM4, 12.THM7).
- **(JO)** Joint origination in which i takes part counts as i's own. This decides J6 (THM3).
- **(DW)** Divergent joint attitudes are classified as divergent wills, or as mistaken beliefs about a
  single will. This decides breach vs error (THM2).

With (JC), (JO), and intrinsic coincidence of we-attitudes (which makes (DW) vacuous), the two
foundations agree on every notion checked: agreement, dissent, difference-making, interventions,
reliance, breach and divergence, and self-origination. They are then **notational variants** at the
structural level. What remains is only whether W_S is called "a will" or "a common cause" (12.OPEN2),
which has no structural consequence by THM1.
*Proof:* THM1–3, together with 12.THM4, 12.THM7 and 16.THM2 for the cases where (JC) or (JO) fails. ∎

**19.REV1 (of 18.CONJ1).** The conjecture is **refined and proved** in the form THM4. The single fork is
three choices (JC, JO, DW), and the proof is relative to the notions defined so far. A notion defined
later could add a fourth. This is recorded as a limitation, not hidden.

**19.PHIL2.** For the user's question in stage 12 ("is this distinction meaningful, or merely a
difference in representation?"), the answer is now complete relative to the theory as it stands:
- it is merely representational **exactly when** individual attitudes may be about the group, joint
  choice counts as one's own, and participants cannot hold divergent versions of the joint will;
- each departure from those conditions has a named, precise consequence.

The investigation does not choose among them. Doing so would require deciding what an individual's
will can be about (JC), what counts as one's own act (JO), and whether disagreement about unity is a
matter of will or of knowledge (DW). None of these is a mathematical question.

## 5. Revisions

- **19.REV1**: 18.CONJ1 refined to THM4.
- **19.REV2 (of 12 §6, answer table)**: "Meaningful, or only representation?" is answered completely, in
  the three-choice form of THM4.

## 6. Open questions

- *(19.OPEN1 answered in part by 22.THM5; 19.THM4 refined by triggers in 22.REV1.)*
- **19.OPEN1** (DW) in many-party settings: with overlapping groups, can divergent we-attitudes in
  one group be forced by the gluing failures of 17.CEX1? For example, can a participant in a frustrated
  triangle hold coherent we-attitudes in all three groups?
- **19.OPEN2** Is there any notion in the brief's list (love, covenant, restoration) whose natural
  definition would add a fourth choice to THM4?
