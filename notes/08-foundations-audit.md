# 08 — Audit of the foundations

*Stage 8. Date: 2026-12-09.*

## Plain-language summary

Over seven stages we introduced many ideas: who is the "source" of an act, what a "will" is,
commitments, legitimacy, layers of a relationship, identity, and so on. This stage checks them all.
For each idea it asks: is it truly basic, can it be built from something more basic, is it a
bundle of several ideas, does it depend on a convenient assumption, or is it unnecessary?

The main findings, in plain terms:

1. **Many ideas were the same idea in disguise.** Six different "spaces of possibilities"
   (scenarios, worlds, joint possibilities, a leader's possible next wills, capabilities, and what
   an agent cannot rule out) can probably all be read off **one** picture: a tree of possible
   histories, in which each agent's choices and knowledge are marked. Logicians have already built
   this picture ("stit" theory, verified references below). We should probably use it rather than
   reinvent it.

2. **"Source" was three things squashed into one.** *Who does* an act (execution), *who it
   starts from* (origin) and *who permits it* (authorisation) differ. A soldier fires (execution), on
   a general's order (origin), under a law (authorisation). Separating them weakens one earlier
   result (04.THM1) and leaves the texts more room.

3. **"The act lies inside the leader's will" is not agreement.** You were right. That can happen by
   accident, under force, in ignorance, under threat, or by pursuing your own aim that happens to fit.
   Genuine agreement in action needs at least five conditions, set out in §6. One of them is that the
   act would have *tracked* the other's will had that will been different.

4. **A leader is not fundamental, but an anchor is.** The same problem kept reappearing: "I choose
   what you choose, you choose what I choose" settles nothing. Something must be fixed from outside
   the loop: a shared standard, one party's will, or a convention. Leadership is one way to supply
   it, not the only way.

5. **"Good" cannot be derived from the structure, and agreement does not need it.** Two enemies can
   agree perfectly about something bad. The structure gives you agreement; whether what is agreed is
   *good* needs an extra input. This suggests two theories: a structural core and a normative
   extension.

6. **Identity.** "What something is at one moment" and "what makes it the same thing over time" are
   different questions, and earlier stages mixed them. A surprising, provable result: two things that
   share everything (what they have, what they do) can be told apart by their relations to each other
   **only if** some relation is one-directional, unless there are at least three of them with different
   relations between different pairs. The number of entities turns out to matter here for a
   mathematical reason, stated in §9e without inflating it.

This stage finishes with fewer established conclusions and more open questions, as you allowed.

---

## 1. Instructions recorded

From the user, for this stage and onward:
- **Scope.** The Father–Son–Spirit relationship is the primary inspiration. Other scriptural
  relationships are illustrations, tests or counterexamples only and must not set foundations.
- **Good.** Do not make "good" a primitive. First test whether it can be derived, distinguishing
  five senses (§8).
- **Identity.** Test all four anchors, and continuity, and ask whether identity is irreducible.
  Distinguish what an entity *is*, *possesses*, *does* and how it *relates* (§9).
- **Readability.** Each stage gets a plain-language summary and a glossary (`GLOSSARY.md`). Earlier
  stages receive summaries added at the top, with the original text unchanged.
- **Challenges.** Audit "source", "agreement in act", leadership, and the whole-state identity
  criterion.
- **Deferred.** No three-party structures unless forced. Forgiveness and restoration remain open.

---

## 2. Inventory

Every concept introduced in stages 00–07, with its standing **as introduced**.

| # | Concept | Where | Introduced as | Built from |
|---|---|---|---|---|
| 1 | Entities, identity by index | 01.ASM1 | assumption | — |
| 2 | Scenarios Ω | 01.DEF1 | primitive | — |
| 3 | Outputs Sᵢ, response functions sᵢ | 01.DEF1 | primitive (+ determinism 01.ASM2) | Ω |
| 4 | Aspect maps π | 00, 01.DEF3 | primitive | Sᵢ |
| 5 | Worlds W, readings ⟦·⟧ | 01.DEF5 | primitive | — |
| 6 | Kernel | 01.DEF2 | defined | sᵢ |
| 7 | Sameness (pointwise/robust), compatibility, co-determination | 01.DEF3–6 | defined | 3–6 |
| 8 | Determination order ≽ | 01.DEF7 | defined | kernel |
| 9 | Joint possibility space P; independent vs linked | 02.DEF1–2 | primitive | sᵢ |
| 10 | Necessary vs contingent agreement; options α, β, γ | 02.DEF3, §5 | defined | P |
| 11 | Possession, exclusivity | 02.DEF4 | primitive | — |
| 12 | Faithful transmission | 02.DEF6 | defined | kernel |
| 13 | **Source set Src** | 04.DEF1 | **primitive** | — |
| 14 | Coercion vs commanded voluntary act | 04.DEF2 | defined | Src |
| 15 | Outcomes X, **leader's will L** | 04.DEF3 | primitive | — |
| 16 | **Evaluation u** (ordinal, later real-valued) | 04.DEF3, 05.ASM1 | primitive | X |
| 17 | Priority / lexicographic deference (option ε) | 04.DEF3 | defined | L, u |
| 18 | Time T | 05.DEF1 | primitive | — |
| 19 | Information family 𝓛 | 05.DEF2 | primitive | L |
| 20 | Next; commitment (non-narrowing) | 05.DEF4–5 | primitive / defined | L |
| 21 | Covenant | 05.DEF6 | candidate definition | Next, reliance |
| 22 | Symmetric rule, impartiality | 05.DEF7 | defined | u |
| 23 | Information and belief sets; knowledge and belief | 05.DEF8 | primitive (standard) | worlds |
| 24 | Persisting acts | 06.DEF1 | defined | time |
| 25 | **Cap** (capability); voluntary vs intrinsic restraint | 06.DEF2 | primitive / defined | Next |
| 26 | **Legit**; abuse; criteria G, C, W | 06.DEF3, CEX1 | primitive | wills |
| 27 | Authority, power, coercion | 06.DEF4 | defined | Cap, Legit, Src |
| 28 | Advantage, non-rival | 06.DEF5 | defined | u |
| 29 | Regard λ, base good b | 06 §2c | primitive | u |
| 30 | Common prior; rationality R | 06.DEF6, ASM1 | assumption | — |
| 31 | Perfections Act, Know, Pref, Rel₁, Rel₂ | 06.DEF7 | defined | 3, 16, 23, 21 |
| 32 | State, component, **policy**, history; layers; **[R]** | 07.DEF1 | primitive / defined | most of the above |
| 33 | Perfect recall; ownership | 07.ASM1–2 | assumption | — |
| 34 | Breach, restoration, enablement, acknowledgement | 07.DEF2–5 | defined | Src, [R] |
| 35 | Strength dimensions | 07.DEF6 | defined | [R], knowledge |
| 36 | **Identity anchor** | 07 §5 | unspecified | — |

**Count as introduced:** about 16 primitives or assumptions (1, 2, 3, 4, 5, 9, 11, 13, 15, 16, 18,
19, 20, 23, 25, 26, 29, 30, 32-policy, 33, 36), plus about 20 defined concepts.

---

## 3. Dependency map (as found)

```mermaid
graph TD
  Omega[Scenarios Ω] --> Resp[Response functions sᵢ]
  Resp --> Kernel
  Kernel --> CoDet[Co-determination]
  Kernel --> Order[Determination order]
  Worlds[Worlds W + readings] --> Compat[Compatibility]
  Resp --> Same[Sameness]
  Resp --> P[Joint possibility P]
  P --> Modal[Necessary/contingent; α β γ]
  Src[Source Src - primitive] --> Coerc[Coercion]
  Src --> Breach
  X[Outcomes X] --> Will[Will L]
  X --> Eval[Evaluation u]
  Will --> Eps[Priority ε]
  Eval --> Eps
  Will --> Info[Info family 𝓛]
  Will --> Next
  Next --> Commit[Commitment]
  Commit --> Cov[Covenant]
  Next --> Cov
  Cap --> Next
  Commit -.circular.-> Next
  Cap --> Power
  Legit --> Abuse
  Legit --> Auth[Authority]
  Eval --> Adv[Advantage]
  Eval --> Imp[Impartiality]
  Epi[Knowledge/belief] --> Layers
  Cov --> Layers
  Eval --> Layers
  Layers --> R["[R] relationship"]
  R --> Breach
  R --> Restore[Restoration]
  Anchor[Identity anchor - unspecified] --> Restore
  Index[Index identity] --> Resp
```

### Circularities found

**08.CIRC1 (Next ↔ commitment).** 05.DEF5 defined commitment as a property of Next. 06.DEF2 defined
Next as "the wills still open *after its own commitments*". Each is defined through the other.
*Repair:* take commitment as data (a set Kᵢ of permitted future wills or acts) and define
Next := Cap ∩ K. §5.3 goes further and reduces K itself.

**08.CIRC2 (identity ↔ source), potential.** If persistence of identity is grounded in an entity
being partly the source of its own next state (a candidate in §9d), while source presupposes agents
that persist, the two definitions loop. *Repair available:* source needs agents individuated only
**at a moment** (§5.2); persistence then uses a causal continuity relation that does not mention
agency. Recorded so that the loop is not introduced by accident later.

**08.CIRC3 (the Act layer).** 06.DEF7 P-Act and 05's "agreement in act" are defined by L. L is the
leader's will, so "agreement" was silently asymmetric. Not a logical circle, but a hidden assumption
(§6).

---

## 4. Hidden assumptions

| Id | Assumption | Where it entered | Results that depend on it |
|---|---|---|---|
| H1 | Determinism: one response per scenario | 01.ASM2 | all of 01; kernels |
| H2 | Finite X | 04–06 | best elements exist (04.THM3, 05.THM6, 06.THM8) |
| H3 | Evaluations on a **common numerical scale** | 05.ASM1 | 05.THM6, 06.THM7 (impartiality, regard) |
| H4 | Common prior | 06.DEF6 | 06.THM8 |
| H5 | Perfect recall | 07.ASM1 | 07.THM1–3, 6, 9 |
| H6 | Components change only by their owner | 07.ASM2 | 07.THM4 |
| H7 | **Two agents** | 04–07 | nearly all of 04–07; n-party not examined |
| H8 | Identity by index | 01.ASM1 | everything; flagged as cheap (01.ARG2) |
| H9 | Factive knowledge, logical omniscience | 05.DEF8 | 05.THM8, 07.THM9 |
| H10 | A will is a bare set (no reasons, conditions or structure) | 04.DEF3 | ε, 05, 06 |
| H11 | Simultaneous choice, no communication | 05 §4 | 05.THM5–7 |
| H12 | Evaluations are fixed (they change only via λ) | 04–06 | everything about preference |
| H13 | **Independence of agents** (any combination of choices possible) | implicit in 04 §4b, 05 | the counterfactual reading of source; 04.THM2 shows β violates it |

H3, H7, H10 and H13 are the most consequential. H13 was not noticed as an assumption until this
audit (§5.2).

---

## 5. Primitive-by-primitive audit

Classification keys: **F** fundamental (no derivation found); **D** derivable from others;
**C** composite of several more basic notions; **M** model-dependent; **R** redundant;
**U** unnecessary for the central investigation.

### 5.1 The possibility family → one branching structure

Ω (scenarios), W (worlds), P (joint possibilities), Next and Cap (possible future wills), 𝓛 (possible
current wills) and the epistemic information sets are **six presentations of "what could be the
case"**. They differ only in whose standpoint and which time they take.

**08.DEF1 (branching structure; candidate single primitive).** A tree of *moments* ordered by time, in
which a *history* is a maximal branch. At each moment, for each agent:
- a **choice partition** of the histories through that moment. Each cell is one choice available to
  the agent there; within a cell, what happens next depends on others and on chance;
- an **information partition**: the moments or histories the agent cannot tell apart.

This is the framework of **stit theory** ("seeing to it that"): Belnap, Perloff & Xu, *Facing the
Future: Agents and Choices in Our Indeterminist World*, Oxford UP, 2001 **[REF✓]**; developed for
obligation by Horty, *Agency and Deontic Logic*, Oxford UP, 2001 **[REF✓]**. A standard condition
there, **independence of agents**, says that each agent's choice is consistent with every combination
of the other agents' simultaneous choices (as summarised in the NDPR review of *Facing the Future*
**[REF✓]**; the book's exact formal statement has not been checked).

**How the six reduce (08.ARG1, sketch; each claim to be checked in a later stage):**
- Ω: the histories, or the moments at which an agent acts.
- P: the set of histories. *Independent* (02.DEF2) is exactly independence of agents; *linked* is its
  failure.
- Cap: the union of the outcomes reachable through an agent's choices.
- Next: Cap restricted by the agent's own commitments (§5.3).
- 𝓛 and the information sets: the information partition.
- W with readings: for *acts*, the meaning of an act is its choice cell, i.e. the histories it leaves
  open. For *statements*, readings remain a separate semantic primitive (§5.6).

**Classification:** the six are **R** (redundant) relative to DEF1, if ARG1 survives checking. The
branching structure would be **F**. The 01 setting (response functions) becomes a special case:
one-step trees with policies measurable with respect to information (**D**). H1 (determinism)
disappears, because the tree is indeterministic.

**08.PHIL1.** This was not invented here, and the brief asks us to prefer established mathematics
where it suffices. It also matches 02's finding that "one will vs compatible wills" turns on the
**shape of the space of possibilities**: in stit terms, on whether independence of agents holds.

### 5.2 Source → three derived notions (user's challenge)

The user asks whether source is fundamental, or emerges from identity, agency, causation, authority
or relationships, and asks that **origin**, **authorisation** and **execution** be distinguished.

**08.DEF2 (in the branching structure, assuming independence of agents).** For an outcome φ (a set of
histories):
- **Execution**: agent i *executes* φ at moment m if i's actual choice at m guarantees φ (every history
  in the chosen cell lies in φ), and φ was not already guaranteed at m regardless of i's choice. This is
  the "deliberative stit" of the literature.
- **Origin**: i is an *origin* of φ if some earlier choice of i made a difference to φ. That is: given
  the other agents' actual choices, i's actual choice leads to φ and some alternative choice of i does
  not. φ may have several origins (joint origination).
- **Authorisation**: i *authorises* j's act φ if φ lies within i's will concerning j's acts, and j
  stands in deference to i on that matter (§5.7). Authorisation needs **no** causal role. It can be
  prior (command), concurrent, or later (ratification).

**08.CEX1 (the three come apart).**
- Execution without origin: an instrument, which carries out a choice settled earlier by another.
- Origin without authorisation: a usurper's command, followed.
- Authorisation without origin or execution: a permission granted, with the act initiated and carried
  out independently.
- Execution and origin without authorisation: a freelancer acting entirely on his own account.
✔ Three distinct notions.

> **[REV] 39.REV9.** The instrument row fails if "leads to" means "guarantees": a sole chooser who
> executes is an origin. Execution without origin needs overdetermination (39 §6; cf. 37.THM1).
> **[REV] 53.REV1.** Proved and built in Lean (`Source.lean`): execution without origin ⇒ another
> agent also executes.

**Classification of Src:** **C** (a composite of execution, origin and authorisation) and **D**:
execution and origin derive from agency (choice partitions) plus possibility; authorisation derives
from will plus deference. **Not** from identity: only agents-at-a-moment are needed (avoiding
CIRC2). **M**: the derivation needs **independence of agents** (H13). Under linked possibilities (β)
the difference-making test fails (04.THM2), so in a β-foundation source must remain primitive or be
given up. This is a genuine fork between foundations (§11).

**08.REV1 (of 04.THM1, joint sourcing "forced").** 04.THM1 derived that the act of John 10:18 has
source set exactly {Father, Son}, using one undifferentiated Src. With three notions, more
assignments fit the readings, e.g.:
- execution {Son} ("I lay it down of myself"; "no man taketh it from me");
- origin {Father, Son} or {Father};
- authorisation {Father} ("This commandment have I received of my Father").

So the conclusion "joint authorship is forced" is **withdrawn**. What remains: the readings are
jointly *consistent*, and the three notions let the texts' different phrases ("of himself",
"commandment", "the Father… doeth the works") be about *different* relations. The original argument
stays on record in 04.

### 5.3 Will, commitment, legitimacy, readings: "admissible sets"

L (will), K (commitment), Legit (legitimacy) and ⟦·⟧ (readings) are all **subsets of a space of
possibilities attached to an agent**. They differ in *force*.

**08.ARG2 (reductions, provisional).**
- **Commitment** = a *second-order will*, i.e. a will at t about one's own future wills ("my future will
  shall stay within K"), **plus faithfulness**, a property of the agent's trajectory: its future wills in
  fact satisfy its earlier second-order wills. Faithfulness is a property of histories in the branching
  structure, so it needs no new primitive. *Breach* (07.DEF2) is then failure of faithfulness.
  *Covenant* (05.DEF6) is a commitment whose content makes another's reliance safe. *Forgiveness as
  non-imputation* (07.CONJ1) is a commitment whose content concerns one's response to the past. So
  K is **D** from will, time and histories. This also repairs CIRC1.
- **Legitimacy, criterion G** (granted scope) = the *grantor's will* about the grantee's wills: **D**.
  Criterion C (consistent with own commitments) is **D** from commitment. **Criterion W** (directed to the
  good of those governed) needs *good*: **not derivable** here (§8). Legit is therefore **C**: two
  structural parts and one normative part.
- **Readings of acts** are **D** (choice cells, §5.1). **Readings of statements** (00.PHIL1 "agree
  *that*") remain **F**, a semantic primitive. Needed only for propositional agreement.

### 5.4 Will vs evaluation: competing foundations

Can will be derived from evaluation, as "the set of best outcomes", or "outcomes above a threshold"?
- If L = the best set under u, then delegation (04.DEF3: a large L) means the leader is **indifferent**
  over a large set.
- But 04's motivating structure was a leader that *admits* outcomes it does not rank highest (delegation
  out of trust, "whom he will"). Then L ≠ best set, and will is **not** derivable from evaluation.

Can evaluation be derived from will? No: a set cannot recover a ranking.

*(Resolved in 20.REV1.)*

**08.ARG3.** Two foundations are possible and are preserved (§11):
- **F-E**: evaluation primitive; will derived as a threshold set. Delegation then means a lowered
  threshold.
- **F-W**: will (admissibility) primitive; evaluation a refinement within it.

Neither is shown superior. In F-E, 04.THM3 (priority) becomes "maximise u among outcomes above the
leader's threshold", which is the same structure.

### 5.5 Possession, exclusivity, rivalry → derived; a structural coincidence

**08.ARG4.** *Possession* (02.DEF4): i possesses g if i's choices include using or disposing of g.
This is **D** from agency. *Exclusivity*: two agents cannot both use g, i.e. their choices concerning g
are **not jointly possible**: a failure of independence of agents (H13) at those choices. So:

> **Rivalry** = linked possibilities (exclusive use) **+** opposed evaluations (03.REV2).
> **Option β, "one will"** (02 §5) = linked possibilities **+** aligned evaluations.

**08.OBS1.** The same mathematical structure, linked rather than independent possibilities,
underlies both the "one will" option and rivalry. What separates unity from rivalry *in this
respect* is the alignment of evaluations, not the shape of the possibility space. Recorded as an
observation, not a theorem. It suggests that independence vs linkage alone cannot be the
distinguishing mark of unity.

### 5.6 Restraint: two definitions found → one

04.THM3(c) defined restraint for the deferrer as *forgoing an available, preferred option*. 06.DEF2
defined it for the leader as *Next ⊊ Cap* (capable of more than left open). These differ.

**08.DEF3.** Agent i exhibits:
- **bare restraint** if its own commitment excludes some option within its capabilities;
- **costly restraint** if, in addition, some excluded option ranks above what i chooses, by i's own
  evaluation.

The deferrer's restraint in 04 is costly; the leader's in 06 is bare (no evaluation was given).
**Classification:** restraint is **D** (from Cap, commitment and, for costly, evaluation).

### 5.7 Leadership → derived; an anchor is what is needed

**08.DEF4.** Every agent has a will Lᵢ. Agent j *defers* to i on a matter if j's commitment includes
"my will on this matter stays within i's will". A **leader** on a matter is an agent to whom others
defer on it.

So leadership is **D** (from will and commitment), not primitive. Whether it is needed is answered in
§7: an **anchor** is needed, and a leader is one way to supply it.

### 5.8 The relationship [R] and its layers → composite

[R] (07.DEF1) is a conjunction of layers, each defined from more basic material: Act (now refined,
§6), Pref (evaluations), Know (information), Commit (§5.3), Trust (belief), Underst (agreement about
commitment contents). **C**, and not primitive. Its *choice* of layers is a modelling decision that
determines which restorations are possible (07.THM3).

---

## 6. Genuine agreement in act (user's challenge)

The user objects that an act lying within another's will can arise through **coincidence**,
**coercion**, **ignorance** or **independent intention**, and asks what distinguishes genuine agreement
from mere compatibility of action. The objection is **upheld**.

*(Renamed "genuine following" in 09.REV1; the joint notion is 09.DEF6.)*

**08.DEF5 (candidate conditions).** j's act x *genuinely agrees* with i's will L_i if:
- **G1 Fit:** x ∈ L_i.
- **G2 Agency:** j executes x (§5.2). It is j's own choice, not settled by others regardless of j.
- **G3 Tracking:** had i chosen a different will (across i's alternatives, all else held fixed), j's act
  would have stayed within i's resulting will. This is *interventional*: it varies i's **choice**, not
  merely the circumstances.
- **G4 Awareness:** j knows that x fits L_i.
- **G5 No duress:** G3 would still hold if every sanction i attaches to non-compliance were removed.

**08.CEX2 (each condition is needed).** Small models, one per failure:

| Fails | Case | Why the others hold |
|---|---|---|
| G1 | ordinary disagreement | — |
| G2 | **coercion**: x is settled by another's choice whatever j chooses | fit, and trivially "tracks" |
| G3 | **coincidence**: j pursues its own aim, which happens to lie in L_i. Had i willed otherwise, j would not have followed | agency, fit, awareness |
| G3 | **independent intention with a common cause**: j and i both respond to the same outside fact (two accurate clocks, 01.OPEN2). Vary i's *choice* alone and j does not follow | fit, agency, awareness; correlation without tracking |
| G4 | **ignorance**: j's act depends on L_i through a channel j does not know of (a signal it follows blindly) | fit, agency, tracking |
| G5 | **duress**: j tracks i's will only because of i's threat | fit, agency, tracking, awareness |

✔ G1–G5 are independent. Sufficiency is **not** claimed (08.OPEN3).

> **[REV] 39.REV1.** False: G4 (knowing x fits) implies G1 (knowledge is factive), so the G1 row is
> impossible. The G3 rows also lose G5. See 39 §1.

**Consequences.**
- G3's interventional form gives a first answer to **01.OPEN2** (internal vs external source of
  binding). Two clocks correlate through a common cause but do not track each other's *choices*. Genuine
  agreement tracks the other's choice.
- G5 involves j's **own evaluation** (whether compliance is ranked high without sanctions). So genuine
  agreement in act is not independent of the preference layer. It does not need *the same*
  preferences (06's P-Pref), but it needs an **endorsing** preference.
- **08.REV2 (of 06.DEF7 P-Act and 05 "agreement in act").** These defined agreement in act as G1
  alone. That is now renamed **compliance**. The independence results of 06.CEX2 hold for compliance;
  whether they hold for genuine agreement (G1–G5) is re-opened (08.OPEN4).

**08.PHIL2.** John 14:31, "that the world may know that I love the Father; and as the Father gave me
commandment, even so I do", presents compliance (G1) with a stated reason (love) rather than sanction.
Structurally that is the content of G5. This is noted as the kind of feature that 05's notion
could not express. It is not a reading of the verse.

---

## 7. The anchor phenomenon

The same structure has now appeared three times:
- 04.THM5: "each chooses whatever the other chooses";
- 06.THM7(c): "my good is your good and yours is mine" (λ = 1);
- G3 made **mutual**: each tracks the other's will.

**08.THM1 (pure mutual reference is indeterminate) [general].** Consider a system in which each
party's value (choice, good, will) is defined as a copy of the others' values and nothing else:
xᵢ = xⱼ for all i, j. Then every common assignment (all xᵢ equal to the same c) is a solution. The
system fixes **that** the values coincide, never **which** value they take. *Proof:* substitute. ∎

*(Anchor list incomplete: completed in 09.REV2.)*

**08.ARG5 (so what is necessary is an anchor, not a leader).** Determinacy requires some input that is
not itself another party's value. Candidates:
- (a) a **shared standard** computed from inputs both have (impartial rule, 05.THM7; base goods, 06.THM7(b));
- (b) **one party's will**: leadership (§5.7);
- (c) an **external** convention or fact.

Answer to the user's question: **agreement does not necessarily require a leader.** Leadership
**emerges** when the anchor is one party's will. By 05.ARG2 this is cheapest when there is no common
scale (H3) and no common knowledge of evaluations, which is exactly where (a) is unavailable.

**08.PHIL3.** In the texts studied, content appears to come from one direction: "the works which the
Father hath given me", "as my Father hath taught me". That is anchor-type (b), or an origin. Whether
the source material also exhibits a shared-standard anchor (a) is not determined here.

---

## 8. Is "good" derivable?

The user's five senses:

| Sense | Candidate structural definition | Derivable? |
|---|---|---|
| (g1) good **for** an individual | (i) its evaluation u; (ii) structural orders: more capability, more knowledge, being the executor and origin of its own acts, persistence of identity | (i) is a primitive (recognised good, g4). (ii) the orders are **definable**, but that they are *good* is a bridge principle, not derived. They also **conflict**: commitment shrinks options (Next ⊊ Cap) yet enables reliance (05.THM2) |
| (g2) good **for the relationship** | states ordered by strength of [R] (07.DEF6) | **Derivable relative to a chosen [R]**. Whether [R] itself is good is not |
| (g3) good **for the collective** | an aggregate of individual goods | With only rankings, Arrow's theorem forbids aggregation satisfying standard fairness conditions (≥ 3 outcomes; Arrow, *Social Choice and Individual Values*, 1951 **[REF?]**). With a common numerical scale (H3), sums are possible, but the scale is itself an extra input |
| (g4) what participants **recognise** as good | evaluations u | Already a primitive (F5 below). Not derived; supplied by each agent |
| (g5) **objectively** good | — | **Not derivable** (THM2) |

**08.THM2 (normative neutrality) [general, relative to 00–07].** Every notion of agreement defined so
far (sameness, compatibility, co-determination, compliance, genuine agreement G1–G5, the perfections,
covenant, breach, restoration) is defined **without** any predicate of objective goodness on outcomes.
Changing which outcomes are objectively good therefore changes none of them. G5 uses the agent's
*recognised* good (g4), not objective good.
*Proof:* inspection of the definitions. None mentions such a predicate. ∎

**Consequences.**
1. **Agreement can be structurally defined without deciding whether its object is good.**
   *Illustration (secondary example, not foundational):* Luke 23:12, "the same day Pilate and Herod were
   made friends together: for before they were at enmity between themselves". A real agreement and
   reconciliation, formed around the condemnation of Jesus. Structure without goodness.
2. Where the log *did* depend on objective good: legitimacy criterion W (06.CEX1); the desirability of
   restoration (07.ARG3); one sense of "abuse". These are **normative extensions**.
3. **08.ARG6 (two-tier theory).** The investigation now separates into:
   - **T_S (structural):** agreement, unity, distinction, commitment, covenant, breach and restoration as
     structures;
   - **T_N (normative):** T_S plus a supplied notion of objective good, needed for legitimacy (W),
     abuse, desirability, and perhaps for the brief's *love* insofar as love aims at the other's
     **objective** good rather than its recognised good.

   No primitive "good" is introduced. Whether T_N is needed for the brief's central questions is open
   (08.OPEN6).

---

## 9. Identity (user's challenge)

### 9a. Two questions that were mixed

**08.DEF6.**
- **Individuation**: what makes two entities distinct *at a time*.
- **Persistence**: what makes an entity at one time the same as an entity at another.

00.THM1 and 01.ASM1 were about individuation. 07.THM6 was about persistence. Candidates can succeed at
one and fail at the other.

### 9b. Is, possesses, does, relates

**08.DEF7.** An entity's features split into:
- what it **is** (its intrinsic character);
- what it **possesses** (the possession relation, §5.5);
- what it **does** (its choices and acts);
- how it **relates** (its relations to other entities).

**08.LING/PHIL4 (verified texts, Father–Son).** Possession is stated as shared: "All things that the
Father hath are mine" (16:15); "all mine are thine, and thine are mine" (17:10). Action is stated as
shared: "what things soever he doeth, these also doeth the Son likewise" (5:19). The texts studied
therefore do not make *possessions* or *acts* the distinguishing features. Distinguishing language is
**relational and directional**: sent/sender, "only begotten" (1:18), "proceedeth from" (15:26),
gives/receives, shows/sees. This observation motivates §9e; it is not a premise of it.

### 9c. Testing the criteria

Tests: **T1** permits change; **T2** individuates simultaneous entities; **T3** is an equivalence
relation (transitive); **T4** is non-circular (does not presuppose identity); **T5** handles fission
(one becoming two).

| Criterion | T1 change | T2 individuate | T3 transitive | T4 non-circular | T5 fission | Verdict |
|---|---|---|---|---|---|---|
| **C0 whole state** | ✘ | ✘ for indiscernibles | ✔ | ✔ | — | right for *time-slices*, wrong for persisting entities |
| **C1 label** | ✔ | ✔ | ✔ | **✘** | stipulated | a name for identity, not an account of it (user's point) |
| **C2 origin** | ✔ (the past cannot change) | ✔ if origins differ | ✔ | ✘ alone: needs continuity to trace "the thing that originated there" | ✘ two successors share one origin | **immutable** anchor, but needs continuity |
| **C3 role** | ✘ under role change | ✔ within a relation | ✔ | ✔ | — | individuation *within* a relation, not persistence |
| **C4 character** | ✘ under development | ✘ (indiscernible characters) | ✔ | ✔ | — | fails both as stated |
| **C5 continuity** (a chain of permitted changes) | ✔ | needs a separate individuation principle | ✔ if non-branching | ✔: built from slices | ✘ unless a no-branching clause is added | the only non-circular **persistence** candidate |

**08.THM3 (what C0 implies, precisely) [general].** Under C0:
- (a) nothing persists through any change;
- (b) under perfect recall, nothing persists past any observation (07.THM6);
- (c) two entities with equal states are one (00.THM1; identity of indiscernibles);
- (d) C0 coincides with **extensional equality** (02.THM1).

So C0 is exactly the right identity for **states as mathematical objects** (snapshots, time-slices) and
for a static theory. It is inappropriate for entities that persist. This is a finding about which
*category* the criterion fits, not an intuitive rejection.

**08.ARG7 (must the anchor be immutable?).** Only **origin** is immutable *automatically*, because the
past does not change (07.THM2). But origin alone cannot carry persistence (T4, T5): something must
connect the later entity to that origin, which is continuity. So a natural composite is **origin +
non-branching continuity**: origin individuates and is immutable; continuity persists through change.
Whether continuity must preserve some immutable *core* (beyond origin) is open (08.OPEN7).

**08.PHIL5.** The user's own distinctions line up with this:
- "a label may identify without constituting" corresponds to C1 failing T4;
- "origin may distinguish without explaining persistence" corresponds to C2 needing C5;
- "a role may change" and "character may develop" correspond to C3 and C4 failing T1.

### 9d. Is identity irreducible?

**08.ARG8.** Two positions are both consistent and are preserved (§11):
- **Reductive:** individuation by definable structure (§9e) plus persistence by non-branching
  continuity.
- **Primitive:** identity is basic, and labels name it.

**When is primitive identity *required*?**
- (i) when the theory must admit **distinct but indiscernible** entities (a non-rigid structure, §9e);
- (ii) when **fission** occurs and one insists there is a fact about which successor is the original.

Outside these cases the reductive account suffices. The theory is not yet committed either way.

### 9e. A theorem about relational individuation

**08.DEF8.** A *relational structure*: entities with some monadic properties and some relations. An
**automorphism** is a relabelling of the entities that preserves every property and relation. The
structure is **rigid** if its only automorphism is the identity (doing nothing).

**08.THM4 (indiscernibility under automorphism; standard model theory) [general].** If an automorphism
maps a to b, then a and b satisfy exactly the same properties definable in the structure without
naming entities. So **two entities can be told apart by the structure alone iff no automorphism maps
one to the other.**

**08.THM5 (two entities need a one-directional relation) [general].** Let a ≠ b share all monadic
properties (including how each relates to itself), and suppose they relate identically to every third
entity. If every relation between a and b is **symmetric** (R(a,b) ⇔ R(b,a)), then swapping a and b is
an automorphism, so a and b are structurally indiscernible. They become discernible as soon as some
relation holds **one way only** (R(a,b) and not R(b,a)).
*Proof.* Under the hypotheses the swap preserves every monadic property, every relation to third
parties, and every relation between a and b. If R(a,b) holds and R(b,a) does not, the swap maps a true
statement to a false one, so it is not an automorphism; and a satisfies "∃y (R(x,y) ∧ ¬R(y,x))" while b
does not. ∎

**08.THM6 (what the number of entities does and does not do) [general].**
- (a) With **one** symmetric relation and no distinguishing monadic properties, the smallest
  rigid structures with more than one entity have **6** entities: the smallest asymmetric graphs
  (Erdős & Rényi, "Asymmetric graphs", *Acta Math. Hungarica*, 1963 **[REF✓]**).
- (b) With **several** kinds of symmetric relation, **3** entities suffice. Example: a–b related by r₁,
  b–c by r₂ (r₁ ≠ r₂), a–c unrelated. b is the only entity with two relations; a is the one with an
  r₁-link only; c the one with an r₂-link only. So no non-trivial relabelling preserves the structure.
  With **2** entities this is impossible (THM5).
- (c) With **one-directional** relations, **2** entities suffice: a single edge a → b.
- (d) A one-directional relation can **fail** to individuate when it is cyclic. a → b → c → a has a
  rotation automorphism, so all three are structurally alike. A rigid one-directional structure on three
  entities is, e.g., a → b, a → c, b → c.

*Proof.* (a) by the cited result. (b) and (d) by checking the permutations of three entities. (c) as THM5. ∎

**Interpretation, restricted to what follows.**
1. If distinction is to be **grounded in relations** (not bare labels), and the entities share all
   possessions and acts (§9b), then distinction needs either **one-directional** relations or
   **several different kinds** of symmetric relation, together with at least three entities.
2. **The number three is not forced.** With one-directional relations two suffice. Three is minimal
   only for individuation by *different symmetric* relations; six for a single symmetric relation.
   Which regime applies depends on what relations the theory admits. This is recorded because the user
   asked that any significance of number emerge from the mathematics, if it has any.
   *(Qualified in 10.REV2: irreflexive symmetric relations ground numerical distinctness.)*
3. **Symmetric relations express unity; they cannot express distinction between two.** In the texts:
   mutual indwelling ("I in thee"), mutual possession (17:10), mutual knowledge (10:15) and love in both
   directions (3:35, 14:31) are symmetric. Sending, giving, showing and "proceeding from" are
   directional. Structurally, THM5 says only the latter kind *can* distinguish two who share
   everything else. This is a theorem about structures plus a classification of the textual relations.
   It is not a claim about what the texts mean.
4. This connects to 03.THM1 (equal and greater need two relations) and 01.THM5 (authority is extra data
   beyond the symmetric determination order). A **directional** relation keeps appearing as the carrier
   of distinction. Since 03.THM1, it need not carry rank.

---

## 10. Audit of secondary examples (scope instruction)

| Secondary passage | Used in | Did it set a foundation? |
|---|---|---|
| John 3:29–30 (John the Baptist) | 03.REV2 (rivalry needs exclusivity + opposed evaluations) | No. The claim is mathematical and stands without it; the text was a prompt. Flagged |
| Lev 19:18; Mark 12:31; Phil 2:3–4 | 05.PHIL4 | No. Echoes recorded *after* 05.THM6 |
| Mark 13:33–35 | 05.LING1 | No. Context of 13:32, a primary (Father–Son) passage |
| Luke 15 | 06.PHIL2, 07.PHIL1, 07.LING2 | No. Illustrations |
| Genesis 45, 50 (Joseph) | 07.PHIL2; **07.OPEN5** | 07.PHIL2: illustration. **07.OPEN5 (three-party breach) was motivated by Joseph and is withdrawn as a research direction** (user instruction) |
| Jer 31:34; Isa 43:25; 2 Cor 5; Rom 5; Heb 6, 12; Matt 5, 12, 18; Luke 7:47 | 07 | No. Illustrations of structures defined independently |
| Luke 23:12 | 08 §8 | Illustration of THM2 only |

**Finding:** no foundation in 00–08 depends on a secondary example.

---

## 11. Competing foundations (preserved, not decided)

| Fork | Option 1 | Option 2 | What decides it |
|---|---|---|---|
| Possibility | **F-γ**: branching structure *with* independence of agents. Source derivable (§5.2) | **F-β**: linked possibilities allowed. Source primitive or undefined (04.THM2) | whether "one will" in the β sense is to be representable |
| Will vs evaluation | **F-E**: evaluation primitive, will derived | **F-W**: will primitive, evaluation refines | whether delegation is indifference or trust (§5.4) |
| Identity | **reductive**: rigid structure + continuity | **primitive** | whether indiscernible distinct entities, or fission, must be admitted (§9d) |
| Normativity | **T_S** only | **T_N** = T_S + supplied objective good | whether the central questions need objective good (08.OPEN6) |

---

*(Updated in 18 §2.)*

## 12. A provisional core (to be tested, not adopted)

If the reductions above survive checking, the primitives needed are:

| | Primitive | Status |
|---|---|---|
| P1 | **Branching possibilities** (moments, histories, time) | F; replaces six earlier primitives |
| P2 | **Agents at a moment**, with **choice partitions** | F; agency |
| P3 | **Information partitions** (and belief sets, if false belief is needed) | F; standard |
| P4 | **Evaluation** (F-E) **or** **will** (F-W) | F; one of the two |
| P5 | **Semantics of statements** | F, but needed only for agreement-*that* |
| P6 | **Persistence**: continuity relation (reductive) or primitive identity | open |
| (P7) | **Objective good** | T_N only; not in the structural core |

**Derived (claimed, mostly sketched):** execution, origin, authorisation, coercion, duress; commitment,
faithfulness, covenant, breach, forgiveness-as-non-imputation; restraint (bare and costly); deference,
leadership, authority, power, Cap, Next, Legit (G, C); possession, exclusivity, rivalry; sameness,
compatibility, co-determination, compliance, genuine agreement (G1–G5); perfections; [R] and layers;
restoration; individuation by structure (THM4–6).

**Status warning.** The reductions in §5 are mostly **arguments** (ARG1–ARG4), not proofs. Each needs a
precise statement inside the branching structure before the core can be called established. The
earlier results proved in simpler settings (01–07) must be re-derived there to confirm they survive.

---

## 13. Revisions

- **08.REV1**: 04.THM1 ("joint sourcing forced") withdrawn; Src split into execution, origin and
  authorisation (§5.2).
- **08.REV2**: "agreement in act" (05, 06.DEF7 P-Act) renamed **compliance**; genuine agreement in act
  needs G1–G5 (§6).
- **08.REV3**: 05.DEF6 / 06.DEF2 circularity (CIRC1) repaired via commitment as second-order will +
  faithfulness (§5.3).
- **08.REV4**: two definitions of restraint unified as bare and costly (§5.6).
- **08.REV5**: 07.OPEN5 (three-party breach) withdrawn as a direction.
- **08.REV6**: identity questions split into individuation and persistence; 07.THM6 re-read as a result
  about C0 (§9).
- **08.REV7**: 01.OPEN2 (internal vs external source) partly answered by interventional tracking (G3).

## 14. Open questions

- *(08.OPEN1 answered in 14.REV4; P2 amended with act types in 14.REV3; the possibility fork becomes a condition, 14.REV1.)*
- **08.OPEN1** Check ARG1: do all six possibility primitives reduce to the branching structure without
  loss?
- *(08.OPEN2: a third option, independent acts with linked wills, in 12.REV2.)*
- **08.OPEN2** State independence of agents precisely, and decide whether the β-foundation is worth
  keeping. What does β express that F-γ cannot?
- **08.OPEN3** Are G1–G5 *sufficient* for genuine agreement? Search for a counterexample satisfying all
  five.
- **08.OPEN4** Re-run 06's independence analysis with genuine agreement in place of compliance.
- *(08.OPEN5 answered in 20.REV1: both roles are needed, made of one material.)*
- **08.OPEN5** F-E vs F-W: is there a case only one of them can represent?
- **08.OPEN6** *([REV] answered in 86: covenant T_S (argued; 91.REV9); unity neutral; love splits. 86.ARG1 separates
  T_N(good), as here, from 67's T_N(obl).)* Do the brief's central questions (unity, love, covenant) require T_N, or can they be
  answered in T_S?
- **08.OPEN7** *([REV] 81.PHIL3: an injective preserved core suffices; origin cannot serve in the tree.)* Must continuity preserve an immutable core beyond origin? What, if anything, is the core?
- **08.OPEN8** The directional relations that individuate (§9e): must they be **rigid**, and must they be
  free of rank (03.THM1)? What structure must the directional relations have for distinction without
  division?
- *(08.OPEN9 answered in 15.REV3.)*
- **08.OPEN9** Re-derive the main results of 01–07 in the branching structure (P1–P3), to confirm which
  survive.
- **08.OPEN10** Forgiveness (07.CONJ1) and restoration: deferred until the core is settled (user
  instruction).
