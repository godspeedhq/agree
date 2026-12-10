# 57 — Synthesis: what stages 00–56 establish

*Stage 57. Date: 2026-12-10. Written at the user's request (phase chosen after stage 56).*

This stage adds **no new results**. It gathers what the log has established, what it has withdrawn
and why, and what remains open. Every claim points to the stage where it is established. Where this
summary and a stage disagree, the stage governs.

---

## 1. What the investigation is

The question: **what is it for distinct parties to agree?** The inspiration is Scripture's account of
the Father, Son and Holy Spirit, read in the KJV with the Greek and Hebrew where wording matters
(03, 04). The investigation is **not theology** and not a proof about the Trinity:
- the texts raise the questions. No foundation rests on a secondary passage (08 §10). The one
  result that turned a primary text into a hypothesis was withdrawn (04.THM1, 08.REV1);
- observations about wording are tagged [LING], and interpretations [PHIL];
- no significance is given to the number three unless the mathematics forces it. In general it
  does not. In one regime (several kinds of symmetric relation, 08.THM6(b)) three is the minimum;
  this is recorded, not interpreted.

The method:
- define precisely;
- prove, or give a counterexample;
- record every revision instead of rewriting;
- check by machine what can be checked. There are now 193 theorems in Lean, with no gaps and only
  standard logical axioms (see `lean/`).

## 2. The picture, in twelve parts

**(1) Agreement of wills is overlap.** Each party has a will: the set of outcomes it accepts. The
wills **agree** when some outcome is acceptable to all, i.e. the agreement set A(P) is not empty
(09.DEF1–2). This notion treats every party alike. Pairwise agreement does not give agreement of the
whole: three parties can agree in every pair and still have no outcome all accept (00.CEX1, 11.COR1
✓L).

**(2) Agreement is not deciding, and needs no leader.** Agreement (overlap), selection (picking one
outcome) and coordination (acting so the pick happens) are different problems (09.DEF4). Leaders help
with the second and third, not the first.
- A rule that treats parties alike has no **direct** leader (09.THM3 ✓L). For leaders by
  deference, see (3).
- With at least two options, no rule can treat options alike and always pick exactly one
  (17.THM1 ✓L, strengthened in 24.REV2; 10.THM8 ✓L is the two-party form with anonymity). Anonymity
  is not needed, so this holds even for one party: tie-breaking is not a problem of plurality
  (17.COR1).
- Each way out drops one condition (26.THM6, on paper, importing Arrow and Fishburn):
  - deferral (not always deciding);
  - a default (options not treated alike);
  - a lottery (not deterministic);
  - letting one party's will count differently (a leader).

  Discretion covers only what the agreement leaves open (26.THM5 ✓L).

**(3) Leadership, rank and authority are derived and come apart.**
- A leader is someone whose will alone makes a difference. There are two kinds:
  - **direct**: the rule singles it out;
  - **by deference**: others' wills follow it (39.DEF1).
- An even-handed rule rules out the first (09.THM3 ✓L). Symmetric dependence rules out the second
  (40.THM1, 40.COR1 ✓L). 40.COR1 needs the symmetries to reach every free party, and at least two
  free parties. So a leader needs an asymmetry, in the rule or in who follows whom.
- A **partial** asymmetry suffices. An even-handed quota rule can still have a leader by deference
  (55.THM1 ✓L, a model).
- Rank, authority (as commitment), leadership and the flow of information are independent of one
  another (48 ✓L). This holds by construction, since the relations are free data (56.NOTE1).
  One-sided authority, rank and leadership each give a direction (48.THM1, two parties).
- Mutual authority without anything else fixes nothing: it is "agree with each other" with no content
  (10.THM2 ✓L).
- More generally, pure mutual reference is indeterminate. Content must be anchored (08.THM1, 06.THM7,
  09.REV2):
  - in a shared standard;
  - in a common source;
  - in one party;
  - in an external convention or fact;
  - in content distributed among the parties, which is how ordinary leaderless agreement gets its
    content.

**(4) Will and evaluation are different, and both are needed.**
- What one accepts (will) and what one prefers (evaluation) are two roles of the same material
  (20.THM4 ✓L, 25.THM3). Neither is definable from the other (25.THM1 ✓L).
- Accepting less than one prefers, i.e. costly restraint, needs both (20.THM1 ✓L, 20.THM3).
- The capacity to commit is not definable from the rest (29.THM3 ✓L).

**(5) Acting together has structure beyond agreeing.**
- Genuine joint agreement (09.DEF6, 16.DEF1) asks for:
  - fit;
  - agency;
  - responsiveness, where each party's will makes a difference to another's act (J3′);
  - knowledge;
  - no duress.
- Being alike is not acting together: parties can **coincide** without acting **jointly** (16.CEX1,
  16.PHIL3).
  - The version with the same values and the same knowledge is row N3′ of 43.TAB1. It is argued,
    not yet built (43.OPEN1).
  - Searle's picnickers themselves differ in values (39.REV5).
- Joint agreement has levels: outcome, joint action, commitment, mutual support, preserving the
  relationship. These are independent except for three definitional links (54 ✓L, 56).

**(6) Common knowledge is not part of agreement, but it is often forced.**
- Two parties can genuinely agree, each knowing it worked, without its being common knowledge. This
  needs each to know something the other doesn't (43.THM1 ✓L).
- With equal information, or when one party knows no more than the others, it is automatic (39.THM2
  ✓L).
- Intentions of the form "I will if I know you will" force common knowledge, all or none (33.THM3,
  36.THM1 ✓L). Over channels that can lose messages, they can never form (46 ✓L). They need a
  **public event**.
- Even then, "nobody intends" is always also consistent. Something must select the solution (33.THM4,
  Velleman's worry made exact).
- With "if I'm fairly sure", they can form over a lossy channel, but only if at least one party
  accepts confidence at most (1 − ε)/(2 − ε) (49 ✓L). This is in the messenger model, for intentions
  that start only after the first message arrives. Otherwise the threshold can be higher (56.REV1).

**(7) Freedom, and necessary agreement.**
- Modelled as a branching tree of possible histories with agents' choices (14), the condition that
  agents' choices are independent (IA) makes every combination of plans achievable (14.THM2 ✓L).
  - Without chance branching (nature), IA is also necessary (32.THM2 ✓L).
  - Nature can rescue plans where IA fails (32.CEX1 ✓L).
  - For plans that must succeed whatever nature does, IA at every node is exact (38.THM1 ✓L).

  These results are for discrete trees with finite histories. Their analogue for endless histories
  holds (50.THM2 ✓L); with nature there, it is argued only (56.REV1).
- Under IA, agreement **in act** that cannot fail is possible only as non-interference (15.THM2 ✓L).
- So agreement that is necessary on a contested matter must live in the wills, or in a common
  content, or IA must fail (23.THM6).
- Agreement of wills that cannot fail is coherent alongside free acts and differing preferences, and
  it is **not identity** (20.THM5, 30.THM1, 30.PHIL2). It has a cost: no participant is free to
  change the shared will alone (21.THM3).

**(8) Possible disagreement and meaningful agreement.**
- "Could they have disagreed?" splits into two independent axes, wills and acts. Each has one
  internal link, and preference is independent of both (44 ✓L).
- "Is the agreement meaningful?" splits the same way:
  - **meaning as exclusion**: it rules something out, could have failed, was achieved, or cost
    something. These are linked in a hierarchy (45 ✓L). This holds at one moment with wills fixed;
    if wills can change, M5 ⇒ M1 fails (47.REV1).
  - **meaning as news**: it tells an observer something.
- Some senses need disagreement to have been possible; others do not (30.THM3, 45).

**(9) Unity, identity and agreement are different things.**
- Being bound together is not being one. Two parties can be perfectly co-determined and opposed
  (01.CEX2 ✓L).
- Unity (forming a whole) is independent of agreement (23.THM2). The user decided that "unity" and
  "aligned unity" are both kept (51).
- Identity is relative to a matter (23.THM3). For distinct parties to be **told apart by their
  structure**, some structural difference is needed, such as a one-way or irreflexive relation
  (08.THM5, 10.THM7, 30.THM1). The alternative is primitive distinctness (parties given by index),
  which the log assumes (01.ASM1) and keeps open (25.OPEN1).

**(10) Local and collective agreement.**
- For overlapping groups, checking agreement group by group guarantees a joint outcome **exactly
  when** the pattern of overlaps is tree-like. The sources:
  - 28.COR1: a finite proof sketch;
  - 41.THM0: the embedding is argued, and the characterisation of tree-like patterns is imported
    from BFMY. Only the gadgets are ✓L. *([REV] 61: the embedding is now ✓L too.)*
- Otherwise some wills pass every local check and admit nothing at all, even with yes/no choices
  (42, 47).
- Endless chains of groups still glue (50 ✓L).

**(11) Roles of a source.** Carrying something out, making the difference, and authorising it are
distinct (08.DEF2). Carrying out without making the difference requires overdetermination (53 ✓L,
56.CEX1). Selection and facilitation are kinds of execution (37 ✓L).

**(12) Breach and restoration (structural side only).**
- Restoration is always forward: no moment recurs (07, 15.THM3).
- A relationship defined by an unbroken record cannot be restored (07.THM3).
- A breach needs a broken commitment; otherwise it is only a divergence (13.REV3).
- Restoring every pair does not restore the whole (13.THM5).
- The moral side, forgiveness included, is **deferred** by the user (07.CONJ1).

## 3. What was withdrawn, and what it taught

**Main withdrawals:**
- 04.THM1 (joint sourcing forced): withdrawn (08.REV1).
- 14.CEX1: withdrawn (32.REV1).
- 23.THM1: false without party-neutral outcomes (24.REV3 ✓L).
- 26.THM1's selection row was execution in disguise (37.REV1).
- Every independence table written in words (06, 08, 09, 11, 16, 23/30) contradicted its own
  definitions somewhere, or claimed too much "independence" (39). All were rebuilt (43–54), except 06.CEX3
  and the non-central rows of 16.CEX4, which are argued only (56.REV1). Two
  missed a positive link: equal information forces common knowledge; contingency implies
  informativeness.
- In the later audits (47, 56), several proofs and summaries outran what was proved. One proof had a
  real hole (42.THM2, repaired in 47.THM3).

**Lessons, now standing practice:**
1. Build every model at least once; descriptions in words fail (39.ARG3, 54.ARG2).
2. Show that every conditional clause in a witness actually fires (47.ARG1).
3. After refining a construction, recheck every argument that reused the old one (47.ARG1).
4. Each plain-language claim names the theorem it rests on, with that theorem's scope (56.ARG1).
5. Machine checking mostly exposes **hidden hypotheses**: finiteness, non-emptiness,
   party-neutrality, two agents vs many (24, 31, 56).

## 4. What the theory rests on

There are five irreducible roles: branching and time, choice, information, will, and evaluation. All
are carried on one material (sets of histories), and each is backed by a pair of situations it alone
can tell apart (25; DEPENDENCIES §1). Further:
- shared wills are needed under some interpretations only (19, 22);
- persistence and plurality of parties are **assumed** (P6);
- propositions are coarse (P5);
- whether there is an objective good beyond commitments is a fork kept open (T_S / T_N);
- no small, stable core is declared (DEPENDENCIES §10).

## 5. What remains open

**Kept open by instruction:**
- the three "one will" choices JC, JO and DW (19, 22);
- T_S vs T_N;
- which reading of "meaningful";
- forgiveness and the moral side of restoration (deferred).

**Mathematical:**
- histories with limit moments (32.OPEN3); *([REV] answered in 62, ✓L in 71.)*
- a temporal model of commitment and covenant (06.CEX3 argued only; 54.REV2);
- formalising the cyclic-pattern embedding (47.OPEN1); *([REV] done in 61.)*
- difference-making with infinitely many parties (24.OPEN1);
- sufficiency of J1–J6 (16.OPEN1);
- building rows N1′, N3′ and N4′ of 43.TAB1 (43.OPEN1);
- robust realisation with nature on endless histories (50.OPEN1, argued only).

**Philosophical:**
- whether agreement must be transparent (33.PHIL1);
- whether the motivating relationships run on knowledge or belief (35.PHIL1);
- whether distinctness through relations alone is real distinctness (10.PHIL2, 30.OPEN2);
- whether persistence is derivable (25.OPEN1).

## 6. Bearing on the inspiration (structural observations only)

These are [PHIL] observations about which **structures are coherent**. They are not claims about God
or about the texts' meaning.
- "One will" admits several precise readings that the mathematics keeps apart (02, 12, 19, 22):
  - necessary coincidence of distinct wills;
  - a shared will with joint content;
  - a common source.

  - Each is coherent. The differences found so far, relative to the notions of 00–18, are specific
    (19.THM4; 22.THM1, by inspection).
  - In an even-handed model with determinate content, necessary coincidence holds only if the
    wills come from a common source (12.COR2). There, the first and third readings meet.
- Necessary agreement of will together with distinct parties, free acts and differing preferences is
  **coherent** and is **not identity** (20.THM5, 30.THM1, 30.PHIL2). Its cost: no one is free to
  change the shared will alone (21.THM3). Distinctness then needs some
  structural difference, possibly only a relation (08.THM5, 10.THM7).
- "Equal" alongside "greater" needs two different relations (03.THM1). Equal standing is compatible
  with asymmetric roles (26.THM4 ✓L).
- Authority can be scoped, conditional and restrained (26.THM3, 06.THM1–4). When one party relies on
  another with a lag, guaranteed fit requires the relied-upon party to be committed, whoever holds
  authority (09.THM5, a model). 06.THM3 calls this a constraint, not necessarily a restraint.
- Agreement without any leader is the default notion (09), and leadership, where it exists, comes
  from an asymmetry (40, 55).
- Whether any of these structures describes the relationships in the source texts is **not** a
  question the mathematics answers (12, 30, 33.PHIL1).

## 7. How to read the log

- **Start here**, then the glossary (`GLOSSARY.md`).
- The dependency map (`DEPENDENCIES.md`) gives each result with what it rests on.
- Stages 00–08 lay foundations and the text work.
- 09–31 build the theory.
- 32–56 test it: Lean, audits, rebuilds.
- Results marked ✓L are machine-checked; the Lean names are in `lean/README.md`. Everything else is a
  proof on paper, an argument, or a conjecture, and is tagged as such.

---

**57.REV1 (after an independent check of every citation, same day).**
- **Three citation errors corrected:**
  - 26.THM6 is not machine-checked;
  - "any leader comes from an asymmetry" rests on 09.THM3, 40.THM1 and 40.COR1, not 55.THM1;
  - the irreducibility of will and evaluation is 25.THM1, not 20.THM4.
- **About a dozen claims narrowed to their theorems' scope:**
  - "direct" leader;
  - 17.THM1 needs two options and no anonymity;
  - the four exits;
  - authority as commitment;
  - the full anchor list (09.REV2);
  - N3′ unbuilt;
  - 49's scope;
  - "exactly" only without nature;
  - structural vs primitive distinctness;
  - 28.COR1 and 41.THM0 only partly machine-checked;
  - two tables still argued only;
  - 08 §10 and 08.THM6(b);
  - 19.THM4 relative to 00–18;
  - 09.THM5 descriptive, not normative.
- **Added:**
  - 12.COR2 and 21.THM3 (the cost of necessary one will), which the first draft left out and which
    weigh against a one-sided reading of §6;
  - 45's scope;
  - 43.OPEN1 and 50.OPEN1.
