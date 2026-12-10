# 07 — Breach and restoration

*Stage 7. Date: 2026-12-09.*

> **Plain-language summary** *(added in stage 08; the original text below is unchanged)*
>
> After a breach, restoration is always *forward*, never a return to the earlier state, because memory remains. A relationship defined by an unbroken record can never be restored; one defined by present commitments can. Forgiveness can be read as choosing not to let the future depend on the past. One party cannot complete the restoration of a relationship damaged on both sides, though it can make restoration possible. Identity must rest on something the change does not touch. *Example:* after a betrayal, trust of the form "he cannot" is gone for good; trust of the form "he will not" can be rebuilt.

**Questions (user, plus 05.OPEN5).**
1. What exactly is broken in a breach?
2. Can agreement break without the relationship breaking?
3. Can restoration occur without returning to the original state?
4. Can one participant restore unilaterally?
5. Does restoration require acknowledgement?
6. Can restoration preserve identity while changing the participants?
7. What must survive a breach for restoration to remain possible?
8. Can a breach be irreversible?
9. Can a restored relationship be stronger than the original?
10. Restoration is not assumed to be desirable or possible.

Conclusions are labelled **[general]** (they follow from the meaning of the terms once defined) or
**[model]** (they depend on named assumptions).

---

## 1. Setting

**07.DEF1 (layered relationship over time).** Two agents A, B; times T = {0, 1, 2, …}. The *state* at
t is σₜ = (c_A, c_B, h), where:
- each agent's *component* cᵢ holds what belongs to that agent: its evaluation uᵢ, its commitment
  Kᵢ (the acts it has bound itself to stay within, 05.DEF6), its beliefs about the other (in
  particular its *trust* that the other will stay within its commitment), and its *policy* (how it
  acts and how it revises beliefs);
- h is the *history* of acts so far.

A *relationship* is a property of states: a set **[R]** of states, given as a conjunction of
**layers**, the dimensions of 06 §3 plus trust:
- Act: acts agree;
- Pref: preferences agree;
- Know: knowledge is equal;
- Commit: commitments are in force;
- Trust: each believes the other committed;
- Underst: the parties share an understanding of what the commitments are.

**07.ASM1 (perfect recall).** No agent forgets what it has observed. *This is the assumption on which
the most important results depend. §6 examines dropping it.*

**07.ASM2 (ownership).** Each agent's component changes only through that agent's own moves. Those
moves may respond to evidence, according to the agent's policy.

*(Refined in 13.REV3: breach needs a broken commitment, otherwise divergence. Results re-examined in 13 §2.)*

**07.DEF2 (breach).** A *breach* at t is the failure at t of a layer that held at t−1, where some
participant is among the sources of the failure (04.DEF1). A failure with no participant as source
(misinformation from outside, accident) is a *failure*, not a breach.

**07.DEF3 (restoration).** After a breach at t, *restoration* at t′ > t means σ_{t′} ∈ [R] again.
Note: this is re-entering the **set** [R], not returning to the **state** σ_{t−1}.

---

## 2. What is broken (Q1) and agreement vs relationship (Q2)

**07.ARG1 (Q1).** "What is broken" is the set of layers that changed from holding to failing. Because
the layers are independent (06.CEX2–3), different breaches break different things. The most
important distinction is between:
- an **act-breach**: an act outside agreement, with commitments intact (e.g. honest error); and
- a **commitment-breach**: an agent acts outside its *own* commitment Kᵢ.

A commitment-breach has a characteristic secondary effect on the *other* party's component *([REV]
60.ARG3: only if observed and the other's beliefs respond to evidence)*:

**07.THM1 (a breach reveals a capability) [general, given ASM1].** If B observes A act outside K_A at
time t, then at every later time B knows that acting outside K_A is within A's capabilities (06.DEF2).
*Proof:* what is actual is possible; by perfect recall the observation is never lost. ∎

So a commitment-breach permanently changes the *other* party's knowledge: from "A will not" (or "A
cannot") to "A **can**". With 06.THM4:
- if B's trust was that A **cannot** breach (an intrinsic constraint), that belief is refuted for
  ever. Strictly, there never was an intrinsic constraint; the trust was misplaced;
- if B's trust was that A **will not** breach (voluntary restraint), it is shaken but **can** be
  re-established, since "A can but will not" is consistent with B's new knowledge.

**07.CEX1 (Q2: agreement breaks, relationship holds).** A acts outside the leader's will because of
false information supplied by a third party. Act fails; A's commitment, B's trust and shared
understanding all remain. By DEF2 this is a failure, not even a breach. ✔

**07.CEX2 (Q2, converse: relationship breaks, agreement holds).** A privately abandons its commitment
(widens its own Next) but has not yet acted differently. Act holds; Commit fails. B's trust now holds
but is false (05.THM8, case "R breached while believed held"). ✔

**Answer to Q2 [general]:** yes, in both directions. Agreement in act and the relationship are
different layers.

---

## 3. Restoration is never a return (Q3)

*(Split in 15.REV2 into a structural part, no moment recurs, and a memory-dependent part.)*

**07.THM2 [general, given ASM1].** After any breach, no later state equals any state before it.
*Proof:* the history at any later time contains the breach event; histories before it do not. ∎

**Answer to Q3:** restoration *always* occurs without returning to the original state, under
perfect recall. It is always **forward**: into [R], by a different route, to a different point.

**07.THM3 (history-dependent relationships cannot be restored) [general].** If the definition of
[R] includes a condition on the past, such as "no breach has ever occurred" or "B believes A cannot
breach", then after a breach [R] is unreachable at every later time.
*Proof:*
- The first condition is false at every later time, because histories only grow.
- The second fails because of THM1: B now knows A can breach, so B cannot rationally believe A
  cannot. ∎

This is perhaps the most consequential result of the stage. Whether a relationship can be restored
depends on **how it is defined**:
- defined by an **unbroken record**, it is irrecoverable once broken;
- defined by **present commitments and present trust**, it is restorable if those can be
  re-established.

**07.LING1.** Jeremiah 31:34: "for I will forgive their iniquity, and I will remember their sin no
more". Hebrew: אֶסְלַח (*eslach*, qal imperfect 1st sing., "I will forgive") … לֹא אֶזְכָּר (*lo ezkor*,
qal imperfect 1st sing., "I will not remember"). Verified against OSHB/WLC. Not-remembering is
grammatically an act of the speaker. Isaiah 43:25: "I, even I, am he that blotteth out thy
transgressions **for mine own sake**, and will not remember thy sins." 2 Corinthians 5:19: "not
imputing their trespasses unto them" (μὴ λογιζόμενος, "not reckoning, not counting"). The lexical range
of זכר ("remember") is broader than recall; that range is not resolved here.

**07.ARG2 (two structural readings of "not remembering").** Given THM2–3, a relationship can survive a
breach only if its defining condition does not require an unblemished past. "Not remembering" admits
two structural readings:
- (a) **Forgetting**: dropping perfect recall. The injured party's information coarsens.
- (b) **Non-imputation**: the knowledge remains, but the injured party binds its own future policy
  *not to condition* the relationship, or its acts, on the breach.

(b) is a **self-restriction of one's own future policy that makes the other's renewed reliance
possible**, which is exactly the candidate definition of covenant in 05.DEF6, made here by the
*injured* party.

**07.CONJ1.** *Forgiveness* (reading (b)) and the *restraint of authority* (05.THM2, 06.THM2) are the
same structure: a voluntary restriction on one's own future that makes another's reliance safe. If
right, forgiveness is not a new primitive. It is covenant, offered by the injured party, concerning
the past.

---

## 4. Who can restore? (Q4) Is acknowledgement needed? (Q5)

**07.DEF4.** A can *unilaterally restore* if some sequence of A's moves alone, with B's policy as it
stands, reaches [R]. A *enables* restoration if, after A's moves, [R] is reachable by B's moves alone.

**07.THM4 [model, ASM2].**
- (a) If some failing layer depends on B's component, and B's policy does not change it in
  response to any evidence A can produce, A cannot unilaterally restore.
- (b) If B's revision policy *does* respond to evidence A can produce (B can be persuaded), then
  restoration that looks unilateral by A in fact runs **through B's standing disposition**. That
  disposition is B's contribution, made in advance.
- (c) If [R] requires layers in **both** components, and both have failed, then neither party can
  complete restoration alone. Each can **enable** it by restoring its own layers.

*Proof:* by ASM2, a component changes only through its owner's moves (which may respond to
evidence). (a)–(c) follow by cases. ∎

**Answer to Q4:** a relationship whose layers belong to one party can be restored unilaterally. A
mutual relationship damaged on both sides cannot be completed unilaterally. Either party can enable
it, but completion needs the other. The injured party can restore its own layers (non-imputation,
renewed trust) without the breacher. That is an **offer**, not a restoration.

**07.PHIL1 (texts; verified KJV/SBLGNT).**
- **Luke 15.** The father "saw him… had compassion, and ran, and fell on his neck" (15:20) *before*
  the son's confession (15:21): enablement from the father's side. The son had "came to himself" (εἰς
  ἑαυτὸν… ἐλθών, 15:17), arisen and come: the son's own moves. The elder son "would not go in" and the
  father "came… out, and intreated him" (15:28). Enablement is offered and completion is left with
  him; the text does not say whether he went in.
- **Reconciliation, both ways.** Romans 5:10: "when we were enemies, we were reconciled"
  (κατηλλάγημεν, aorist passive): stated as accomplished while one side is in enmity. 2 Corinthians 5:20:
  "be ye reconciled" (καταλλάγητε, aorist passive imperative): an appeal to the other side. In model
  terms these correspond to *enablement completed* and *completion requested*. This is a structural
  correspondence, not an interpretation.
- **Matthew 5:23–24**: the one who remembers "thy brother hath ought against thee" goes first.
  **Matthew 18:15–17**: "if he shall hear thee, thou hast gained thy brother", with escalation if not,
  ending "let him be unto thee as an heathen man". The text itself allows that restoration may fail.

**07.DEF5.** Commitments have *contents*: K_A as A understands it, K_A^B as B understands it. Suppose a
past act *a* is counted by B as a breach (a ∉ K_A^B).
- *Retrospective acknowledgement*: A accepts that *a* violated the commitment.
- *Prospective acceptance*: A accepts that acts of *a*'s type are excluded from now on.

**07.THM5 [general].**
- (a) Agreement about the **history** (whether *a* was a breach) holds after the breach iff A
  acknowledges retrospectively, or B reclassifies *a* as no breach.
- (b) Shared understanding of the **current** commitment is restorable **without** retrospective
  acknowledgement: it needs only prospective acceptance by A of a commitment K′ that both understand
  alike.
- (c) If A neither acknowledges nor accepts prospectively, then A's and B's understandings of the
  commitment still differ on *a*'s type. B's trust that A will avoid *a*-type acts then has no basis in
  A's commitment.

*Proof:* (a) and (c) by definition of agreement on a proposition. (b): the current shared
understanding concerns only K′. ∎

**Answer to Q5:**
- Restoring agreement about **what happened** requires acknowledgement, or reinterpretation by the
  injured party.
- Restoring the **current** relationship logically requires only *prospective* acceptance.
- Retrospective acknowledgement is not logically required there. A refusal to acknowledge may still
  be *evidence* against the stability of A's commitments; that is a matter of credibility, not logic,
  and is **[model]**-dependent.

**07.PHIL2 (Joseph: Genesis 45 and 50, verified).**
- 45:4–5: "I am Joseph your brother, whom ye sold into Egypt. Now therefore be not grieved… for God did
  send me before you". The breach is named, and its significance reinterpreted.
- 50:15: when "their father was dead", the brothers said "Joseph will peradventure hate us".
  Seventeen years of restored acts (Act layer) had **not** restored their trust layer. They had
  attributed Joseph's restraint to an external source, their father, and expected it to end when that
  source was gone.
- 50:17: they acknowledge, "they did unto thee evil", and "Joseph wept".
- 50:19–21: "am I in the place of God? But as for you, ye thought evil against me; but God meant it unto
  good… I will nourish you". Joseph does not deny the breach. He states his own commitment in his own
  name.

Structurally, this one narrative instantiates:
- layer independence (06.CEX2; 05.THM8);
- the dependence of trust on the attributed **source** of restraint (04.DEF1; 06.THM4: restraint
  believed to come from an external source is not trusted to survive that source's removal);
- THM5: acknowledgement of history *and* a renewed prospective commitment.

---

## 5. Identity through restoration (Q6)

**07.THM6 [general, given ASM1].** If an agent's identity over time is the sameness of its *whole*
component (dispositions, beliefs, memory), then no agent passes through a breach with its identity
intact. Its memory differs (THM2). So any restoration "with the same participants" requires an
identity criterion **coarser than the whole state**. *Proof:* immediate from THM2. ∎

This is 00.THM1 reappearing in time. There, distinction required identity to rest on something the
agreement does not touch. Here, persistence requires identity to rest on something the breach and
restoration do not touch. Candidates: index (01.ASM1, cheap); origin and relations of origin; role
in the relationship; a persisting core of dispositions.

**07.LING2 / PHIL3.**
- Luke 15:24: "this my son was dead, and is alive again; he was lost, and is found". The identity
  ("this my son") is asserted across a total change of state ("dead… alive").
- The son proposed a changed identity-in-relation: "make me as one of thy hired servants" (15:19). It
  is not spoken in 15:21 in either the KJV or SBLGNT (other manuscripts not checked). The father
  restores the original role (robe, ring).
- 2 Corinthians 5:17: "if any man be in Christ, he is a new creature". The Greek εἴ τις ἐν Χριστῷ, καινὴ
  κτίσις has **no verb and no "he is"**; the KJV supplies them. So the grammar does not settle whether
  the same subject persists as "new" or whether "new creation" names something broader.

**Answer to Q6 [general]:** yes, but **only** under an identity criterion that is not the full state.
Which criterion is right is not a mathematical question. The mathematics establishes that *some*
anchor outside the changing state is **necessary**.

---

## 6. What must survive; irreversibility (Q7, Q8)

**07.THM7 [general].** Restoration is possible iff [R] is reachable from the post-breach state, by the
participants' moves, under their policies. *Proof:* definition. ∎

THM7 is empty on its own. Its content is in what reachability needs. Each item below is **necessary**:
a counterexample shows restoration impossible without it.

| Must survive | Counterexample without it |
|---|---|
| (S1) the participants (as identified by the anchor of §5) | a participant ceases to exist: no state has both |
| (S2) the breacher's **capability to recommit** | the breacher's Cap no longer contains committed states: Commit is unreachable |
| (S3) the injured party's **capacity to revise** trust and policy | a "never again" policy (grim trigger, as in repeated-game theory **[REF?]**) makes Trust absorbing |
| (S4) a **channel** between them | without communication, prospective acceptance (THM5b) cannot become shared, so Underst is unreachable |
| (S5) a **definition of [R] not tied to an unbroken past** | THM3 |
| (S6) the **identity anchor** | without it there is nothing for "the same relationship" to refer to (THM6) |

**07.THM8 (four kinds of irreversibility) [general].** A breach is irreversible:
- (I1) at the **state** level, always under ASM1 (THM2): never a return;
- (I2) at the **relationship** level, if [R] is history-dependent (THM3);
- (I3) **voluntarily**, if the injured party adopts an absorbing policy (failure of S3, chosen);
- (I4) **incapacitively**, if the breacher loses the capability to recommit (failure of S2).

These four are distinct: each can occur without the others.

**07.LING3 / PHIL4 (texts that assert irreversibility; verified).**
- Hebrews 6:4–6: "it is impossible (Ἀδύνατον)… if they shall fall away, to renew them again unto
  repentance (ἀνακαινίζειν… εἰς μετάνοιαν)". The impossibility is grammatically attached to *renewing
  them*. The agent of renewing is not named.
- Hebrews 12:17 (Esau): "he was rejected (ἀπεδοκιμάσθη): for he found no place of repentance
  (μετανοίας… τόπον οὐχ εὗρεν), though he sought it carefully with tears". Whose change of mind
  is meant is contested; not resolved.
- Matthew 12:31–32: "the blasphemy against the Holy Ghost shall not be forgiven… neither in this world,
  neither in the world to come".

Structurally, the texts present irreversibility as **real**. The model offers four mechanisms
(I1–I4). Hebrews 6 places the impossibility at *renewal unto repentance*, which is nearer to I4 than to
I3, but the text does not name an agent. Nothing more is claimed.

**Answer to Q7–8:** S1–S6 must survive. Irreversibility is possible in four distinct senses, and it is
guaranteed at the state level.

---

## 7. Can a restored relationship be stronger? (Q9)

**07.DEF6 (strength is multidimensional).** Possible measures:
- **robustness**: the set of perturbations the relationship survives;
- **knowledge**: what each knows of the other's dispositions and policies;
- **commitment scope**: how much each has bound itself;
- **trust**: belief in the other's commitment, possibly untested.

**07.THM9 (the knowledge dimension never weakens) [general, given ASM1 and factive knowledge].**
Through breach and restoration, each agent's knowledge only grows. Any belief *lost* because of the
breach (e.g. "A cannot breach", THM1) was **false**.
*Proof:* perfect recall makes knowledge monotone. A belief refuted by an observed act was false,
because the act occurred. ∎

**07.CEX3 (strictly stronger in knowledge).** Before the breach, B's forgiveness policy is untested:
A does not know whether B would forgive. After breach, forgiveness and recommitment:
- A **knows** B forgives (B's policy is not absorbing);
- both know the relationship survived a breach of this type;
- B knows A can breach and chose to recommit.

[R] holds again, and both agents' knowledge is strictly greater. ✔

**07.CEX4 (weaker in another dimension).** In the same model, if B's renewed trust is lower (B now
assigns positive probability to future breach), robustness against a second breach may be **lower**
than before. ✔

**Answer to Q9:** yes, in the knowledge dimension, and the gain is genuine: everything learned is
true, and everything lost was false. In other dimensions (trust, robustness) a restored relationship
may be weaker. "Stronger overall" has no canonical meaning without a ranking of dimensions (06 §3:
perfection is multidimensional).

**07.PHIL5.** Luke 7:47, "to whom little is forgiven, the same loveth little", and Romans 5:20, "where
sin abounded, grace did much more abound", **link** the magnitude of forgiveness with something
greater after it. Structurally, THM9 and CEX3 give one sense in which this can be so: the larger the
breach that is forgiven, the more of the forgiver's policy has been revealed. This is an echo, found
after the theorem, and not offered as an interpretation.

---

## 8. Restoration is not always desirable (Q10)

**07.ARG3.** The framework restores [R], whatever [R] is. If [R] contains an illegitimate layer, such
as abuse (06.DEF3) or coercion (04.DEF2), restoring it restores the harm. If restoration requires one
party to adopt the other's evaluations wholesale (forced P-Pref), it is conformity, not agreement
(00.ARG2), and may destroy the identity anchor (§5). So whether restoration is desirable depends on
an **evaluation of [R] itself**, which this framework does not yet contain. Matthew 18:17 itself
envisages a relationship that is not restored but **changed** ("as an heathen man and a publican").

---

## 9. Summary of answers

| Q | Answer | Status |
|---|---|---|
| 1 What is broken | the layers that failed. A commitment-breach also permanently changes the other's knowledge ("A can") | THM1 general (ASM1) |
| 2 Agreement vs relationship | each can break without the other | CEX1–2 general |
| 3 Return to original? | never, under perfect recall; restoration is always forward | THM2 general (ASM1) |
| 4 Unilateral? | not for a mutual relationship damaged on both sides; each side can *enable*; apparent unilateral restoration runs through the other's standing disposition | THM4 model |
| 5 Acknowledgement? | needed for agreement about the past; not logically needed for the present relationship (prospective acceptance suffices) | THM5 general |
| 6 Identity with change? | yes, only under an identity anchor coarser than the full state | THM6 general (ASM1) |
| 7 What must survive | S1–S6 | THM7 + counterexamples |
| 8 Irreversible? | yes, in four distinct senses; history-defined relationships are irrecoverable | THM3, THM8 |
| 9 Stronger? | in knowledge, yes and genuinely; in trust or robustness, not necessarily | THM9, CEX3–4 |
| 10 Desirable? | depends on evaluating [R] itself; not yet in the framework | ARG3 |

## 10. Open questions

- **07.OPEN1** Test 07.CONJ1: is forgiveness (non-imputation) exactly covenant by the injured party
  concerning the past? Formalise both and compare.
- **07.OPEN2** Dropping perfect recall (forgetting) changes THM1–3 and THM9. What is lost, and what gained?
- **07.OPEN3** What identity anchor (§5) is adequate: index, origin, role, or a persisting core? Can any
  be justified structurally, or is it a primitive choice?
- **07.OPEN4** An evaluation of relationships themselves (ARG3): needed to say when restoration is good.
  Does it reduce to the legitimacy criteria of 06.CEX1 (G, C, W)?
- **07.OPEN5** Three-party breach. *(Withdrawn as a research direction in 08.REV5.)* Joseph's brothers attributed his restraint to their father. How do
  breach and restoration behave when a third party is a source of one party's restraint? (This is the
  first place where more than two participants appear essential since 00.CEX1.)
