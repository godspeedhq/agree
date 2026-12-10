# 16 — Genuine joint agreement, tested

*Stage 16. Date: 2026-12-10.*

## Plain-language summary

Stage 09 proposed five conditions, J1–J5, for genuine joint agreement:
- J1: the outcome fits everyone's will;
- J2: each acts by its own choice;
- J3: the outcome responds to each party's will;
- J4: each knows the outcome fits;
- J5: no one is under threat.

It left open whether these are **enough**, and whether the parties need **common knowledge** (each
knows, each knows the other knows, and so on). This stage searches for counterexamples.

1. **Enough? No, as worded. Two counterexamples, and one borderline case.**
   - **Picnickers.** A well-known example (Searle): strangers in a park all run for the same shelter
     when it rains. Every condition holds, but there is no joint agreement, only coincidence. The
     flaw is in J3: as worded, it is satisfied when each person's act simply does not interfere with
     the others'. Repair: someone's act must actually depend on **another's** will.
   - **Manipulation.** A third party secretly shapes Ann's will so that it always fits Ben's. Every
     condition holds, yet Ann's will is not her own. A natural repair, "each will must originate in
     its owner", would also rule out the **shared will** of stage 12, where wills come from a common
     source. The two can be separated only by asking whether the common source includes the
     participants themselves. This is a real tension, recorded and not resolved.
   - **Borderline: payment.** If Ann goes along because Ben pays her, every condition holds. That is
     a genuine agreement in act (a trade), but not agreement in what each values. The conditions
     describe agreement in act, not in motive.

2. **Common knowledge? It depends on timing, not on agreement itself.**
   - If people act one after another and can see each other, "each knows" is enough.
   - If they must act at the same moment and messages may be lost, common knowledge is **required**
     for coordination that is guaranteed. This is a known theorem (Halpern & Moses, the "coordinated
     attack" problem). "Almost common knowledge" behaves very differently from the real thing
     (Rubinstein).

3. **Updated map of dimensions.** Genuine joint agreement (repaired) is independent of having the same
   preferences and of having the same knowledge. Same preferences plus same knowledge give a
   **coincidence** of action (the picnickers), never by themselves a genuine joint agreement.

---

## 1. Is J1–J5 sufficient? (09.OPEN1, 08.OPEN3)

Setting: 09.DEF6, in the tree (14).

### 1a. The picnickers

**16.CEX1 (Searle's picnickers) [REF✓].** The example is attributed to Searle (1990) via the SEP entry
"Collective Intentionality" and Wikipedia, summary only. Rain begins. Each picnicker i wills "i is
under the shelter". Outcomes are joint (who is where). Each will concerns only its owner's place, so
A(P) is the set of outcomes in which everyone is sheltered. Then:
- J1: all are sheltered;
- J2: each runs by its own choice;
- J3 as worded: had i's will been different, the joint outcome would still lie in the new agreement
  set, because i's own act follows i's will and nobody else's act matters to i's will;
- J4: each knows that the outcome fits;
- J5: there are no sanctions.

All five hold. Yet this is the standard example of **coincident** action without collective intention.

**Diagnosis.** The matter is **non-interfering** (15.DEF1): wills are role-restricted (12.DEF3) and A(P)
is a rectangle. J3 is satisfied through **non-interference**, not responsiveness. No one's act depends
on anyone else's will.

**16.DEF1 (repaired J3).**
- **J3′ cross-responsiveness:** J3, and in addition, for each party i there is some other party j
  whose contribution would have been different had i's will been different (others' wills fixed).

The picnickers fail J3′. Ann and Ben settling on Thai by talking satisfy it: Ben would have gone
elsewhere had Ann willed otherwise.

**16.THM1 (J3′ fails on a rectangle unless someone adapts gratuitously) [general].** If A(P) is a
rectangle and every party's contribution depends only on its own will, J3′ fails. *Proof:* no
contribution varies with another's will. ∎

**16.PHIL1.** This reproduces, from the side of conditions, what 12.ARG1 found from the side of wills:
**jointness needs something beyond a rectangle**. Either the wills have joint content (non-rectangular),
or the contributions are cross-dependent. The picnickers have neither.

### 1b. Manipulation

**16.CEX2 (the hidden hand).** A third agent C observes B's will and, before each matter, alters A's will
by a means that involves no choice of A's (for example by controlling what A is shown, without A's
knowledge). The effect is that L_A always fits L_B. Then:
- J1: fit holds;
- J2: A's act is A's own choice given its will;
- J3′: had B's will differed, C would have altered A's will to match, so A's contribution varies with
  B's will;
- J4: A knows its act fits B's will;
- J5: there are no sanctions.

All hold (with J3′). Yet A's will is not, in the ordinary sense, A's own.

**16.DEF2 (candidate J6, self-origination).** *J6:* for each party i, no agent **outside the group** is a
but-for source (14.DEF8) of i's will, except through i's own choices (such as accepting testimony).

J6 excludes the hidden hand. But consider an **in-group** version, in which B itself plays C's role.
J6 as stated permits it. Strengthened:

*J6⁺:* no agent other than i is a but-for source of i's will except through i's own choices.

**16.THM2 (J6⁺ excludes the common-source shared will) [general].** In the common-source structure of
12.THM3(ii), where Lᵢ = W for every i and W is set by an agent's choice, every participant other than
that agent fails J6⁺. If W is set by a **joint** choice of all participants, then for each i, the other
participants are joint but-for sources of Lᵢ, and J6⁺ fails unless joint sourcing in which i takes part
counts as "through i's own choices".
*Proof:* by 14.DEF8 applied to W's mechanism. ∎

**16.ARG1 (the tension).** A condition strong enough to exclude manipulation by a co-participant
(J6⁺) also excludes "one will" unless **joint origination in which i takes part** is admitted as i's own.
That admission is exactly the move from individual-first to shared-first (12.ARG1, 12.THM7): treating
"we chose" as something i did. So the boundary between **manipulation** and **shared will** is the same
boundary as between **individual** and **joint** attitudes. The mathematics cannot place it.

Three positions, preserved:
- **J6 only**: excludes outside manipulation; permits in-group shaping and shared wills;
- **J6⁺, individual-first**: excludes in-group shaping and shared wills;
- **J6⁺ with joint origination counted as one's own**: excludes in-group shaping that bypasses the
  joint act, and permits shared wills originated jointly.

**16.PHIL2.** A shared will whose source is **outside** the group, set by an agent not among the
participants, satisfies J6 only if that agent counts as inside. Whether the source of a shared will is
a participant, all participants jointly, or outside them was already the difference between following,
joint origination and common source (12 §3a). J6 now gives that difference **normative-looking
consequences** (manipulation or not) without any notion of good. It is a structural condition on
sources.

### 1c. Payment

**16.CEX3 (the trade).** A goes along with B's will because B pays. Payment is not a sanction, so J5
holds. J1–J4 and J3′ hold. This is a genuine agreement **in act** (a contract) with no agreement of
evaluation.

Two readings of J5 are preserved:
- **J5-narrow (sanctions only):** trade counts as genuine joint agreement in act;
- **J5-wide (no external incentive):** trade does not.

**16.ARG2.** Neither is forced. J5-narrow makes genuine joint agreement a notion about **acts and
sources**. J5-wide makes it partly about **motives**, and so draws in the Pref layer, as 08 §6 already
noted for G5. Recording both keeps the act/motive distinction visible.

**16.REV1 (of 09.DEF6).** J3 is replaced by J3′. J6 is added as a candidate with three variants. J5 is
split into narrow and wide. Sufficiency is still **not** claimed (16.OPEN1).

---

## 2. Is common knowledge required? (09.OPEN1, J4)

*(J4 read as sufficient, not complete, knowledge: 27.REV1.)*

**16.THM3 (Halpern–Moses) [REF✓].** Halpern & Moses, "Knowledge and common knowledge in a distributed
environment", *JACM* 37(3) (1990) 549–587. In the coordinated-attack problem, any correct protocol has
the property that whenever the generals attack, it is common knowledge that they attack. When
communication is not guaranteed, common knowledge cannot be attained, so no correct protocol ever
attacks. (Stated as reported in the paper's abstract and in Fagin & Halpern's later summary.)

**16.THM4 (when "each knows" suffices) [general, in the tree].** If contributions are sequential and
each later contributor observes the earlier ones (perfect information along the history), then J1–J4
(J4 = "each knows") can be achieved, with cross-responsiveness, by the protocol: the first mover acts
within A(P); each later mover acts within A(P) given what it has observed. No higher-order knowledge
is used.
*Proof:* each later mover knows the earlier contributions and the agreement set, so it knows which of
its acts complete a fitting outcome. ∎

**16.ARG3 (answer).** Common knowledge is **not** required for genuine joint agreement as such. It is
required for **guaranteed** coordination when contributions are **simultaneous** and communication is
**unreliable** (THM3). So the demand for common knowledge comes from the **information and timing
structure**, not from agreement. Further:
- **Approximate common knowledge does not approximate.** In Rubinstein's electronic mail game
  ("Strategic behavior under 'almost common knowledge'", *AER* 79(3) (1989) 385–391 **[REF✓]**) *(full title in 24.REV10)*, high
  finite levels of mutual knowledge yield behaviour very different from common knowledge.
- **Variant J4ᶜ (common knowledge of fit)** is preserved as a stronger notion, appropriate where
  agreement must be **public**, for example as the basis of others' reliance (05.THM8 hierarchy).

> **[REV] 33.REV2.** ARG3 stands for J1–J5, whose responsiveness is counterfactual. Under **mutual
> epistemic conditioning** (each intends because it knows the others do) common knowledge is forced,
> whatever the timing (33.THM3), and such intentions cannot form over unreliable channels (33.ARG2).

**16.REV2 (of 06.OPEN4 and 06.OPEN-note).** Awareness (and common knowledge of agreement) is an
independent dimension. Its necessity is relative to the timing and information structure (ARG3), not
to agreement.

---

## 3. The independence analysis, redone (13.OPEN1, 08.OPEN4)

Dimensions:
- **GJ** (genuine joint agreement: J1, J2, J3′, J4, J5-narrow);
- **Know** (equal information, P-Know);
- **Pref** (same evaluation, P-Pref);
- **CK** (common knowledge of fit);
- **Rel₂** (mutual covenant, K3).

**16.CEX4 (independence).**

| Model | GJ | Know | Pref | CK | Rel₂ | Construction |
|---|---|---|---|---|---|---|
| N1 | ✔ | ✔ | ✘ | ✔ | ✘ | Ann and Ben settle on Thai by talking (13.CEX1 M1′), publicly, with no commitment beyond the evening |
| N2 | ✔ | ✘ | ✔ | ✘ | ✘ | same evaluations; A knows a scenario feature B does not, which is irrelevant to fit; sequential acts (THM4) |
| N3 | ✘ | ✔ | ✔ | ✔ | ✘ | the picnickers (CEX1): same evaluation and information, publicly known coincidence, no cross-responsiveness |
| N4 | ✘ | ✔ | ✘ | ✔ | ✔ | mutual covenant on a matter on which the parties have not yet acted (K3 without K2) |
| N5 | ✔ | ✔ | ✔ | ✘ | ✔ | committed partners acting sequentially, with no common knowledge of fit |

> **[REV] 39.REV5.** Under J4 as written, N5 (equal information) and N2 (nested information) cannot
> lack CK: if a party's information is the coarsest, what it knows is common knowledge (39.THM2,
> machine-checked). GJ ⇏ CK needs non-nested information (39.CEX1). N1, N3 and N4 need
> re-stipulation (39 §3). **Replaced by 43.TAB1**; the GJ ⇏ CK row is built in Lean (43.THM1).

**Consequences.**
- GJ ⇏ Pref (N1); GJ ⇏ Know (N2); GJ ⇏ CK (N2, N5); GJ ⇏ Rel₂ (N1, N2).
- Pref ∧ Know ∧ CK ⇏ GJ (N3). This **strengthens 13.THM2**: common evaluation, common information and
  common rationality generate **coincidence** (J1, J2), never cross-responsiveness. **Genuine** joint
  agreement needs a mutual dependence that shared nature alone does not supply.
- Rel₂ ⇏ GJ (N4).

**16.PHIL3.** The N3 result has a structural echo of 01.PHIL3 ("being bound together is not being one"),
from the other side: **being alike is not acting together**. Two parties with identical goods and
identical knowledge, acting by identical reasoning, coincide; they do not thereby agree jointly. What
makes the difference is that each party's will makes a difference to the other's act (J3′), or that
their wills have joint content (12). The mathematics locates the difference; it does not say which, if
either, characterises any relationship in the source material.

## 4. Revisions

- **16.REV1**: 09.DEF6 amended: J3 → J3′; J5 split; J6 candidate (three variants).
- **16.REV2**: awareness and common knowledge relativised to timing and information structure.
- **16.REV3 (of 13.THM2)**: Pref ∧ Know ∧ R ∧ CK give coincidence, not genuine joint agreement (N3).

## 5. Open questions

- **16.OPEN1** *(Mistaken participation made precise in 35.ARG2.)* Are J1, J2, J3′, J4, J5 and J6 (some variant) sufficient? Next candidate counterexamples:
  deviant causal chains in J3′ (dependence via a wayward route), and agreement achieved by mistake about
  others' wills that happens to be corrected.
- **16.OPEN2** Can "joint origination counted as one's own" (J6, third variant) be defined in the tree
  without presupposing shared wills? For example, as group agency (14.THM6) in which i's cell is a
  but-for source.
- **16.OPEN3** Is cross-responsiveness required of **every** party (each will makes a difference to
  someone), or is it enough that responsiveness is connected across the group (a responsiveness graph
  that is connected)?
