# 69 — Knowing a person, and relationships with no first moment (59.OPEN7, 59.OPEN3)

*Stage 69. Date: 2026-12-10. Scripture questions from 59, as the user asked after 66. Two questions:
is knowing a person reducible to knowing propositions? Must a relationship be founded by an event?
Work by an independent research agent; I scrutinised and reconciled it before admitting it. Lean:
`Persons.lean`, `Unformed.lean` (layer 1, derived: no new primitive).*
*[REV 74.REV1: `Persons` adds a provenance field and proves it not definable, so it is an optional
extension (layer 2). "27's witness structure" is the notion of 27.DEF4; the Lean module `Witness`
is not imported. `Unformed` (ℤ-time deterministic dynamics, not P1a) is a specialised model (layer 3).]*

## Plain-language summary

**Knowing a person.**
- In the framework, what someone knows is what their information lets them tell apart (27). Using
  only that, three natural ideas of "knowing e" turn out to be **the same thing**:
  - knowing every true fact about e;
  - knowing how e would respond in every situation;
  - knowing the answer to "what is e like?".
- A fourth idea is **different**: being able to pick e out ("which one is e?"). Someone can know
  everything about what a person is like without knowing which one they are, and the reverse.
- **What facts cannot express is where the knowledge came from.** Take twins alike in every way. A
  person can have met one twin and not the other. Their knowledge of facts is identical, yet one twin
  disclosed himself and the other did not.
- The framework already has the ingredient that separates these cases: an act of the known party,
  observed by the knower (the witness structure of 27). So **knowing a person by their
  self-disclosure** can be defined without a new primitive. It is not reducible to facts alone.

**Relationships with no first moment.**
- Suppose time has no beginning (integer time), each moment follows from the previous by a fixed
  rule, and there are finitely many states. Then **nothing can begin**: anything true at some time
  was already true earlier (69.THM5). Anything that holds from some time on holds at all times
  (69.THM6).
- In this setting a relationship is either **fundamental** (true at every time) or merely
  recurring. It is never **established**.
- **Selection is still needed.** If each party intends to keep faith iff both did a moment before,
  "always together" and "never together" are both consistent histories (69.THM8). The endless past
  forces the parties to move together. It does not force which history is actual.
- So the role that stage 08 called an anchor, and stage 33 a selecting event, does not disappear
  without a beginning. It stops being an **event**: it becomes a fact about the whole history.

---

## 1. Knowing a person (59.OPEN7)

**69.DEF1.** States Ω. The knower j has information π (27.DEF1). An entity e has a **profile**
F e : Ω → R: its properties, or its dispositions when R = (situations → acts).
- An event is **about e** if F e determines it.
- **(Q) KnowsWhat:** π refines F e on the current cell (j knows the answer to "what is e like?").
- **(B) KnowsAllAbout:** j knows every true event about e.
- **(D)** For each situation, j knows e's response.
- **(W) KnowsWho(n):** π refines a description n : Ω → E ("who is in seat 1?").

**69.THM1 (`knowsAll_iff`, `knows_dispositions_iff`) [general].** (B) ⇔ (Q), and (D) ⇔ (Q) for the
disposition profile. ✓L
*Scope.* (D) collapses because knowledge in partition models is closed under conjunction (logical
omniscience). With bounded knowers the three may come apart.

**69.CEX1 (`what_who_independent`) [model].** (Q) and (W) are independent. One knower knows
everything about e's profile and not who is in seat 1; another the reverse. ✓L

**69.THM2 (`constant_profile_known`) [general].** If e's profile does not vary across states, every
knower knows it. So knowledge of e held by j alone needs a profile that varies, which others'
information does not settle. ✓L

**69.THM3 (`twins`) [general].** If F a = F b, the events about a and about b coincide. Any notion
computed from (π, F e) treats a and b alike. Propositional knowledge cannot tell "about a" from
"about b". ✓L (This is 10.THM7's indiscernibility, seen from the knower.)

**69.DEF2 (provenance; acquaintance by disclosure).** A model with provenance adds which entity's
act is j's channel: j's information is the observation of that entity's act (27.DEF4, witness).
- j is **acquainted with e by disclosure** if j's information about e is refined by e's own act.
- Defining that act as one e chose (P2) and could have withheld is a further condition. The Lean
  models only the channel.

**69.THM4 (`provenance_not_definable`, `one_twin`) [model].**
- Two models agree on j's information and on every entity's acts, and differ in whose act is j's
  channel (Padoa, 25). So provenance is not definable from information and profiles.
- In one model, j knows everything about both twins, the twins act identically, and j's channel is
  one twin only. ✓L
*Weight.* The Lean is shallow: any notion becomes "independent" once a label is added. The content is
that the label needed is one the framework already has (authored acts, 27.DEF4). When even the acts
coincide, what separates "met a" from "met b" is identity by index alone (H8).

**69.PHIL1 (the answer).**
- Knowing a person is **not** reducible to knowing propositions about them in partition models. The
  gap is **provenance**: knowledge **through the person's own act**.
- That needs no new primitive (P2 choice plus 27's witness structure). It withdraws 59.PHIL6's
  remark that disclosure was "not modelled as an act", at the level of definition.
- **"Knowing who"** presupposes a name for e: the partition uses the label and does not supply it.
  So that reduction is circular wherever designating e is the question.

**69.PHIL2 (Scripture).**
- Matt 11:27 (KJV): "no man knoweth the Son, but the Father; neither knoweth any man the Father,
  save the Son, and he to whomsoever the Son will reveal him."
- Greek (Scrivener TR 1894 and Nestle 1904 agree):
  - ἐπιγινώσκει (both "knoweth");
  - ᾧ ἐὰν **βούληται** ὁ υἱὸς **ἀποκαλύψαι** ("whomsoever the Son wills to reveal").
- **What fits:**
  - knowledge of a person is (i) mutual and exclusive between Father and Son, and (ii) extended to
    others **by the known person's willed act of revealing**;
  - (ii) has the shape of 69.DEF2: provenance through a chosen act, not a larger stock of facts;
  - (i) is consistent with 69.THM2 *[REV 74.REV14: weakened from "has the shape of"; the link is near
    tautological]*: knowledge others lack needs something others' information does not
    settle.
- **What does not fit:** the text does not say the knowledge is of a varying profile. The model's
  requirement that exclusive knowledge be of something contingent (THM2) may not carry over to a
  necessary being. This is recorded as a discrepancy, not resolved.
- John 17:3: "that they might know (TR 1894 γινώσκωσί, Nestle 1904 γινώσκωσιν; 74.REV14) thee… and Jesus Christ, whom thou hast
  sent". Knowing is joined to a sending (an act). Correspondence noted, not forced.

**69.LIM1 (limits of abstraction).**
- Partitions model what j can **distinguish**. Provenance models **through whom** j learned.
- Neither models second-person **presence**: standing in relation to e, as opposed to receiving
  information through e's acts. Any two models with the same channels and information agree on
  everything the framework can say. So presence, if it is something further, cannot be tested from
  inside the framework. This is a limit, not a result about presence.

## 2. Relationships with no first moment (59.OPEN3)

**69.DEF3.** A **history** over integer time is x : ℤ → S with x(t+1) = f(x(t)) for all t. There is
no initial condition.
- **Free:** S, f, x.
- A property P is **fundamental** if it holds at every t.
- It is **established at t₀** if it fails at t₀ − 1 and holds from t₀ on.

Hypotheses for THM5–7: **S finite, f deterministic, no outside input.**

**69.THM5 (`recur_past`, `no_first_moment`) [general].** Whatever state holds at t has already held
at or before any given time. So no property has a first moment. ✓L

**69.THM6 (`persistent_fundamental`) [general].** A property that holds from some time on holds at
every time. Over ℤ, "established" and "fundamental" cannot come apart. ✓L

**69.THM7 (`backward_unique`) [general].** Two histories that agree at one moment agree at every
moment, past included. The endless past carries no more information than the state at any single
time. No moment is privileged as an anchor. ✓L

**69.THM8 (`andCopy_two`, `andCopy_both`) [model].** Joint conditioning: "each intends now iff both
intended a moment ago". The only consistent histories are "always both" and "never either", and both
are consistent. ✓L
- The endless past forces the parties to **move together**: mixed states have no past. This is the
  analogue of 33.THM3(a).
- It does **not** force which history holds. That is the analogue of 33.THM4.

**69.CEX2 (`cross_alternate`) [model].** Cross conditioning ("I intend iff you did a moment ago")
admits a third history in which each intends at alternate moments and they never intend together. ✓L
The rule is a bijection, so the endless past forces nothing.

**69.CEX3 (`clock_establishes`, `event_establishes`) [model].** Both hypotheses are needed. ✓L
- With infinitely many states, a deterministic rule (a clock) establishes a property at a first
  moment.
- With an outside input (a public event at t = −1), joint intention is established at t = 0.

**69.PHIL3 (the answer to 59.OPEN3).**
- Under the hypotheses, a relationship over endless time is **fundamental or recurrent, never
  established**.
- An established relationship needs a first moment, unboundedly many states, or an outside input.
  The input is the founding event under another name.
- 08.THM1's anchor and 33.THM4's selection do not disappear. They stop being events: "the history is
  this one" (THM8) is the only selection left. Whether that counts as a selection or as no answer is
  interpretation, not mathematics.
- **Determinism matters:** with branching time (14), a choice at t₀ can establish something, and
  that choice is itself the selecting event.

**69.PHIL4 (Scripture).**
- John 17:24 (KJV): "for thou lovedst me before the foundation of the world". Greek, TR 1894 and
  Nestle 1904 agree: πρὸ καταβολῆς κόσμου.
- **What fits:** the text places the relationship before the world's founding and names no founding
  event of it. 69.THM6 shows such a relationship can be represented as **fundamental**: it holds at
  every time, needs no event, and still requires that **this** history, and not another consistent
  one, be actual (THM8).
- **What does not fit:**
  - "before the foundation of the world" need not mean "at every time of an endless sequence".
    59.PHIL10 noted that the before may not be temporal at all. 69 models only the temporal reading.
  - THM5–6 assume a deterministic rule over finitely many states. Nothing in the text supports that
    assumption, and it is not offered as a reading.
  - The model is mathematics about one representation, not a claim about the relationship the text
    describes.

## 3. Standing check (64.ARG1)

- **Free:** π, F, the provenance label; S, f, x.
- **Derived:** About, (Q), (B), (D), (W); recurrence, fundamental and established.
- **Restated hypotheses:** THM5–7 need finite S, deterministic f, no input; THM1's (D) collapse uses
  closure under conjunction.
- **Non-vacuity:** THM8 exhibits both solutions. CEX1, THM4 and CEX2–3 are concrete finite models
  with their negations proved.

## 4. Open

- **69.OPEN1.** Rebuild THM8 with 33's information structure (`Interdependent` over ℤ × Ω) instead
  of Boolean intentions.
- **69.OPEN2.** Bounded knowers: do (B), (D) and (Q) come apart when knowledge is not closed under
  conjunction?
- **59.OPEN1, 2, 4, 5 (love, indwelling, grounds, learning)** remain open.

*[REV 97.THM5: T_S is coherent on ℤ-time as well-foundedness per obligation, not per relationship.]*
