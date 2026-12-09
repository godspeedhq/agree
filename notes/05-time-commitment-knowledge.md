# 05 — Time, commitment and knowledge

*Stage 5. Date: 2026-12-09.*

> **Plain-language summary** *(added in stage 08; the original text below is unchanged)*
>
> Time is added. If you act on instructions received earlier, you are safe only if the instruction-giver does not withdraw what was allowed, so authority carries an obligation. Agreement in action does not need equal knowledge. Among equals, weighting self and other equally is the only symmetric weighting that guarantees agreement. A relationship and someone's belief about it can come apart. *Example:* a servant left in charge, not knowing when the master returns, is safe acting in ways the master accepts whenever he comes. (Challenge 2 at the end is later found overstated, in 06.)

**Aim.** 04.REV2 judged the static setting inadequate. This stage introduces time, as little as
possible, and uses it to examine:
1. agreement when acting on what was *heard* (a lag) — this leads to a first structural notion of
   **commitment**;
2. whether agreement requires equal knowledge (04 §4e, Mark 13:32);
3. 04.CONJ1, whether symmetric parties can agree without authority;
4. the difference between a relation and an entity's knowledge or belief about it (04.OPEN5).

Throughout, the outcome set X is finite unless stated, so "best element" always exists.

---

## 1. Minimal temporal setting

**05.DEF1.** Time is T = {0, 1, 2, …}. At each time t:
- the leader's will is a non-empty set **Lₜ ⊆ X** (as in 04.DEF3: a point is a command, a larger
  set a delegation);
- the deferrer chooses an outcome **xₜ ∈ X**;
- agreement in act at t means xₜ ∈ Lₜ.

**05.DEF2 (information).** At time t the deferrer does not necessarily know Lₜ. What it knows is a
non-empty family **𝓛ₜ** of sets that *could* be the leader's current will. The true Lₜ is in 𝓛ₜ.
- Perfect information: 𝓛ₜ = {Lₜ}.
- Ignorance: 𝓛ₜ has several members.

**05.DEF3.** The deferrer *guarantees* agreement at t if xₜ ∈ L for **every** L ∈ 𝓛ₜ, i.e. it
agrees whichever of the possible wills is the real one.

**05.THM1.** The deferrer can guarantee agreement at t **iff** ⋂𝓛ₜ ≠ ∅ (some outcome is admitted
by every will it considers possible). If so, choosing its own best (by u) within ⋂𝓛ₜ guarantees
agreement whatever u is.
*Proof.* (⇐) Any x ∈ ⋂𝓛ₜ lies in every L ∈ 𝓛ₜ. (⇒) If xₜ lies in every L ∈ 𝓛ₜ, then xₜ ∈ ⋂𝓛ₜ. ∎

**05.LING1 / 05.PHIL1 (context of Mark 13:32).** The verses that follow, verified (KJV and
SBLGNT):
- 13:33: "Take ye heed, watch and pray: for ye know not when the time is."
- 13:34: "…as a man taking a far journey, who left his house, and gave **authority** [τὴν ἐξουσίαν]
  to his servants, and to every man his work, and commanded the porter to watch."
- 13:35: "Watch ye therefore: for ye know not when the master of the house cometh…"

Structurally, this is the setting of THM1: delegated authority, an absent authority, an unknown
time. The instruction given ("watch") is to act in a way that is right *whenever* the master
comes: to choose within the intersection. This is addressed to disciples, not said of the Son.
It is recorded as context for 13:32, as the user requested, not as a reading of the Son's
knowledge.

---

## 2. Acting on what was heard: lag and commitment

"As I hear, I judge" (John 5:30); "whatsoever he shall hear, that shall he speak" (16:13). Suppose
the deferrer knows the leader's *previous* will exactly and acts on it.

**05.DEF4 (lag).** The deferrer knows L_{t−1}. The leader's possible changes are given by a map
**Next**: for each will L, Next(L) is the family of wills the leader could have one step later.
Then 𝓛ₜ = Next(L_{t−1}). *Pure delayed deference*: choose the u-best outcome in L_{t−1}.

**05.DEF5 (commitment).** The leader is *committed* (non-narrowing) if every L′ ∈ Next(L) satisfies
L ⊆ L′. It may enlarge its will (delegate more) but never withdraw what it has admitted.

**05.THM2.** Pure delayed deference guarantees agreement for **every** deferrer evaluation u
**iff** the leader is committed at L_{t−1}.
*Proof.*
- (⇐) The choice lies in L_{t−1} ⊆ L′ for every L′ ∈ Next(L_{t−1}).
- (⇒) Suppose some L′ ∈ Next(L_{t−1}) misses some y ∈ L_{t−1}. Take u ranking y uniquely first.
  The deferrer chooses y. If the leader's will is then L′, the act is outside it. ∎

**05.THM3.** If Next(L_{t−1}) contains two **disjoint** wills, no choice at all guarantees
agreement. *Proof:* ⋂𝓛ₜ = ∅; apply THM1. ∎

**05.ARG1 (two routes to agreement under lag).** By THM1, agreement can be guaranteed exactly when
⋂𝓛ₜ ≠ ∅. Two independent ways to secure this:
- **Commitment** by the leader. It restricts its own future wills, so that ⋂ ⊇ L_{t−1}.
- **Disclosure** to the deferrer. It shrinks 𝓛ₜ, at best to the single true will.

Either suffices; without one of them, faithful deference cannot be guaranteed safe.

**05.PHIL2.** The texts contain both routes: disclosure ("sheweth him all things that himself
doeth: and he will shew him greater works", 5:20, present δείκνυσιν then future δείξει; "he will
shew you things to come", 16:13), and the question of the leader's constancy. On constancy the
wider Scripture is not uniform. Numbers 23:19 says "God is not a man… that he should repent".
Genesis 6:6 and Jonah 3:10 say God "repented". These concern God and the world, not Father and Son,
and are recorded only to show that "constancy of will" is itself contested ground in the source
material. Not resolved.

*(Generalised in 09.THM5 / 09.REV4: commitment is required of whoever is relied upon.)*

**05.PHIL3 (a structural answer about authority).** THM2 says that, if the deferrer's deference is
to be safe for any deferrer, the one with authority must be bound: it must restrict its own future
will. Authority with *no* self-restriction makes faithful deference unsafe (THM3). So, in this
model:
- **restraint appears on both sides**: the deferrer forgoes preferred options (04.THM3(c)); the
  leader forgoes future withdrawals (DEF5);
- **commitment is a property of the one with authority**, not only of the one who defers.

This is a first structural candidate for the brief's *covenant*: a self-imposed restriction on
one's future options that makes another's reliance safe. Recorded as candidate **05.DEF6** below;
not adopted.

*(Conjectured in 07.CONJ1 to also cover forgiveness.)*

**05.DEF6 (covenant, candidate).** A *covenant* by agent *i* is a restriction *i* places on its own
future possibilities (here, on Next) such that another agent's policy of reliance becomes safe.
*Breach* = acting outside the restriction.

**05.REM1.** THM2 asks for safety for *every* u. If the leader knows the deferrer's actual
evaluation, it need only keep the deferrer's *actual* choice inside its next will. That is a weaker
commitment, tailored to the deferrer. Knowledge of the other can replace part of a general
commitment.

---

## 3. Does agreement require equal knowledge?

04 §4e found four statements (A)–(D) that cannot all hold; (A) was "unity requires
co-determination" (equal discernment).

**05.CEX1 (agreement in act with unequal knowledge).** Scenarios Ω = {d₁, d₂}: which of two days is
"the day". The leader distinguishes them (s_F(d) = d); the deferrer does not (s_S constant). So the
pair is **not co-determined**. Let the leader's will on the deferrer's acts be the same set L₀ under
both days, and fixed over time (trivially committed). The deferrer chooses within L₀ and agrees
in act at every time and in every scenario. ✔

**05.CEX2 (when ignorance does matter).** If the leader's will depends on the day (L(d₁) ≠ L(d₂)),
the ignorant deferrer can guarantee agreement only by acting in L(d₁) ∩ L(d₂) (THM1). If these are
disjoint, it cannot: then knowledge is necessary.

**05.THM4 (what agreement needs instead of equal knowledge).** In the ε-model, a deferrer that does
not discern a distinction in scenarios can still guarantee agreement in act iff the leader's
possible wills across the scenarios it cannot tell apart have a common outcome.
*Proof:* THM1 with 𝓛 = the wills across those scenarios. ∎

**Consequence.** For agreement *in act* (option ε), statement (A) of 04 §4e is **not necessary**.
What is needed is not equal knowledge but that the deferrer's ignorance be *covered*, by commitment
or by the leader's will not depending on what the deferrer does not know. This does **not** decide
04.OPEN1 for unity in general. It shows that one route out of the 04 §4e tension (dropping (A)) is
consistent for ε-type agreement.

---

## 4. Testing 04.CONJ1: can symmetric parties agree without authority?

Setting: two agents A, B; a finite X with at least two outcomes; each must choose one outcome,
independently and simultaneously. Agreement means both choose the same one.

**05.ASM1 (for this section only, all substantial).**
- (a) Each agent's evaluation is a function X → ℝ (real numbers): a common numerical scale, so the
  two evaluations can be compared and added.
- (b) Both agents know both evaluations.
- (c) A fixed tie-break order on X is shared.

**05.DEF7.** A *symmetric rule* is a function R such that A chooses R(u_A, u_B) and B chooses
R(u_B, u_A): each applies the same rule to (own evaluation, other's evaluation). R *guarantees
agreement* if R(u, v) = R(v, u) for all evaluations u, v.

**05.THM5 (total self-giving and total self-interest both fail).** If R(u, v) depends only on v (pure
deference: choose by the other's evaluation), or only on u (pure self-interest), and R guarantees
agreement, then R is **constant**: the outcome ignores everyone's evaluations.
*Proof (deference case).* Write R(u, v) = g(v). Agreement gives g(v) = g(u) for all u, v, so g is
constant. The self-interest case is the same. ∎
(04.THM4, the "Gift of the Magi" mismatch, is one instance.)

**05.THM6 (equal regard is the unique symmetric linear weighting that agrees).** For a weight w
between 0 and 1, let R_w(u, v) be the outcome maximising w·u + (1−w)·v (tie-break by the shared
order). R_w guarantees agreement **iff w = ½**.
*Proof.*
- (⇐) With w = ½ the two agents maximise the same function, so with the same tie-break they make
  the same choice.
- (⇒) Suppose w ≠ ½. Pick outcomes x ≠ y. Let u score 1 at x and 0 elsewhere, and v score 1 at y and
  0 elsewhere.
  - A's objective, w·u + (1−w)·v, is w at x, 1−w at y, and 0 elsewhere.
  - B's objective, w·v + (1−w)·u, is 1−w at x, w at y, and 0 elsewhere.
  - If w > ½: A picks x and B picks y.
  - If w < ½: A picks y and B picks x.
  - Either way they disagree. ∎

**05.THM7 (general form).** A symmetric rule guarantees agreement **iff** R(u, v) = R(v, u): the rule
is **impartial**, it does not care which evaluation is one's own. *Proof:* this is DEF7 restated. ∎

THM7 is a restatement, but it identifies the property doing the work: **impartiality**.
- Weighting self above other (w > ½): disagreement by **conflict**.
- Weighting other above self (w < ½): disagreement by **mismatch**.
- Only impartial rules guarantee agreement among symmetric parties.

**05.REV1 (04.CONJ1 revised).** 04.CONJ1 listed three ways to agreement: (i) shared standard,
(ii) asymmetry/authority, (iii) external convention.
- THM5 confirms that pure deference needs (iii).
- THM6–7 show that **authority is not necessary** when there is an impartial shared standard
  together with ASM1(a)–(c).

So the revised statement is: *among parties whose own evaluations differ, guaranteed agreement in a
simultaneous choice requires impartiality with common information (route i), asymmetry (route ii),
or a preference-independent convention (route iii).* Proven for the rule classes above, not for
all possible procedures. Sequential choice and communication change the setting; open.

**05.ARG2 (what each route costs).** The impartial route needs much shared structure: a common scale
(ASM1a), knowledge of both evaluations (ASM1b), a shared tie-break (ASM1c). The asymmetric route (ε)
needs the deferrer to know only the leader's will L, with no comparison of evaluations at all. So
**asymmetry economises on what must be shared**. This is an informal comparison of two specific
rules, not a lower-bound theorem.

**05.PHIL4.** Verified texts:
- Leviticus 19:18 / Mark 12:31, "love thy neighbour **as thyself**" (ὡς σεαυτόν), states an equal
  measure: structurally the impartial weighting of THM6.
- Philippians 2:4, "Look not every man on his own things, but every man **also** on the things of
  others" (ἀλλὰ **καὶ** τὰ ἑτέρων), keeps one's own things in view: "also", not "instead".
- Philippians 2:3, "let each esteem other better than themselves" (ἡγούμενοι ὑπερέχοντας ἑαυτῶν),
  concerns **esteem**, regard for standing, not a weight on outcomes. So it does not straightforwardly
  correspond to w < ½. Mapping it onto THM6 would be a category error unless "esteem" is shown to
  govern choice.

These are recorded as structural echoes, with the warning that the theorems were not built to fit
them. THM6 was derived first; the verses were checked afterwards, and Philippians 2:3 does **not**
fit neatly.

Note also: the Father–Son texts studied in 03–04 look **asymmetric** (route ii, ε), while these
neighbour texts look **impartial** (route i). The source material may use different structures for
different relationships. Recorded as 05.OPEN3.

---

## 5. A relation versus knowledge and belief about it

**05.DEF8 (epistemic layer; standard).** A set W of *worlds* (complete states, including the history
of the relationship). For agent i at time t and world w:
- an *information set* Pᵢᵗ(w) ⊆ W containing w: the worlds i cannot rule out;
- a *belief set* Bᵢᵗ(w): a non-empty subset of Pᵢᵗ(w), the worlds i takes to be live. It may
  **exclude** w, so belief can be false.

For a relation R, write [R] for the set of worlds where it holds. Then:
- i **knows** R at w if Pᵢᵗ(w) ⊆ [R];
- i **believes** R if Bᵢᵗ(w) ⊆ [R];
- i **believes R absent** if Bᵢᵗ(w) ∩ [R] = ∅.

This is the standard possible-worlds treatment of knowledge and belief. Hintikka, *Knowledge and
Belief* (1962) **[REF?]**; Fagin, Halpern, Moses & Vardi, *Reasoning About Knowledge* (1995)
**[REF?]**. Known limitation: agents are idealised as knowing all logical consequences of what they
know.

**05.THM8 (the layers come apart).** All of the following are consistent. Each has a model with
W = {w₁, w₂}, [R] = {w₁}, actual world w₁:
1. R holds and i knows it: P = {w₁}.
2. R holds, i does not know it, i believes it: P = {w₁, w₂}, B = {w₁}.
3. **R holds and i believes it absent**: P = {w₁, w₂}, B = {w₂}.
4. R holds and i is uncertain: P = B = {w₁, w₂}.

With actual world w₂ (R fails), the mirror cases arise, including **R breached while i believes it
holds**. *Proof:* check each against DEF8. ∎

**Consequences.**
- **Agreement without knowledge of it** (a question from the brief) is definable. Agreement in act
  (ε) can hold while neither party knows it (case 4). The hierarchy is: agreement; known by each;
  mutually known; common knowledge (each knows, each knows the other knows, and so on, as in Lewis
  1969 and Aumann 1976, cited in 01 §7).
- **"Restoration" has at least two senses**: restoring the relation (moving back into [R]), and
  restoring knowledge or belief of it (changing B or P). They are independent.
- **"Breach" has at least two senses**: the relation fails; or it is believed to have failed.

**05.LING2 / 05.PHIL5 (Mark 15:34 and John 16:32).**
- *Linguistic.* Mark 15:34 Ὁ θεός μου ὁ θεός μου, εἰς τί ἐγκατέλιπές με; has the possessive μου
  ("my") twice, a second-person aorist ἐγκατέλιπες ("thou hast forsaken"), and is a question (εἰς
  τί, "for what / why"). Psalm 22:1 continues "why art thou so far from helping me".
- *Structural.* The two sayings are at different times, so there is no formal contradiction once
  time is indexed. The framework can now represent at least three distinct situations, which 01–04
  could not separate:
  - (a) a relation fails at that time;
  - (b) the relation holds and is believed absent (THM8, case 3);
  - (c) one aspect of the relation holds (address: "my God") while another fails (help, presence).
  The text, as data, does not select among them, and this log does not.
- *Observation.* The utterance retains the possessive and is addressed *to* the one said to have
  forsaken. Any reading must accommodate both features.

---

## 6. Revisions

- **05.REV1** (04.CONJ1): see §4. Authority is not necessary given impartiality with common
  information; the conjecture is narrowed and partly proven.
- **05.REV2** (04 §4e / 04.OPEN1): dropping (A) is shown consistent *for agreement in act* (05.CEX1,
  05.THM4). For unity in a stronger sense, still open.
- **05.REV3** (02.PHIL3 / 03.REV2, rivalry): THM5–6 add a third element. Rivalry needs an exclusive good
  and opposed evaluations (03.REV2). *Mismatch* is a distinct failure: excessive other-regard
  without a shared standard. So the absence of rivalry does not by itself give agreement.

## 7. Challenges to the user's framing

*(User responses and re-examination in 06; challenge 2 found overstated, 06.REV1; challenges 1 and 3 qualified, 06.REV2–3.)*

1. **Authority carries obligation.** The brief asks whether authority can exist without superiority,
   and treats humility and restraint mainly as properties of the one who submits. THM2–3 say that
   the one *with* authority must restrict its own future will if submission is to be safe. In this
   model, authority without self-binding makes faithful submission impossible to guarantee.
2. **More self-giving is not always more unifying.** The brief lists "voluntary relinquishment of
   advantage" as a characteristic of love. THM5–6 show that if every party relinquishes advantage
   *completely and symmetrically*, agreement fails (mismatch), exactly as when every party seeks
   advantage (conflict). What succeeds, among symmetric parties, is impartiality, or an order.
   Relinquishment of advantage may still be central, but it cannot be the *whole* structural basis
   of agreement among equals.
3. **"Perfect" agreement may be the wrong target.** Agreement in act can be perfect while knowledge is
   unequal (CEX1) and while the parties' own evaluations differ (04.THM3). Which "perfection" the
   inspiration points to (of act, of knowledge, of evaluation, of relation) is a choice the
   mathematics forces you to make explicit.

## 8. Open questions

- **05.OPEN1** Sequential choice and communication: can symmetric parties reach agreement without
  impartiality if they can speak and respond (request and answer, as in Gethsemane)? This is where
  "process" enters properly.
- **05.OPEN2** Is DEF6 (covenant as self-restriction making reliance safe) the right concept? Does it
  derive from simpler parts, and what does restoration after breach of a DEF6-covenant require?
- **05.OPEN3** Different relationships in the source material seem to use different structures
  (asymmetric for Father–Son, impartial for neighbour). Is there a single structure of which both
  are cases, or are they genuinely different?
- **05.OPEN4** In THM8, which of the four layers (relation, knowledge, belief, common knowledge) is
  "agreement" in the brief's sense? Perhaps different senses of "agree" (00.PHIL1: agree *that*, *to*,
  *with*) sit at different layers.
- **05.OPEN5** Restoration: given the two senses of breach, under what conditions is each kind of
  restoration possible, and is either ever impossible?

## 9. Proposed next stage

Breach and restoration. With the relation/belief distinction (THM8), covenant as self-restriction
(DEF6) and time, it is now possible to ask precisely what restoration requires, whether it preserves
identities, and whether it is ever impossible: questions the brief explicitly raises.
