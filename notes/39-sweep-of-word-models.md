# 39 — Sweep of models described only in words

*Stage 39. Date: 2026-12-10.*

## Plain-language summary

Two earlier errors (14.CEX1 and 26.THM1) had the same cause: a model described in words, never built,
that contradicted the log's own definitions (37.OPEN3). This stage checks every **independence
table** in the log the same way, row by row against the definitions:
- 06.CEX1–3, 08.CEX1–2, 09.CEX1–2, 10.CEX1, 11.CEX1;
- 16.CEX4, 23.THM4, 23.CEX1–2;
- 30.THM2–3.

The checking was done by three independent reviewers, each given the definitions and not the
expected answer. I then verified every finding below against the text. The central ones are
machine-checked.

The main findings, in plain terms:

1. **"Knowing it fits" already includes "it fits".** Knowledge cannot be false. So every list of
   conditions with both "x fits" and "each knows x fits" has a redundant member, and is not
   "independent" as claimed (08's G1–G5, 09's J1–J5).

2. **Leadership by deference was modelled inconsistently.** A leader was defined as the only person
   whose will, changed on its own with everyone else's held fixed, changes the result. But a
   follower's will is not held fixed when the leader's changes: it follows. Under the definition as
   written, the "leader by deference" in 09 is not a leader. Either the follower also counts, or no
   one does.
   - **The repair** is to count a party's **total** effect: change its will and let those who defer
     follow. Then the leader is the leader.
   - This affects 09.CEX1 and 10.THM3, not the theorems about rules (which were machine-checked on
     the unrestricted domain).

   *Example:* if Ben always orders what Ann orders, then "change only Ann's order, keep Ben's"
   describes a situation in which Ben no longer defers. The test must let Ben's order change with
   Ann's.

3. **Equal information plus "each knows it fits" is already common knowledge.** More generally:
   if one party's information is the coarsest (everyone knows at least as much as it does), whatever
   it knows is common knowledge. Two rows of 16's table claimed otherwise. Agreement without common
   knowledge of fit needs **non-nested** information: each party knows something the other does not.
   *Example* (corrected in 47.REV1): three situations, 0, 1 and 2. Ann cannot tell 0 from 1; Ben
   cannot tell 1 from 2. In situation 0, both know "not 2". But Ann, for all she knows, is in
   situation 1, where Ben cannot rule out 2. So Ann does not know that Ben knows "not 2".

4. **"Alignment" was used at two levels.** It meant agreement of wills (some outcome all accept) and
   agreement in act (what was done fits). Stage 23's chain "agentive ⇒ practical ⇒ logical" and 30's
   "each sense ⇒ logical possibility" mix the levels. They hold within a level, not across. Stage
   30's own "coherent configuration" (wills necessarily aligned, acts free) is the counterexample.

5. **Two "independent" readings of "meaningful" are linked.**
   - "It costs someone something" implies "it rules something out".
   - "The parties brought it about" implies "it could have failed".

6. **Under belief, a ring is not enough.** Under knowledge, a chain of "I'll come if I know the next
   person is coming" round a ring forces "all or none" and common knowledge (36.THM1). Under belief
   it does not even give "each believes all are coming" (machine-checked). This answers 36.OPEN1
   negatively.

7. **Smaller gaps:** missing separations and doubtful rows in 06, 08, 09.CEX2, 11.CEX1 and 16, listed
   in §6 and repaired where possible.

None of the machine-checked theorems is affected. All affected claims were informal.

---

## 1. Knowledge implies fit (08.CEX2, 09.DEF6)

**39.THM0 [general].** In the partition (and any factive) model, "j knows that x ∈ L" implies x ∈ L
(`knows_true`). Hence:
- **08.DEF5:** G4 (j knows that x fits Lᵢ) ⇒ G1 (x ∈ Lᵢ). 08.CEX2's G1 row ("ordinary disagreement",
  others holding) is **impossible**: G4 cannot hold without G1. "G1–G5 are independent" is
  **false**. G1 is **redundant** given G4.
- **09.DEF6:** J4 (each knows x ∈ A(P)) ⇒ J1. The same applies. Under 27.REV1's weakened J4
  (sufficient knowledge for one's fitting act, without knowing fit), J4 no longer implies J1, and
  independence may be restored. This depends on the reading.

**39.REV1 (of 08.CEX2, 09.DEF6).**
- "G1–G5 are independent" is withdrawn. G1 is kept as an explicit, redundant condition for
  readability.
- 08.CEX2's two G3 rows also leave G5 failing with G3. In sanction-free models G5 ("G3 would hold if
  sanctions were removed") reduces to G3, so G3 is not isolated. Isolating it needs a model in which
  sanctions **block** tracking. Not supplied.

## 2. Deference and difference-making (09.CEX1, 09.DEF3, 10.THM3, 10.CEX1)

**39.THM1 (`Deference.lean`) [model; machine-checked].** Ann and Ben, two outcomes, rule A(P). Ben
defers: L_Ben = L_Ann.
- (a) (`deferrer_is_differenceMaker`) On the **unrestricted** domain (09.DEF3, `DifferenceMaker`),
  Ben is a difference-maker. Profiles differing only in Ben's will give different agreement sets.
- (b) (`nobody_on_deference_domain`) On the domain where Ben defers, **no one** is a difference-maker,
  for any rule. Two profiles in it that differ in one coordinate are equal.
- (c) (`leader_by_total_effect`) With deference as **dependence** (Ann's will free, Ben's computed
  from it), Ann is a **total difference-maker** (39.DEF1: change one free will, let dependants follow).
  Ben has no free will, so he cannot be one.

**39.DEF1 (total difference-maker).** Wills are generated from the free parties' wills: each
deferring party's will is a function of those it defers to. A free party is a *total
difference-maker* if changing its will alone, with the other free wills fixed and the dependants
recomputed, changes the result. A *leader by deference* is the only total difference-maker.

**39.REV2 (of 09.CEX1 and 09.DEF3's remark).** 09.CEX1's "with a leader" row is **impossible under
09.DEF3 as written** (THM1(a), (b)). It holds for total difference-making (THM1(c)). The remark after
09.DEF3 ("if every j defers to i, only i's will can change A(P)") is true **only** for total
difference-making. 09.DEF3 (direct difference-making, the others fixed) stays as defined. It is the
notion the machine-checked rule theorems use (09.THM3, 10.THM4, 17.THM1).

**39.REV3 (of 10.THM3).** 10.THM3 ("authority with commands gives leadership") has the same gap.
- On the honoured domain, Lⱼ ⊆ Lᵢ = {x} forces Lⱼ = {x} (for non-empty Lⱼ; 47.REV1), so no two honoured profiles differ only in
  Lᵢ. The proof's "changing Lᵢ changes x" silently changes Lⱼ.
- 10.THM3 holds for **total** difference-making, with honoured authority read as dependence.
- 10.CEX1's "authority ⇒ leadership ✔ with commands" is read the same way. Its "command-only" witness
  for leadership without authority works only as override (the result is x whatever the others will).

**39.ARG1 (what the two notions mean).** Direct difference-making asks: holding everyone else's will
fixed, does yours matter? Total difference-making asks: given how wills depend on one another, does
yours matter? The first is the right notion for **rules** (what the procedure responds to). The
second is the right notion for **relationships** (who actually moves the outcome). Leadership by
deference is a fact about the relationship, not the rule: under A(P) the rule is anonymous, and
leadership appears only through dependence. This also refines 09.THM3: anonymity of the **rule**
excludes a direct leader, **not** a leader by deference. 09.CEX1's leader exists under the anonymous
rule A(P) (THM1(c)).

**09.CEX2 (separations).** The independence of direction, rank, authority and leadership is **false
as stated**:
- rank ⇏ direction was already withdrawn (10.REV1, 10.THM1);
- leadership ⇏ direction is impossible, since leadership gives direction (10.CEX1 itself marks
  leadership ⇒ direction ✔);
- authority ⇏ direction, authority ⇏ rank and leadership ⇏ authority are not exhibited.

The row "authority without leadership" relies on 04.THM3(b), whose j has an evaluation, not a will.
It is realisable on the unrestricted domain through the veto (11.THM9). **39.REV4.**

## 3. Nested information forces common knowledge (16.CEX4)

**39.THM2 (`coarsest_knowledge_common`) [general, partitions].** If party b's information is the
coarsest (every party can tell apart whatever b can), then K_b φ ⊆ Cφ: whatever b knows is common
knowledge.
*Proof:* K_b φ is transparent. Any party's cell lies inside b's, and b's whole cell is in K_b φ. So
33.THM1 applies, and C is monotone. ∎ ✓L

**39.COR1 (`equal_information_common`).** With equal information, "each knows φ" ⇒ common knowledge of
φ. ✓L

**39.CEX1 (`nonnested_no_ck`).** States 0, 1, 2; φ = "not 2". A cannot tell 0 from 1; B cannot tell 1
from 2. At 0 both know φ, but φ is not common knowledge. ✓L

**39.REV5 (of 16.CEX4).** Under J4 as written ("each knows x ∈ A(P)"):
- **N5** (Know ✔, CK ✘) is **impossible** (COR1).
- **N2** (A knows a feature B does not, so A's information refines B's, CK ✘) is **impossible**
  (THM2, with B coarsest).
- "GJ ⇏ CK" is still **true**, but its witness must have **non-nested** information (CEX1's structure).
- Under 27.REV1's weaker J4 (no one need know fit), N2 and N5 may survive, provided the model keeps
  A(P) hidden from the later mover. The rows do not specify this.
- Separately, **N4** (covenant, not yet acted, CK ✔): CK of fit (J1) requires fit, hence an act.
  It is read as "common knowledge of the agreed plan".
- **N3** (picnickers, Pref ✔): Searle's picnickers each care only about their own place, which
  violates P-Pref. They must be re-stipulated as sharing one evaluation.
- **N1** (Rel₂ ✘): settling on Thai by talking plausibly creates an evening-long commitment (K3b). It
  is re-stipulated as no commitment at all.

**39.ARG2 (bearing on 16.ARG3 and 33).** 16.ARG3 said common knowledge is not needed for agreement.
That stands, but **only with non-nested information**, or with 27.REV1's weak J4. If any party knows
no more than everyone else, and every party knows the outcome fits, common knowledge of fit is
automatic. So the cases where agreement holds without common knowledge are those where each party
knows something the other does not. That is exactly the setting of Halpern–Moses.

## 4. Two levels of alignment (23.DEF2, 23.THM4, 30.THM2)

23.DEF2 defines alignment as A_M ≠ ∅ **or**, for acts, joint fit (J1). 30.REV1 reads "practical" as
disagreement in outcome (J1 failing) and keeps "logical" at the will level (A = ∅ for some admissible
profile).

**39.DEF2.** Every modal sense is indexed by level:
- **will level**: A_M ≠ ∅ at the relevant moments or profiles;
- **act level**: J1 on the relevant histories.

**39.THM3 [general; within a level].**
- Will level: agentive ⇒ practical ⇒ logical (23.THM4(a)'s proof, read with wills at moments).
- Act level: agentive ⇒ practical (an available all-failing cell lies on a failing history).

**Across levels, no implication.** Act-level agentive or practical contingency does **not** imply
will-level logical contingency.
*Model:* every admissible will contains o. One party has a cell whose outcomes avoid o (a contested
matter under IA, 15.THM2). This is 30.PHIL2's own configuration: necessary will coincidence with free
acts. ∎

**39.REV6 (of 23.THM4(a), 30.THM2 row 5).**
- 23.THM4(a) holds **within each level**, not across.
- 30.THM2's row "each of the other four ⇒ logical possibility ✔" is **false** for alternative
  action, preference and outcome. Those are about acts, evaluations and histories, while "logical"
  is about wills. It is true only for will-level senses (and epistemic, with the stated proviso).
- 23.THM5 and 23's G1 ("necessary in all four senses") hold for **will-level** alignment.

**Other 30.THM2 rows.**
- "alternative action ⇏ alternative outcome" needs outcomes coarser than i's act types (otherwise
  i's two cells already give two outcomes).
- "action ⇏ preference" cites 21.THM1, which has no such row; the source is 34.THM1.
- "epistemic ⇔ any of the others ✘" is supported by 23.THM4(b) only for practical contingency. The
  other separations involving epistemic possibility are not exhibited.

**39.REV7.**

## 5. "Meaningful": two links (30.THM3)

**39.THM4 [general].**
- (M4) ⇒ (M1). A preferred outcome y outside Lᵢ lies outside A_M = ⋂ⱼLⱼ ⊆ Lᵢ, so A_M ≠ X_M.
- (M3) ⇒ (M5), at one level. A but-for source of alignment has an alternative cell, with the others
  as they were, containing a history where alignment fails. That history passes through m.

*(**[REV] 45.REV1.** Also M5 ⇒ M1, missed here.)*

**39.REV8 (of 30.THM3).** "Pairwise independent" is withdrawn for (M4, M1) and (M3, M5). The other
pairs stay **sketched**.

## 6. Smaller findings (recorded, not all repaired)

- **06.CEX1:** W ⇏ G and W ⇏ C are not exhibited (easily built: a beneficial will outside the scope,
  or one that breaks a commitment).
- **06.CEX3:** M7's "honest error" variant is a breach, so Rel₂ fails; only the out-of-scope variant
  works. Rel₂ ⇏ Know and Rel₂ ⇏ Pref are not exhibited. "Rel is independent" holds for Rel₂ only;
  Rel₁ ⇒ Act was conceded.
- **08.CEX1:**
  - "execution without origin: an instrument" fails when "leads to" means "guarantees". A sole chooser
    who executes is an origin. Execution without origin needs **overdetermination** (two agents each
    sufficient). This matches 37.THM1: execution is the general "made a difference" relation.
  - The usurper row needs the counterfactual reading.
  - The permission row needs the grant to be counterfactually idle.
- **11.CEX1:**
  - The heading "each level can occur without the others" contradicts 11.THM1 (K2 ⇒ K1).
  - K3a's "keep Lᵢ ⊇ A(P)" is a tautology unless A(P) is fixed at the time of commitment (as in
    09.THM5).
  - The chess rows need "neither would help the other keep playing", not "help the other win".
  - The rows "helping a stranger", "chess with a friend" and "releasing someone" have one-sided
    regard, while K4b requires each to regard the others.
  - Six of the 19 separations are not exhibited.
  - 18's summary "five levels … are independent" overstates this.

**39.REV9** collects these.

## 7. Under belief, a ring is not enough (36.OPEN1)

**39.THM5 (`ring_not_enough_under_belief`) [model; machine-checked].** Three parties in a ring
(0 conditions on 1, 1 on 2, 2 on 0), with belief, and everyone believing its own disposition. At some
state all three intend, yet party 0 does not believe that party 2 intends.
- Under knowledge the chain gives X₀ ⊆ X₁ ⊆ X₂ (36.THM1).
- Under belief, X₀ ⊆ B₀X₁ ⊆ B₀B₁X₂. That says 0 believes that 1 believes that 2 intends. It does not
  say 0 believes that 2 intends. ✓L

**39.REV10 (of 36.OPEN1).** Answered negatively. Under belief, a ring need not give even mutual
belief, while conditioning on every other party (the complete graph) gives common belief (35.THM1).
*(Corrected in 47.REV1: an earlier wording said the complete graph is **needed**. That is not shown
for every non-complete graph.)*

## 8. Lessons for method

- **39.ARG3.** All the errors found share a pattern. A definition was **refined** later (J4 weakened,
  alignment split by level, deference modelled as dependence), and earlier tables were not rechecked
  against the refinement, or the refinement was implicit from the start. The defence is the one
  already adopted: **build every model at least once**. This stage built the ones that carried
  weight (THM1, THM2, CEX1, THM5). The rest are recorded with their status.
- **Restraint.** Several rows were judged DOUBTFUL only on a natural reading. They are recorded as
  doubtful, not as false.

## 9. Revisions

- **39.REV1**: 08.CEX2, 09.DEF6: knowledge implies fit; independence withdrawn.
- **39.REV2–4**: deference: 09.CEX1, 09.DEF3 remark, 10.THM3, 10.CEX1, 09.CEX2.
- **39.REV5**: 16.CEX4: N2 and N5 impossible under the original J4; witness needs non-nested
  information.
- **39.REV6–7**: two levels of alignment; 23.THM4(a), 30.THM2.
- **39.REV8**: 30.THM3: two pairs linked.
- **39.REV9**: smaller findings in 06, 08, 11.
- **39.REV10**: 36.OPEN1 answered negatively.

## 10. Open questions

- *(Answered in 40.THM1.)* **39.OPEN1** Does 09.THM3 have an analogue for total difference-making? For example: under an
  anonymous rule and a symmetric dependence structure, is there no leader by deference?
- *(Central row answered in 43.THM1.)* **39.OPEN2** Rebuild 16.CEX4 completely (with non-nested information) in Lean, as one model per row.
- *(Answered in 44.)* **39.OPEN3** Re-run 30.THM2 with every sense indexed by level (39.DEF2), exhibiting all separations.
