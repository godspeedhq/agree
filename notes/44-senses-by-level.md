# 44 — The senses of "disagreement was possible", rebuilt by level

*Stage 44. Date: 2026-12-10.*

## Plain-language summary

Stage 30 distinguished several senses in which disagreement "could have happened":
- it was **logically** possible (the parties' natures allow wills that conflict);
- an observer **could not rule it out**;
- someone **could have acted** so that it failed;
- the parties **could have come to prefer** incompatible things;
- the **outcome could have** failed to fit.

Stage 30 claimed a table of which senses imply which. Stage 39 found that the table mixed two levels:
- disagreement **of wills** (what the parties accept);
- disagreement **in act** (what happened fits or not).

One row was false: "if acting otherwise could break the agreement, conflicting wills must be
logically possible". Stage 30's own example of wills that necessarily agree while acts are free
refutes it.

**This stage rebuilds the whole table in one machine-checked model family.** The result is clean:
- exactly **two** links hold, one within each level:
  - not being able to rule out conflicting wills implies that they are logically possible;
  - being able to act so that it fails implies that it could fail;
- everything else is independent. All 18 combinations allowed by the two links occur at one moment,
  on one matter. In particular, no link crosses the levels, and preference is independent of
  everything.

*Example of the crossing failure:* two friends whose natures make them always want the same
restaurant, but either could get lost on the way. Disagreement in act is possible; disagreement of
wills is not.

---

## 1. Model

**44.DEF1 (the senses, by level) (`Senses.lean`).**
- **Setting:** two parties; outcomes {true, false}. A will is a set of outcomes. There are admissible
  profiles (consistent with the parties' natures), epistemically possible profiles for an observer,
  and histories through the moment (nature × i's cell × j's cell) with availability.
- **Will level:**
  - *logical*: some admissible profile is misaligned (no common outcome);
  - *epistemic*: some epistemically possible profile is misaligned.
- **Act level:**
  - *agentive*: some party has an available cell all of whose available histories fail fit
    (23.DEF4);
  - *practical*: some available history fails fit (J1).
- **Preference:** on some available branch the parties' top sets are disjoint (30.DEF1 "preference
  disagreement").

**44.THM1 [general; machine-checked].**
- (a) `epistemic_logical`: epistemic ⇒ logical, if the observer considers only admissible profiles.
- (b) `agentive_practical`: agentive ⇒ practical, if some history is available. ✓L

**44.THM2 (`all_combinations`) [model; machine-checked].** A model family with five switches. Every
combination of the five senses that respects THM1's two links occurs. There are 3 × 3 × 2 = 18
combinations. Checked by the kernel's decision procedure, with no axioms (`model_provisos`: the
models meet THM1's provisos). ✓L

## 2. 30.THM2, row by row

| 30.THM2 row | Verdict now |
|---|---|
| alternative action ⇒ alternative outcome ✘ | stands for the **broad** senses (another cell, not breaking fit). In the narrow senses, agentive ⇒ practical ✔ (THM1(b)) |
| alternative outcome ⇒ alternative action ✘ | ✔ confirmed: practical without agentive occurs (THM2: o, ¬a) |
| alternative preference ⇒ alternative action ✘ | ✔ confirmed (THM2: r, ¬a) |
| alternative action ⇒ alternative preference ✘ | ✔ confirmed (THM2: a, ¬r). The citation is 34.THM1, not 21.THM1 |
| each of the other four ⇒ logical ✔ | **false** except for epistemic (THM1(a)). Agentive, practical and preference each occur without logical possibility (THM2 with l = false) |
| epistemic ⇔ any of the others ✘ | ✔ now fully exhibited: epistemic is independent of agentive, practical and preference, and strictly stronger than logical (THM2) |
| agentive ⇒ practical ✔ | ✔ (THM1(b)) |
| preference disagreement ⇒ will disagreement ✘ | ✔ (THM2: r with ¬l, ¬e) |

**44.ARG1 (what it settles).** The question "could they have disagreed?" has two independent axes,
wills and acts, plus preference. Each axis has one internal ordering (epistemic ⇒ logical;
agentive ⇒ practical), and nothing connects the axes. 30.PHIL1's answer to "must disagreement be
possible for agreement to be meaningful?" is unchanged in substance. It now rests on a verified
table, and each reading of "meaningful" must say **which level** its possibility is at:
- (M2) evidence: will level, epistemic;
- (M3) achievement: act level, agentive;
- (M4) cost: preference;
- (M5) contingency: act level, practical.

**44.ARG2 (bearing on the source material).** "Necessarily one in will, free in act" (30.PHIL2) is a
coherent configuration: the cell (l = e = false, a = o = true) occurs. Whether it describes anything
in the source material is not a question this mathematics settles.

## 3. Revisions

- **44.REV1 (of 30.THM2, 39.OPEN3):** 30.THM2 is replaced by 44.THM1–2. 39.OPEN3 is answered.

## 4. Open questions

- *(Answered in 45.)* **44.OPEN1** The same rebuild for 30.THM3's readings (M1)–(M5), with the two links of 39.THM4. The
  model of THM2 should extend with evaluations-versus-wills (M4) and but-for sources (M3).
