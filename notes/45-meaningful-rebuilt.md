# 45 — The readings of "meaningful agreement", rebuilt

*Stage 45. Date: 2026-12-10.*

## Plain-language summary

Stage 30 gave five readings of "this agreement is meaningful":
- **(M1)** it rules something out;
- **(M2)** observing it tells someone something;
- **(M3)** the parties achieved it (they could have broken it);
- **(M4)** it costs someone something (they gave up an outcome they prefer);
- **(M5)** it is a contingent fact (it could have failed).

Stage 30 claimed the readings are pairwise independent. Stage 39 found two links: cost implies
ruling something out, and achievement implies contingency. **Building the model found a third link,
which the sweep missed: contingency implies ruling something out.** If the outcome could have failed
to fit the agreement, the agreement must exclude that outcome.

So the readings form a small hierarchy:

  achievement ⇒ contingency ⇒ informativeness ⇐ cost,  and evidence stands apart.

Every pattern this hierarchy allows occurs, in one machine-checked model family (14 combinations).

*Example:* "we agree to meet somewhere in the city, wherever we end up". It rules nothing out (where
both always are), so it cannot fail, cannot be achieved and costs nothing. But it may still tell an
observer something, if the observer thought they might be at odds about meeting at all.

---

## 1. Results (`Senses.lean`)

Definitions on the stage 44 model (44.DEF1):
- **M1:** the actual agreement set is not every outcome.
- **M2:** epistemic misalignment (44).
- **M3:** the actual history fits, and the agreement is agentively contingent.
- **M4:** some outcome at the top of a party's evaluation is outside its will.
- **M5:** practical contingency.

**45.THM1 [model class: one moment, wills fixed at m, act level; machine-checked].** *(47.REV1: if
wills may change after m, M5 ⇒ M1 fails: A_M = X_M now, A = ∅ later.)*
- `m5_m1`: M5 ⇒ M1. A failing history has an outcome outside A.
- `m4_m1`: M4 ⇒ M1 (39.THM4).
- `m3_m5`: M3 ⇒ M5, when some history is available (39.THM4, 44.THM1(b)). ✓L

**45.THM2 (`readings_combinations`) [model; machine-checked].** Every combination of M1–M5 that
respects THM1 occurs. M2 is free (2 values); the rest have 7 patterns (M1 false forces the other
three false; with M1 true, (M3, M5) ∈ {(✘,✘), (✘,✔), (✔,✔)} and M4 free). So there are 14
combinations, checked by the kernel. ✓L

## 2. What changes

**45.REV1 (of 30.THM3, 39.THM4, 39.REV8, 44.OPEN1).**
- 30.THM3's "pairwise independent" is replaced by THM1–2.
- 39.THM4 missed M5 ⇒ M1. It is added here. This is a further instance of 39.ARG3: a sweep by
  reading finds fewer links than a sweep by building.
- 30.THM3's per-reading requirements stand. In particular, "(M1) needs no possible disagreement"
  remains true: M1 does not require M5.
- 44.OPEN1 is answered.

**45.ARG1.** The hierarchy says that three of the readings are about the agreement **excluding**
something:
- informativeness, plainly;
- contingency, since what could have happened is something it excludes;
- cost, since what is given up is something it excludes.

Achievement adds agency to contingency. Only **evidence** is about something else: the observer's
uncertainty about wills. So "meaningful" divides into two families:
- **meaningful as exclusion** (M1, M3, M4, M5);
- **meaningful as news** (M2).

Disagreement must be possible, at the act level, for M3 and M5; at the will level, for the observer,
for M2; for M4, only preference must be able to differ from will (no possible disagreement of
wills or acts); and not at all for M1 (44, 30.THM3). *(Wording corrected in 47.REV1.)*

## 3. Open questions

None new.
