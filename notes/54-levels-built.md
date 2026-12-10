# 54 — The levels of joint agreement, built; the rebuild completed

*Stage 54. Date: 2026-12-10.*

## Plain-language summary

Stage 11 described five levels of joint agreement:
- **K1:** agreeing on an outcome;
- **K2:** acting together intentionally;
- **K3:** being committed to keep the agreement (to the agreed set, or to one's own part);
- **K4:** supporting each other, in the role (K4a) or as persons (K4b);
- **K5:** willing the relationship to continue.

Stage 11 claimed each level can occur without the others. Stage 39 found this overstated, and several
of the examples flawed.

**This stage builds the levels in Lean and repairs the examples.** One limit comes first. Commitments,
dispositions to help, regard for another and wills about a relationship are **data** in this log, not
derived from anything else. So a machine check can only confirm what the definitions link, and that
nothing else is linked. The links are:
- acting together includes agreeing on the outcome (K2 ⇒ K1);
- person-support must be **mutual**. "Helping a stranger" is one-sided, so it is not K4b.

Every other combination occurs (96 in all).

With this stage, **every independence table in the log has been built in Lean** (stages 43–54), as
the user chose in 51. Some rows are realised only after repair; each repair is recorded.

---

## 1. Results (`Levels.lean`)

**54.DEF1.** For two parties:
- K1 and K2 are computed from wills, the act and cross-responsiveness;
- K3a, K3b, K4a, K4b and K5 are pairs of data, one per party. Each level requires **both** parties'
  data.

**54.THM0 (`k2_k1`, 11.THM1).** K2 ⇒ K1. ✓L

**54.THM1 (`one_sided_regard`).** If one party gives no weight to the other's good, K4b fails. ✓L

**54.THM2 (`all_combinations`) [model].** All 96 combinations respecting K2 ⇒ K1 occur. ✓L

**54.ARG1 (what the machine check adds).** Little beyond THM0–1. Once the levels are independent data,
their independence is immediate. The substantive work is in the **rows**: does each described
situation really have the data the row claims? That is checked below by hand, as a table of repaired
examples.

## 2. 11.CEX1, repaired

| Row | Status | Repair |
|---|---|---|
| K1 without K2 (bridge built by the council) | ✔ | — |
| K2 without K3 (strangers lift a bicycle) | ✔ | — |
| K3a without K2 (traders fix a price) | ✔ if A(P) is the price fixed at commitment (39.REV9) | read K3a as "keep Lᵢ ⊇ A₀", A₀ fixed then |
| K2 without K4a (chess) | **repaired** | K4a's "parts" are "keep playing", not "win". Then: neither would help the other keep playing if they faltered (e.g. each would accept a forfeit) |
| K2 + K3b without K4a (unhelpful duet) | ✔ | — |
| K4b without K2 ("helping a stranger") | **invalid** (THM1: one-sided) | two friends who care for each other's good and never do anything together |
| K4b without K4a (chess with a friend) | **repaired** | mutual regard, and neither would help the other keep playing (as for chess above) |
| K4a without K4b (professional duet) | ✔ | — |
| K5 without K4b (partnership for status) | ✔ | — |
| K4b without K5 ("releasing someone") | **repaired** | must be mutual: two who each care for the other's good, and each wills to part for the other's sake |
| K3a without K5 (contract to term) | ✔ | — |
| K5 without K3a (friends letting a matter lapse) | ✔ | — |

The six separations that 39 found missing are all realised by THM2's model family. Being data, they
are realised trivially.

**54.REV1 (of 11.CEX1, 18 row 5, 39.REV9).** "Each level can occur without the others" is replaced by
THM0–2 and the table above. 18's "five levels … are independent" is corrected to "independent except
K2 ⇒ K1, with K4b mutual by definition".

## 3. 06.CEX3 (covenant)

Rel₂ (06's covenant) is mutual commitment that secures the other's reliance: K3b in 54.DEF1. Act,
Know and Pref are as in 52.
- **M6** (Act, Know, Pref now; no commitment): occurs. Take 52's first model, with no commitment
  data.
- **M7** (Rel₂ without Act): occurs, in the **out-of-scope** variant only. The commitment concerns
  one matter, and the acts differ on another. 39 withdrew the honest-error variant.

**54.REV2 (of 06.CEX3, 52.OPEN1).** Settled at this level of description. A temporal model of
commitment (what a covenant rules out at later moments) is not built. That belongs with the normative
extension, which stays deferred with forgiveness.

## 4. Status of the rebuild (stages 43–54)

| Table | Stage | Outcome |
|---|---|---|
| 06.CEX1–3 | 52, 54 | built; strengthened (rational agents) |
| 08.CEX1 | 53 | corrected: execution without origin is overdetermination |
| 08.CEX2 | 39 | withdrawn (G4 ⇒ G1); no model needed |
| 09.CEX2 | 48 | corrected and built |
| 11.CEX1 | 54 | corrected and built |
| 16.CEX4 | 43 | corrected; central row built |
| 23.THM4, 30.THM2 | 44 | rebuilt by level |
| 30.THM3 | 45 | rebuilt; a third link found |

**54.ARG2.** Of the tables built only in words before stage 39, **none survived unchanged**:
- every one had at least one row that contradicted its own definitions, or an overstated
  "independent";
- in two cases (16.CEX4 and 30.THM3), the error was a missed **positive** link (equal information
  forces common knowledge; contingency implies informativeness).

This vindicates 37.OPEN3's policy, now a standing convention: **build every model at least once**.
