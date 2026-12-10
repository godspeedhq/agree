# 48 — Direction, rank, authority and leadership, built

*Stage 48. Date: 2026-12-10.*

## Plain-language summary

Stage 09 claimed that four ways one party can stand "above" or "before" another are independent:
- **direction**: something runs one way only (A shows B, not B shows A);
- **rank**: A counts as greater than B;
- **authority**: B is committed to stay within A's will;
- **leadership**: A alone makes a difference to what is decided.

Stage 39 found this "independent" was false as stated. Rank, one-sided authority and leadership are
**each already a direction**: each is a relation that runs one way. And several rows were never
exhibited.

This stage **builds the corrected claim** in one machine-checked model family for two people:
- rank, authority, leadership, and a direction that matters to agreement (who informs whom) can be
  switched on and off **independently**: all 16 combinations occur;
- each of rank, authority and leadership **is** a direction in its own right, so "direction" in the
  bare sense comes with any of them.

*Example:* Ann is older (rank). Ben has promised to stay within Ann's wishes (authority). The rule
in force is "a proposal passes only if both accept", so neither leads. And Ben tells Ann things she
does not tell him (information runs one way). Each of these can be changed without touching the
others.

---

## 1. Results (`Direction.lean`)

**48.DEF1 (finite version of 10.DEF1).** Two parties, one matter.
- **Rank:** a relation; *one-way* if some i ranks above j and not conversely.
- **Authority:** a commitment relation (j committed to Lⱼ ⊆ Lᵢ). It is *one-sided* if it is one-way.
  It is **not** assumed honoured; honoured authority restricts the domain of profiles (39.REV3).
- **Information:** who shows whom. This is a direction relevant to agreement (10.REV1).
- **Leadership:** the only direct difference-maker (09.DEF3) under the rule, over all yes/no will
  profiles.

**48.THM1 (`lead_oneWay`) [general for two parties].** A leader makes "a leads and b ≠ a" a one-way
relation. With 10.THM1 (rank's strict part) and the definition of one-sided authority: **each of
rank, one-sided authority and leadership is a direction.** ✓L

**48.THM2 (`all_combinations`) [model].** One-way rank, one-sided authority, one-way information and
leadership occur in all 16 combinations, at one matter, between two parties. The rule is
dictatorship of party 0 when there is a leader, and unanimity (both make a difference) otherwise.
Checked by the kernel. ✓L

## 2. 09.CEX2, row by row

| 09.CEX2 row | Verdict |
|---|---|
| direction without rank | ✔ (information only) |
| direction without authority | ✔ (information only) |
| authority without leadership | ✔ (one-sided authority, unanimity) |
| rank without agreement-relevant direction | ✔ (rank only; 10.REV1's corrected wording) |
| leadership without rank | ✔ (dictatorship only) |
| "these are independent" | **as corrected**: the four switches (rank, authority, leadership, information) are independent; bare direction follows from each of the first three |

**48.ARG1 (what the model does not cover).** Authority here is a commitment. If it is also
**honoured**, the domain of will profiles shrinks, and direct difference-making changes (39.THM1). In
that case leadership by deference needs total difference-making (39.DEF1). The independence above is
for authority as commitment, the reading of 10.DEF1.

## 3. Revisions

- **48.REV1 (of 09.CEX2, 39.REV4):** rebuilt and corrected as above.

## 4. Open questions

None new.
