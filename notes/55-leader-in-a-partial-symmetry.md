# 55 — A leader inside a partial symmetry

*Stage 55. Date: 2026-12-10.*

## Plain-language summary

Stage 40 showed that if the pattern of who follows whom is fully symmetric among the free parties,
and the rule is even-handed, there is no leader by deference. It asked what happens when the symmetry
is only **partial** (40.OPEN1): some parties are interchangeable and others are not.

**A leader can then exist.** Five people vote on each option, and an option passes if at least three
accept it. Ann has two followers who accept whatever she accepts. Ben and Cara decide freely.
- Ben and Cara are interchangeable: swapping them changes nothing in the pattern.
- Ann is not interchangeable with anyone.
- Every option Ann accepts gets three votes (hers and her followers'), so it passes.
- No option Ann rejects can reach three, since only Ben and Cara are left.

So the result is always exactly Ann's will. Ann leads, and Ben and Cara never make a difference. The
rule is even-handed (it counts votes, not names). The leadership comes entirely from the shape of the
following. Machine-checked.

*What it shows:* stage 40's result is sharp. Full symmetry rules out a leader; partial symmetry
allows one. The leader is the singleton in the pattern, the one no one else can be swapped with.

---

## 1. Result (`Deference.lean`)

**55.THM1 (`leader_in_singleton_orbit`) [model].**
- **Parties:** 0–4. **Free parties:** 0, 1, 2. Parties 3 and 4 copy party 0 (`gen3`).
- **Rule:** an outcome passes if at least three wills contain it (`quota3`). The rule is anonymous
  (`quota3_anonymous`).
- **Findings:**
  - the result is always party 0's will (`quota3_gen`);
  - party 0 is the **sole** total difference-maker (39.DEF1);
  - swapping parties 1 and 2 is a symmetry of the dependence structure (40.DEF1). ✓L

**55.ARG1.** Combined with 40.THM1 and 40.COR1:
- total difference-makers come in whole orbits of the dependence structure's symmetries (40.THM1);
- a leader by deference is a singleton orbit that makes a difference, when no other orbit does;
- full symmetry leaves no singleton orbit among two or more free parties (40.COR1);
- partial symmetry can leave one (THM1).

Stage 40's conjecture (40.OPEN1, "expected yes") is confirmed by this example.

## 2. Revisions

- **55.REV1 (of 40.OPEN1):** answered (THM1).

## 3. Open questions

None new.
