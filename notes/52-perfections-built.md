# 52 — The perfections of stage 06, built

*Stage 52. Date: 2026-12-10.*

## Plain-language summary

Stage 06 compared three kinds of "perfect" agreement between two parties:
- **same acts**: they do the same thing in every situation;
- **same knowledge**: they can tell apart exactly the same situations;
- **same preferences**: they value outcomes the same way.

It proved that if both reason rationally, same preferences plus same knowledge gives same acts
(06.THM8). It gave a table, in words, showing that nothing else follows. This stage builds all of it
in Lean.

The result is slightly **stronger** than 06 claimed. Every combination not excluded by 06.THM8
occurs **with both parties rational**. In particular, two rational parties with genuinely different
values can act alike in every scenario (some such pairs exist; 56.REV1), since the same act can be
best for different reasons. Stage 06's
version of that row used deference, which is not rational choice in this sense.

The stage also completes 06's table of three kinds of legitimacy:
- within the granted scope;
- keeping one's commitments;
- not harming those governed.

All eight combinations occur, including the two that 06 never exhibited.

*Example:* Ann likes going out a little and Ben likes it a lot, but more on weekends. Both go out
every evening, for different reasons, so they always act alike. Their preferences are not the same
(no rescaling turns one into the other).

---

## 1. Results (`Perfections.lean`)

**52.DEF1.**
- **Setting:** two scenarios (uniform prior) and two acts. Each party has information (which
  scenarios it can tell apart), an evaluation u, and a policy.
- **R (06.ASM1):** in each information cell, pick the act with the larger total evaluation over the
  cell. Ties go to the same act for both.
- **P-Pref:** u_A = a·u_B + c, with a > 0.

**52.THM0 (`thm8`, 06.THM8 machine-checked) [general for this setting].** P-Pref ∧ P-Know ∧ R ⇒
P-Act. ✓L

**52.THM1 (`models`, `m3`) [model].**
- Under R, seven of the eight combinations of (P-Act, P-Know, P-Pref) occur.
- The eighth (P-Know ∧ P-Pref without P-Act) is excluded by THM0. It occurs when R fails (M3: one
  party follows a third party).
- 06's M1, M2, M4 and M5 are among the seven, each now with R. ✓L

**52.THM2 (`legitimacy_independent`) [model].** All 8 combinations of G (within scope), C (within
commitments) and W (harming no one governed) occur. This includes W ⇏ G and W ⇏ C, the rows that
39 §6 found missing. ✓L

## 2. What changes

**52.REV1 (of 06.CEX2, 06.ARG2(2)).** 06.CEX2 is confirmed and strengthened: Act ∧ Know ⇏ Pref holds
**under R** (M1′: `uYes` vs `uYes'`), not only with a deferrer.

06.ARG2(2) says deference is a "second generator" of perfect action without perfect preference. That
stands, but it is not the only one: **rational agents whose different preferences happen to share
maximisers** also act alike. Shared maximisers is the general condition. Deference is the case where
one party adopts the other's maximiser.

**52.REV2 (of 06.CEX1, 39.REV9).** Completed (THM2).

**52.NOTE1 (06.CEX3, Rel).** Not built. Rel₂ (covenant) needs commitments over time, and 39 §6 already
withdrew M7's honest-error variant. Building M6 and M7 needs a two-matter, two-moment model with
commitments. It is recorded as 52.OPEN1 and will be built with stage 11's commitment levels, which
need the same machinery.

## 3. Open questions

- *(Settled in 54.REV2.)* **52.OPEN1** Build 06.CEX3 (Rel₂ against Act, Know, Pref) together with 11.CEX1's commitment levels.
