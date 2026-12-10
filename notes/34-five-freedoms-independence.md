# 34 — The five freedoms: independence shown in full

*Stage 34. Date: 2026-12-10.*

## Plain-language summary

Stage 21 distinguished five freedoms of an agent at a moment:
- to act otherwise;
- to have different preferences;
- to change its will alone;
- to change a shared will together with others;
- to change its will without breaking a commitment.

It claimed they are independent, apart from one built-in link: the last implies the third. The
audit (31.REV3) found that most of the claim was asserted, not shown. It counted 7 of 19 separations.

This stage settles it.

1. **The audit miscounted.** The table in 21 supplied **11** of the 19 separations, not 7. A row
   showing "has X, lacks F-will-alone" also shows "has X, lacks F-open", because F-open implies
   F-will-alone. The audit counted rows, not separations. Eight were still missing.

2. **All 24 permitted combinations occur, in one model, on one matter.** There are 32 ways to switch
   five freedoms on or off. The built-in link rules out 8, leaving 24, and each of those occurs. The
   check is mechanical (`lean/Agree/Freedoms.lean`, `all_combinations`).
   - The model has one moment and two agents.
   - Each freedom is switched by its own parameter.
   - The model respects the standing conditions: independence of agents, no nature, and ownership of
     labels (07.ASM2).

   So every separation, and every co-occurrence, holds **on the same matter**. That answers the
   freedoms part of 31.OPEN2.
   *Example:* one agent at one moment can be bound by a commitment not to change its mind, able to
   change it anyway, able with a partner to change their shared plan, free to act otherwise, and with
   preferences that could shift. Any of these can be switched off without touching the others,
   except that "free to change without breaking a commitment" needs "able to change".

3. **What this does and does not show.** The five definitions have **no hidden link** between them.
   Substantive principles could still link them: for example "a will always follows one's act", or
   a rule that commitments bind preferences. Each such principle would be a new assumption, and
   would have to be stated.

---

## 1. Recount (of 31.REV3)

Write A, P, WA, WJ, O for F-act, F-pref, F-will-alone, F-will-joint, F-open. There are 20 ordered
pairs. "O without WA" is excluded by definition, which leaves **19** separations.

21.THM1's seven rows, with what each shows (lacking WA entails lacking O):

| Row | Separations supplied |
|---|---|
| A, ¬WA | (A, WA), (A, O) |
| WA, ¬A | (WA, A) |
| WA, ¬O | (WA, O) |
| P, ¬WA | (P, WA), (P, O) |
| WJ, ¬WA | (WJ, WA), (WJ, O) |
| WA, ¬WJ | (WA, WJ) |
| A, P, ¬WA, ¬WJ | adds (A, WJ), (P, WJ) |

Total: **11**. Missing: (A, P), (P, A), (WA, P), (WJ, A), (WJ, P), (O, A), (O, P), (O, WJ).

**34.REV1 (of 31.REV3).** "7 of 19 separations" is corrected to **11 of 19**. The audit's conclusion,
that the claim was partly asserted rather than shown, stands. The new count still left 8 gaps.

## 2. The model

**34.DEF1 (one-step model).**
- One moment. Histories are pairs of bits (k, l): k is i's cell, l the other agent's. IA holds and
  there is no nature.
- At each successor there are labels: i's evaluation, i's will, and the shared will. Each is compared
  with its current value.
- Each of i's cells has an act type, and some cells are allowed by i's commitments.

The freedoms are read off as in 21.DEF1:
- **A**: two cells of i have different act types.
- **P**: some successor has a different evaluation. This is the *reachable* reading. 21 also allowed
  *actual divergence*, which is not needed for the separations.
- **WA**: some cell of i guarantees a different will of i, whatever the other does.
- **WJ**: some successor has a different shared will, and no cell of i guarantees one.
- **O**: WA, through a cell that i's commitments allow. *(This reads 21's "contains" as
  "guarantees"; recorded as a choice in 36.REV4.)*

**34.THM1 (`all_combinations`) [model; machine-checked by exhaustive evaluation].** For every
assignment of truth values (a, p, wa, wj, o) with o ⇒ wa, the model with parameters (a, p, wa, wj, o)
has exactly those freedoms:
- act types: τ(k) = a ∧ k;
- evaluation: (p ∧ k);
- will: (wa ∧ k);
- shared will: (wj ∧ k ∧ l);
- allowed cells: k is allowed iff o ∨ ¬k.

i's evaluation and will depend only on i's own cell (ownership, 07.ASM2).
*Proof:* `decide` over the 32 assignments and the four histories. ∎ ✓L

**34.COR1 (21.THM1 restored, and strengthened).**
- All 19 separations hold.
- All co-occurrences permitted by O ⇒ WA hold.
- All of them hold at **one moment on one matter**.

21.THM1 is upgraded from [partially shown] to **[model, machine-checked]**, in this stronger form.

## 3. Audit

- **Is the result built in?** Largely, and that is the point. Each freedom is defined from its own
  ingredient: act types, evaluation labels, will labels, shared-will labels, commitments. The theorem
  checks that 21.DEF1 introduced **no hidden link** between those ingredients, and it found none.
  It is not evidence that the freedoms are independent under further principles.
- **Row 2's coherence** ("WA without A"): two cells of the same act type lead to different wills of
  i. A choice that differs only in its effect on one's will, not in what one does, is coherent in the
  tree (cells are sets of histories). Whether it is a **real** choice when act types are the measure
  of doing is a question about 14.DEF4, not a defect here.
- **One step.** 21.DEF1 speaks of *reachable* moments. A one-step tree is a special case, and
  independence claims are existential, so a special-case witness suffices.
- **Candidate linking principles, none adopted:**
  - "will follows act" (the will at a successor is fixed by the act type chosen). This would make WA
    imply A;
  - "commitments bind evaluations";
  - "a shared will is changeable only if each member's will is". This would make WJ imply WA for every
    member, contradicting 12.THM6(b) as modelled.

  Each would remove some combinations. None is in the foundations (DEPENDENCIES §2).

## 4. Revisions

- **34.REV1**: 31.REV3's count corrected (11 of 19, not 7).
- **34.REV2 (of 21.THM1)**: upgraded to a machine-checked model, with all 24 permitted combinations
  occurring on one matter.
- **34.REV3 (of 31.OPEN2 and 31.OPEN4)**: 31.OPEN4 is answered. 31.OPEN2 is answered for the freedoms;
  for the roles of 26 it is still open.

## 5. Open questions

- **34.OPEN1** Which linking principles (§3) does any account of agency in the source material
  presuppose? Each would collapse part of the 24-combination space. This is to be checked, not
  assumed.
