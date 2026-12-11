# 91 — Tenth audit (stages 83–90)

*Stage 91. Date: 2026-12-11. An independent adversarial audit of stages 83–90, their Lean and the
index changes. The method is as in 64, 74 and 83. It found 19 problems, all accepted. Each is
repaired by a [REV 91.REVn] marker at the place concerned, or by a Lean correction. Nothing was
silently rewritten.*

## Plain-language summary

**Two errors in results already reported to the user:**
1. **Stage 88 claimed more for its single structure than it delivers.** The structure is an emergent
   joint will that persists between revisions. In it, the joint will is always built from what members
   once accepted. When each member's will is only about their own act, it can never be a **linking**
   will such as "we match".
   - So the structure contains the persistent kind of joint will.
   - It does not contain the linking kind. That kind stays only in the static model, where the joint
     will is given freely.
   - Both roots are still kept, but the single structure does not unify them as fully as stage 88
     said.
2. **Stage 86's "T_N networks equal T_S networks" is a tautology.** It is true of any property
   whatever, so the verdict that covenants need only T_S is **argued**, not proved.

**The rest were overstatements or mislabelling:**
- "Others' will never binds" holds by how sources were defined.
- "Unity does not need T_N" assumes accepting a procedure is a commitment, which is itself an open
  question (89.OPEN1).
- "Standalone entitlement dissolves" relies on a placeholder bearer that cannot be told apart from an
  orphan claim.
- The "secondary duty never has the prohibited content" claim is not in the Lean.
- Several results were labelled substance but are immediate from definitions.
- Two summaries dropped their hypotheses (84, 85).

## Findings and repairs

| # | Where | Kind | Repair |
|---|---|---|---|
| REV1 | 88 summary, PHIL2, row, 12 REV | error | emergent W never links under role wills; linking F-S is static only; "F-I does not embed F-S" restricted to static `Mixed` |
| REV2 | 90.THM14 | error (✓L too strong) | excluded middle on a free predicate; content claim argued; Lean docstring corrected |
| REV3 | 90.THM4, summary, row | overstatement | re-expressible with a placeholder bearer, which may be an orphan; "dissolves" withdrawn; the nonexistent THM6 corrected |
| REV4 | 90.THM15, PHIL3 | mislabelled | immediate; void, dilemma and override readings only |
| REV5 | 89 "others' will", THM10, row | by construction | stipulated by the `Legit` table; recognition and acceptance are not inputs |
| REV6 | 89 `accepted`/`procedure` vs 89.OPEN1 | fork silently resolved | THM14–15 and "unity without T_N" made conditional on 89.OPEN1 |
| REV7 | 89.THM15 | mislabelled, hypothesis dropped | immediate; "given all accepted" restored |
| REV8 | 89 "the two halves meet" | overstatement | "for example when", argued |
| REV9 | 86.THM4, covenant verdict, 08 REV | vacuous | tautological; "covenant T_S" argued |
| REV10 | 88 freedom claim | overstatement | only for "we do the same" |
| REV11 | 84 summary, glossary | hypothesis dropped | under uniform-encoding generation |
| REV12 | 85 summary, 25 REV | overstatement | only 63.THM1 checked; finer content needed "never, given A7" |
| REV13 | DEPENDENCIES A7 | stale | aligned with 83.REV6–7 |
| REV14 | P6 row, 81 row, glossary | minor | "toy model, criterion c′" |
| REV15 | 88.THM6 | minor | outside Ident; identity argued |
| REV16 | 90 secondary duties | minor drift toward deferred area | `SecInform` has no content and no end; remedy deferred with restoration |
| REV17 | 90 correlativity table, Lean docstring | minor | THM15 lives in `NormModel`; "only residue" argued |
| REV18 | layering | minor | see ARG1 |
| REV19 | 86 `regard_agree` | minor | restated in Lean with explicit g and g = W |

**91.ARG1 (REV18, layers).** `PrimarySense` adds no primitive. By 74.ARG1(e) its content is derived
(layer 1). It sits in layer 2 only because it imports `WillShape`, whose enrichment it uses. That is
recorded here as the reason. The script assigns by import, so a move would require splitting
`WillShape`. That split is not worth doing for a classification.

**91.ARG2 (the pattern, again).**
- Three of the four audits since 64 found the same fault: prose stronger than the Lean.
- New this time: **two definitional tautologies passed as results** (86.THM4, 89.THM15).
- **New standing check (g):** when a theorem is proved by `Iff.rfl`, `rfl` or one unfolding, mark it
  immediate, and ask whether the distinction it is meant to bear even occurs in its statement.

**Checked and found sound by the auditor:**
- the build: 721 theorems, no sorry, standard axioms only; the layer script passes;
- 83.REV1's Lean;
- 88.THM5's "exactly when" and the presence of the F-S/F-I caveat;
- 84.CEX1–2, 85.THM2–3, 87.THM1–2 and CEX1–3, 89.THM3 and THM6–9, 90.THM2, THM12 and CEX5;
- the forks T_S/T_N, correlative/non-correlative and override/extinction, each kept explicitly
  (except at REV6 and REV9);
- the literature markers;
- the REV pointers.

*[REV 92: REV1's gap is partly closed by 92.CEX5 (linking via selection).]*
