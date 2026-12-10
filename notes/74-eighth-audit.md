# 74 — Eighth audit (stages 63–72)

*Stage 74. Date: 2026-12-10. An independent adversarial auditor reviewed 63–72 (notes, cited Lean,
layer script). I checked each finding against the sources before accepting it. All are accepted. The
repairs are made as [REV 74.REVn] markers at the places concerned, not as silent rewrites.*

## Plain-language summary

The audit found **3 errors, 9 overstatements and 6 minor problems**. The pattern is the familiar one:
- prose claiming more than the Lean proves;
- hypotheses dropped from summaries (64.ARG1(b) again);
- separations that hold by construction without saying so.

The most important repair concerns the **layers** of stage 68. Several modules filed as "derived,
no new primitive" in fact add a primitive and prove it cannot be defined. They are moved. The
layer-check script checks only imports, and it now says so.

No theorem was wrong. Every Lean statement matched or exceeded the claim it supports, once the claim
was stated correctly. The errors were in the reading.

## Findings and repairs

| # | Severity | Where | Problem | Repair |
|---|---|---|---|---|
| 1 | error | 68, layer script, 69 | `Restraint`, `Persons` (and now `Indwelling`) add primitives but were in layer 1; `Unformed` is not P1a; the check is import-only | moved to layer 2 / layer 3; script and 68.THM1 state import-only (REV1) |
| 2 | overstatement | 67 summary, P7 row | "cannot be defined from the rest", yet §3(a) allows a reductive T_N | "from acts and promises, by construction" (REV2) |
| 3 | error | 67 §3(f) | "structural theorems do not mention obligation" (07, 26, 29, 58, 66 do) | survival is for commitment-derived obligation; total obligation case by case (REV4) |
| 4 | error | glossary, 63 | "restoring trust in someone you thought perfect needs reconceiving" contradicts 63.CEX1 | the hypothesis is that **every** performance-predicting kind is perfect (REV16) |
| 5 | error | 70 §3 | "intermediate states first appear at three" (fails with self-dependence) | hypotheses added; argued (REV7) |
| 6 | overstatement | 70 §3 | public observation called a local/collective phenomenon | "multiplies the deterrent"; analogy marked [PHIL] (REV8) |
| 7 | overstatement | 70 summary, DEPENDENCIES | the link from 63's trust to deterrence presented as proved | marked argued; mechanical grim j stated (REV10) |
| 8 | overstatement | 66, glossary | "someone else" (self-dependence allowed); act-as-bound dropped | corrected (REV13) |
| 9 | minor | 66, 70 | conditional parties with empty conditions are forced vacuously | added (REV11) |
| 10 | minor | Normative.lean | docstrings said 64.THM1–3 | now 65.THM1–3 |
| 11 | overstatement | 67 | THM1, THM5, THM6 immediate or renamings, unmarked; compliance omitted from summary point 4 | marked; "if parties comply" (REV5) |
| 12 | overstatement | 67.DEF2 | "realise exactly" (no counterfactual in the model); "consent" = committing act | "intended to realise"; terminology fixed (REV3) |
| 13 | minor | 67 summary | the priority reading revises 60.DEF1 under T_S too | noted (REV6) |
| 14 | overstatement | 68 | layer 2 "each conservative" vs 68.ARG1; script's layer 4 ≠ notes' layer 4 | qualified; script label clarified (REV9) |
| 15 | minor | 68, 70 | Threshold's conjunctive case restated 66 without a bridge | `threshold_conj_eq_bindStep`, `threshold_conj_collapsible_eq` added to Bridges ✓L |
| 16 | overstatement | glossary | "busy chooser" characterisation without NC, NoBackBranch | hypotheses restated |
| 17 | minor | 69, 70 | John 17:3 edition forms; "has the shape of" near tautology; agent-read REF✓ | both forms given; weakened; marked agent-read (REV12, REV14) |
| 18 | minor | 60, 63, 65 | missing 60.OPEN3 → 67 pointer; 63.THM2 degenerate at b = 1; 65.THM3 states only one direction | pointer added; caveats recorded (REV15) |

## Layer assignment after 74 (`lean/scripts/layer_check.py`)

- **0 foundational:** Kernel, Knowledge, Profiles, Gluing, Tree, Primitives.
- **1 derived:** Common, Belief, Roles, Identity, Deference, Boundaries, Outcome, Cyclic, Embedding,
  Infinite, Limits, Chains.
  - Chains is a re-formalisation of P1/P2 on partial orders, not yet bridged to Tree (71.OPEN2).
- **2 optional extension:** Commitment, Normative, Trust, Obligation, Threshold, Reputation,
  ObligationFamilies, Restraint, Persons, Indwelling.
- **3 specialised model:** Messenger, PBelief, Perfections, Levels, Senses, Direction, Source,
  Witness, Freedoms, Unformed.
- **Integration (Lean only):** Bridges.

## 74.ARG1 (what the audits keep finding)

Eight audits in, the recurring failures are:
- **(a) hypotheses dropped** in summaries and glossary;
- **(b) by-construction separations** presented as discoveries;
- **(c) analogies promoted** to results.

The standing check (64.ARG1) catches these when it is applied. These were stages where it was
applied partly. Added to the check:
- **(d)** mark results that are immediate from definitions;
- **(e)** a layer assignment must be justified by what the module **adds**, not by what it imports.

Stage 73 already follows (d).
