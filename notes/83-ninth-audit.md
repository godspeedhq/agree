# 83 — Ninth audit (stages 73–82)

*Stage 83. Date: 2026-12-10. An independent adversarial audit of stages 73–82, their Lean and the
index changes. Method as in 64 and 74. It found 15 problems. Every finding was accepted, and each was
repaired by a [REV 83.REVn] marker at the place concerned. Nothing was silently rewritten.*

## Plain-language summary

The most serious problem was in stage 81 (persistence).
- Its main counterexample claimed that four natural tests of "same party" all fail to say who is
  who. In the model, three of those tests could never tell anyone apart, whatever happened.
- The repair is in Lean. A causal test that actually looks at the later party **does** tell parties
  apart when information is private, and **fails** once everything is disclosed.
- So the honest result is narrower and sharper: **after full disclosure, memory and causal links
  cannot fix who is who**, and whether a promise was broken depends on that.

The other findings were overstatements, which have now been narrowed:
- results proved for one rule but stated for all (73);
- "nothing is lost" proved for only one kind of structured will (82);
- a symmetry claim that holds for outcomes but was extended to parties (76);
- "finite" where "finite-depth" was meant (77);
- census counts presented as current when they were from an earlier stage (79).

One layering error: the general theory of trees (`Chains`) sat above its own special case. It is now
in layer 0.

## Findings and repairs

| # | Where | Kind | Repair |
|---|---|---|---|
| REV1 | 81.CEX2, `Persistence.lean` | error | (b)–(d) cannot discriminate in the model. New `CausalInfo`, `causalInfo_private_discriminates`, `causalInfo_public_all`, `disclosure_breaks_criteria` ✓L; verdict restated as "after full disclosure" |
| REV2 | 81 summary, P6 row, glossary | overstatement | breach and keeping ✓L (toy); entitlement and records argued |
| REV3 | 73 (provenance), glossary | overstatement (circular) | irreflexivity assumes a ≠ b; it discerns, it does not ground distinctness (10.OPEN2 stays open); "only" dropped |
| REV4 | 73.THM5 | error (mislabelled general) | relabelled [model: rule `track`, threshold 1], with counterexample |
| REV5 | 73 summary | minor | "partitions", not "information" |
| REV6 | 82 summary | overstatement | bijective for conditional wills only; covenants lossy only in agreement-irrelevant ways; priorities and reasons argued |
| REV7 | 82 limits, 82 row | error | uniformity is the operative condition; "outcomes not made of wills" is not formalised; the hypothesis is restored in the row |
| REV8 | 82 | overstatement, minor | "the one place" is the one found; laws are stipulated, so CEX4 holds by construction; `[Nonempty ι]` restored |
| REV9 | 80 | by construction, unmarked | CEX4 marked by construction; "the group" means the whole group; mechanism and leader claims argued |
| REV10 | 76.ARG1 | error | outcome symmetries only; the T_S (party) version needs the joint group and is argued |
| REV11 | 75.ARG1, PHIL1 | overstatement | the fixed asymmetry may be a mere convention; "singled out", not "better" |
| REV12 | 77 | overstatement | "finite-depth"; the bridge covers NC, IA, realisation and 14.THM2, not 38 |
| REV13 | layers, 68:47 | layering | `Chains` moved to layer 0; REV at 68 |
| REV14 | 79 census | classification, stale | 50.OPEN1 answered (modulo 71.DOUBT1); 14.OPEN2 placement; counts dated |
| REV15 | DEPENDENCIES 81, 82 rows | minor | rows list theorem labels, not whole stages |

**83.REV13 (layers).**
- `Chains` formalises P1/P2 directly, and since 77 the inductive `Tree` is an instance of it.
- By 74.ARG1(e), a module belongs in the layer of what it adds. `Chains` adds the primitives in
  general form, so it belongs in layer 0 alongside `Tree`.
- `Escape` and `NeutralRules` stay in layer 1, because they derive results and add no primitive.

**Checked and found sound by the auditor:**
- the build: 559 theorems at the time, no sorry, no non-standard axioms; the layer script passes;
- Greek in 73 against TR 1894 and Nestle 1904 (Heb 5:8; John 17:21; John 14:10), with editions
  named;
- 75 makes no claim that objective good exists;
- the theorems of 76–78, 80 and 81 not listed above match their Lean;
- the REV pointers and DEPENDENCIES rows have no duplicates.

**83.ARG1 (the pattern).** As in 64 and 74, the errors are almost all in the **prose above** correct
Lean: summaries generalise from a model, or drop a hypothesis.
- REV1 is the exception: the model itself was weaker than its description. The criteria were defined
  so as to be unable to discriminate.
- *Lesson, added to the standing check as (f):* when a counterexample says "every criterion is
  satisfied", check that each criterion **could** fail in some model. A criterion that holds for
  every pairing proves nothing about it.
