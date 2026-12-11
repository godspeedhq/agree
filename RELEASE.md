# AGREE — provisional foundational release 0.1.0

*Released 2026-12-11, at stage 103. **Provisional.** This is a versioned snapshot of a candidate
foundation for later scrutiny, not a claim that the foundation is complete or stable. Step 6 of the
consolidation plan adopted after stage 93: release only if the theory survives independent
adversarial scrutiny. The stage-102 audit (notes/consolidation/audit-102.md) found five blocking
issues. All five were wording or table corrections, needing no new mathematics, and all are
repaired in stage 103.*

## What is released

- **[notes/SYNTHESIS.md](notes/SYNTHESIS.md)**: the definitive synthesis of stages 00–101.
- **[notes/CORE.md](notes/CORE.md)**: the candidate foundational core. Each component is given with
  its responsibility, assumptions, guarantees, dependencies, composition, U/C/O/S class and Lean
  modules. It also gives the primitive data with the **kind** of independence evidence for each,
  and the six stipulated laws or assumptions (L1–L6).
- The research log [notes/00–103](notes/README.md), with [DEPENDENCIES](notes/DEPENDENCIES.md) and
  [GLOSSARY](notes/GLOSSARY.md).
- The Lean library [lean/Agree](lean/), at the counts in the last bullet below.

**Reproducibility:**
- Lean toolchain `leanprover/lean4:v4.36.0`.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (lean/lake-manifest.json).
- Check from `lean/` with `lake build`, then `python -I scripts/axiom_report.py` and
  `python -I scripts/layer_check.py`.
- At release: 64 modules, 1200 theorems, 0 with `sorry`, 0 non-standard axioms, 0 missing, 0 Lean
  errors, and no module imports from a higher layer.

## What the release claims

- **The root is joint consistency**: some outcome satisfies every party's will. It is relative to an
  explicit frame (the outcome set, its grain, and a reading mode). It is the log's earlier
  "agreement", renamed and not strengthened (98, 100).
- **Richer agreement is layered**: conjunctions of independently variable components (98). Joint
  consistency is necessary exactly for the forms that assert that the wills actually fit.
- **The normative layer** separates four things: power, its exercise, the resulting obligation, and
  the source of legitimacy. The binding rule is explicit and is needed for obligations that arise
  from acts (97).
- **Commitment** is two coexisting properties: an inner attitude and a bond (101).
- **Graded wills** need a common scale only for comparisons between people (99).
- **Every fork is kept as a supported variation** (SYNTHESIS §6). Among them: T_S / T_N; F-S / F-I;
  Hohfeld correlative / non-correlative; ext / sinc / cont; binary / ordinal / common-scale; outer /
  inner reading; the power-exercise law / intrinsic binding (unmodelled).

## What it does not claim

- **Completeness.** Stage 93's closure was withdrawn (94.REV4).
- **Independence beyond what was shown.** Most primitives are independent only by construction.
  Genuine separations are shown only for persistence (P6), the common scale, and partly for the joint
  will (CORE §4.1).
- **Coverage beyond its scope:**
  - **fixed populations only**: fission, fusion, entry and exit cannot be stated;
  - **agreement of wills only**: agreement on facts and about norms has no formal object beyond the
    attitude-blind root.
- **Anything theological.** The Scripture sections are structural observations with editions named,
  not doctrine. No significance is given to the number three.
- **Forgiveness and restoration.** Deferred.

## Open at release

Recorded in SYNTHESIS §8. They include:
- the user questions 95.Q1, 99.Q1–3, 100.Q1–3 and 101.Q1–4;
- 84.OPEN1 (the thin-senses claim is conditional on it);
- J3′'s dependence on the stipulated act law;
- cont's derivation, which is argued only;
- "agree with" and the J6 source variants;
- the remaining lean-audit items (157 warnings, about 150 uncited names, F8, F11, F15–F18);
- the Scripture gaps.

## Versioning

- **Patch (0.1.x):** wording, index or tag corrections.
- **Minor (0.x.0):** new results that extend a component without changing the core's primitives or
  laws.
- **Major:** a change to the primitives, laws or scope.
