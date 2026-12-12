# AGREE — provisional foundational release 1.0.0

*Released 2026-12-12, at stage 110. **Provisional.** A versioned snapshot of a candidate foundation,
not a claim that it is complete or stable. The major number follows the versioning rule below: since
0.1.0 the primitive list has changed (one datum added), which the rule counts as a major change.*

*How it was reached. After 0.1.0 the user decided the recorded questions (degrees, outcome space,
commitment) and asked for changing parties to be investigated as a possible foundational question
before release. Stages 104–107 carried this out; 108 re-synthesised and classified every remaining
question. An adversarial audit of 104–108 (notes/consolidation/audit-108.md) found 9 blocking
problems, repaired in 109 with two pieces of new work; a verification audit of 109
(notes/consolidation/audit-109.md) found 4 more, repaired in 110. No blocking finding stands. Two
audit rounds each found overstatements in the previous repairs, so a further round could find more.*

## What is released

- [notes/SYNTHESIS.md](notes/SYNTHESIS.md) (stages 00–101, with §11 for 104–107 and §12 for 109–110)
  and [notes/CORE.md](notes/CORE.md) (changes marked [108], [109], [110]).
- The research log [notes/00–110](notes/README.md), [DEPENDENCIES](notes/DEPENDENCIES.md),
  [GLOSSARY](notes/GLOSSARY.md), and the classification of every open label
  ([consolidation/open-classification.md](notes/consolidation/open-classification.md)).
- The Lean library [lean/Agree](lean/).

**Reproducibility:** Lean `leanprover/lean4:v4.36.0`; Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From `lean/`: `lake build`, then
`python -I scripts/axiom_report.py` and `python -I scripts/layer_check.py`. At release: 70 modules,
1423 theorems, 0 with `sorry`, 0 non-standard axioms, 0 missing, 0 Lean errors, no upward imports.

## What changed since 0.1.0

- **One minimal necessary foundational correction.** The presence record (who is present at each
  time) is added to the primitive data, conditional on changing membership (CORE §4.1 row 19). No law
  changes; nothing proved before is false; a fixed membership is "everyone always present" (107, 109).
- **Changing parties.** Joining, leaving and absence are stated over the presence record; splitting
  and merging enter by an extension (succession relation and heir rule). Nothing is inherited without
  an act. Breach after a split is relative to an heir rule. A 7 × 7 matrix of cases against
  consequences is filled (109 §B).
- **Degrees.** "Strong agreement" is three named properties (each above its own reference; the
  least keen above a common threshold; the total above a threshold), never interchangeable; they
  need no comparison, common levels and a common unit respectively (104).
- **Outcome space.** Lenient, strict and grain-respecting readings are kept as separate
  constructions with proved relations; the grain-respecting reading can never manufacture a verdict;
  incomparability is relative to admissible readings and distinct from ignorance; a grain's
  adequacy is relative to a stated purpose (105).
- **Commitment.** ext (a valid promise binds without sincere intent) is the user's **preferred**
  model, not a theorem; sinc and cont are kept. Understanding, genuineness and sincerity are
  independent; actual validity is fact, not assessment; present intention and resolve are distinct
  (106). Capacity as power is redundant; capacity as ability and coercion are expressible in the
  agency structure given extension data (an outcome map; for coercion also an acceptable set, a
  refusal cell and a baseline); understanding is a reading; genuineness is free (109–110).
- **Every recorded open question is classified** as a foundational correction, derived property,
  supported variation, independent extension or unresolved choice (108; open-classification).

## What it does not claim

- **Completeness or stability.** The major number records a change of primitives, not maturity.
- **Independence beyond what was shown.** Genuine separations: persistence (P6), the common scale,
  partly the joint will. Every other primitive is independent by construction, a reduction, or without
  evidence (CORE §4.1).
- **Coverage beyond its scope.** Agreement of wills only (not of facts or about norms). Splitting and
  merging only through the succession extension, with heir rules not yet wired into the multi-step
  bond (107.OPEN1). No map from histories to outcomes in the core (110.OPEN1).
- **Anything theological.** The Scripture sections are structural observations with editions named.
  No significance is given to the number three.
- **Forgiveness and restoration.** Deferred.

## Open at release (see open-classification.md)

- Possibly foundational: acts without an actor in the normative layer (challenge item 8); breach
  semantics and its unbridged notions; release in the powers model; whether fulfilment is the
  promiser's act (109.OPEN5); whether the core needs a history-to-outcome map (110.OPEN1).
- 84.OPEN1; J3′'s reliance on the act law; cont's bridge (argued only); "agree with" and the J6
  source variants; the lean-audit leftovers; the Scripture gaps.

## Versioning

- **Patch (x.y.z):** wording, index or tag corrections.
- **Minor (x.y.0):** new results that extend a component without changing the core's primitives or
  laws.
- **Major:** a change to the primitives, laws or scope.

---

## Previous release

### 0.1.0 (stage 103)

*Released 2026-12-11, at stage 103. **Provisional.** This is a versioned snapshot of a candidate
foundation for later scrutiny, not a claim that the foundation is complete or stable. Step 6 of the
consolidation plan adopted after stage 93: release only if the theory survives independent
adversarial scrutiny. The stage-102 audit (notes/consolidation/audit-102.md) found five blocking
issues. All five were wording or table corrections, needing no new mathematics, and all are
repaired in stage 103.*

#### What is released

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

#### What the release claims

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

#### What it does not claim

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

#### Open at release

Recorded in SYNTHESIS §8. They include:
- the user questions 95.Q1, 99.Q1–3, 100.Q1–3 and 101.Q1–4;
- 84.OPEN1 (the thin-senses claim is conditional on it);
- J3′'s dependence on the stipulated act law;
- cont's derivation, which is argued only;
- "agree with" and the J6 source variants;
- the remaining lean-audit items (157 warnings, about 150 uncited names, F8, F11, F15–F18);
- the Scripture gaps.

#### Versioning

- **Patch (0.1.x):** wording, index or tag corrections.
- **Minor (0.x.0):** new results that extend a component without changing the core's primitives or
  laws.
- **Major:** a change to the primitives, laws or scope.
