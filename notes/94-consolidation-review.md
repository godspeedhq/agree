# 94 — Consolidation review: what the four independent reviews found

*Stage 94. Date: 2026-12-11. This is step 1 of the user's consolidation plan after 93. Four
independent agents reviewed stages 00–93:*
- *core decomposition: notes/consolidation/core.md;*
- *a full Lean audit: notes/consolidation/lean-audit.md;*
- *an adversarial challenge to "every foundational question is answered":
  notes/consolidation/challenge.md;*
- *a return to the Father–Son–Spirit passages: notes/consolidation/scripture.md.*

*The reports are kept verbatim as evidence. This note records the verdicts, the repairs already made,
and the questions put to the user.*

## Plain-language summary

**93's claim that every foundational question was answered was false.** The challenge found two
questions the log never asked:
1. **Who supplies the space of outcomes, and how fine it is.** Verdicts depend on it: noon vs 1pm
   disagree, but "we meet" vs "we don't" agree (`fine_disagree`, `coarse_agree`).
2. **Why a promise binds.** The "everything from one's own acts" theory (T_S) relies on a power to
   promise that no act creates (`empty_can_promise`, `runHeld_inert`).

It also found:
- **Three answers that rest on foundational conditions:**
  - "overlap is the root" holds only under an honesty criterion stronger than uniformity
    (`disagreement_is_uniform_overlap`);
  - wills with degrees were never ruled out by argument;
  - commitment is already a will about a will.
- **One counterexample:** persistence matters for whether a **subgroup** still agrees
  (`pair_endures_not_persistence_free`).
- **One mismatch between concept and definition:** the core's "agreement" is **joint consistency**.
  Parties with no stance agree (`no_stance_agrees`). One incoherent party defeats everyone
  (`one_incoherent_kills`). It cannot tell agreement from coincidence.

**The Lean is reproducible and sound, but the traceability was weaker than claimed.**
- Four primitives (branching, time, choice, information) had paper independence proofs only. They are
  now machine-checked (`Consolidate.lean`). All of them hold **by construction**, over a free product
  of data.
- There were **three different formal definitions of T_S**, now reconciled (`Unify.lean`). In strict
  order, TS92 ⇒ TS90 ⇔ TS67 (all bearers). Results proved under the weaker definition had been cited as
  plain "T_S".
- **Time was not anchored in the foundation**, so the time-indexed modules were unconnected to the
  branching tree. It is now partly bridged: attitudes along one history transport to the tree, and
  58.THM1 holds on every branch (`covenant_endures_tree`). Attitudes that depend on the future are not
  covered.
- Missing bridges are now proved: Limits/Infinite ↔ Chains, Reconceive ↔ Trust, Powers ↔ Hohfeld,
  Belief ↔ Common, and JointWill.ov = agreementSet.

**The Scripture review:**
- **No passage says "one will"**: John 5:30 and Luke 22:42 name two wills.
- **The mathematics clarifies:**
  - "one will" vs "wills that cannot differ";
  - distinctness coming from asymmetric relations, not a symmetric "in";
  - Luke 22:42 as revision or divergence, not breach.
- **It cannot represent:** persons beyond an index, "of one substance", eternity, presence.
- **Lost:** giving and receiving, and reciprocal purpose.
- **Flattened:**
  - T_S needs a first moment;
  - delegation of authority (John 5:22, 5:27, 17:2) is missing;
  - μένω ("abide") was split into three structures.

**The core**, per the decomposition review:
- Agreement at one time needs five structures: tree, indexed choices, information, wills, evaluations.
  93's summary omitted evaluation.
- Thirteen further data, each separated by a machine-checked pair (mostly by construction), serve
  commitment, persistence, the normative state, and so on.
- There are nine components, acyclic once two mixed modules are split.

## Repairs made in this stage (Lean)

| File | Content | Status |
|---|---|---|
| `Consolidate.lean` | Padoa pairs `p1a_padoa`, `p1b_padoa`, `p2_choice_padoa`, `p2_types_padoa`, `p3_padoa`, `p5_padoa` (each by construction over `Prim`). Bridges: `undivided_iff`, `limits_nc_chains`, `chains_nc_not_limits`, `infinite_ia_iff_chains`, `fits_eq`, `believed_iff`, `expects_iff`, `restore_from_reconceive`, `toHBond_injective`, `bduty_iff`, `toFrame_laws`, `promise_duty`, `accept_power`, `revoke_immunity`, `entrenched_power` | ✓L |
| `Unify.lean` | Three T_S notions with `ts67_iff_ts90`, `ts90_iff_ts67_all`, `ts92_iff_clean`, `ts92_to_ts90`, `ts67_not_ts92`. Vows: `vts_traced`, `vts_reachable_iff`. A procedure-acceptance fork `accP`: `procedure_padoa`, `unity_iff_all_accepted_cond`, `unity_false_needs_tn`. Time: `transportC_spec`, `covenant_endures_on`, `glue_restrict`, `covenant_endures_tree`, `branching_not_glued`, `Ha_not_nat`. Bridges: `cg_K_eq_ck`, `cb_ne_ck`, `ov_eq_agreementSet` | ✓L |
| `Challenge.lean` | The challenge's counterexamples, kept as evidence | ✓L |

The build has 856 theorems, no sorry, and standard axioms only. Lean v4.36.0 and Mathlib `fc4f59e`
are pinned.

**94.REV1 (to 89, 91.REV6).** Accepting a **procedure** as a commitment is now an explicit fork
(`accP`), like accepting a **decision** (92's `ac`). The two forks are independent
(`forks_distinct`). 89.THM15 is the `accP = true` instance of `unity_iff_all_accepted_cond`.

**94.REV2 (to 81.THM1).** "Persistence is idle for agreement" holds for the **whole group in a fixed
population** only. For subgroups it fails (`pair_endures_not_persistence_free`).

**94.REV3 (to DEPENDENCIES §10).** "Each primitive backed by separating pairs" is now true in Lean.
All the pairs hold by construction over free data. They show that each notion reads its own datum, not
that the primitives are independent under further laws.

**94.REV4 (to 93).** 93's closure is withdrawn. The census is reopened with:
- two new F items: **94.F1**, the outcome space and its grain; **94.F2**, the binding norm;
- three conditional answers promoted to F: 84.OPEN1 (honesty criterion), A7 (degrees) and 82.OPEN1
  (wills about wills, as used by commitment);
- the Scripture gaps (giving and receiving, reciprocal purpose, μένω, delegation) added as open
  items.

## Decisions put to the user, and answers (2026-12-11)

- **94.F2, the binding norm:** make it explicit, and **investigate** whether it is irreducible rather
  than assuming it. Distinguish power, exercise, obligation and source. Keep T_S and T_N, and
  distinguish an independent obligation from an independent enabling rule. Formulate T_S without a
  first moment. Investigate grounding, checking circularity and regress. If underivable, prove
  independence. *(In progress.)*
- **The root:** rename it **joint consistency**, if accurate, and layer richer forms of agreement
  above it from separable properties. Distinguish neutrality, indifference, abstention, ignorance,
  compatibility, coincidence and agreement. Do not require the possibility of disagreement
  universally. Audit every "agreement" theorem. *(In progress.)*
- **Investigate now:** degrees of will; commitment as a will about a will; giving, reciprocal
  purpose and abiding. *(In progress.)*
- **94.F1, the outcome space:** the user did not answer. It stays open, and will be put to the user
  again.

*Standing check.*
- The verdicts above are the reviewers'. I checked the challenge's Lean (it compiles) and the
  traceability claims against the build.
- Results that are by construction are marked as such.
- Nothing has been declared stable.

*[REV 97: 94.F2 answered: binding power not derivable from acts and attitudes; every grounding route ends
in one explicit unconferred element.]*

*[REV 100: 94.F1 answered: the frame is an explicit parameter; its origin is idle for the verdict and
independent of the foundational mathematics, so it is kept as an assumption and deferred.]*
