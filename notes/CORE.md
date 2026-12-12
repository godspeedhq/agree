# AGREE: the candidate foundational core and its components

*Consolidation document, stage 102 (covers 00–101). It is a candidate core, not a declared one: DEPENDENCIES
§10 declares no stable core, and 94.REV4 withdrew 93's closure. It builds on the stage-94 core review
(notes/consolidation/core.md, written at stage 93) and updates it for stages 94–101. Citations follow
SYNTHESIS.md: note labels such as 97.THM4, Lean names in backticks. Strength tags: [immediate],
[by construction], [substantive], [argued].*

*Status: the findings A1–A18 of the stage-102 adversarial audit
([consolidation/audit-102.md](consolidation/audit-102.md)) have been applied to this document. In
particular, §4.1 now classifies every primitive by the kind of its independence evidence, §4.2 is
the single list of stipulated laws and explicit assumptions, and §6 states the scope boundaries of
the core.*

*Update at stage 108: the results of the bounded investigations 104–107 (user decisions after
release 0.1.0) are entered here; every change is marked [108]. 108 classifies every remaining
question ([110] the questions decided after 103 and SYNTHESIS §8; every open label is classified
in consolidation/open-classification.md and 110). ~~No necessary foundational correction was found; the scope statement for fixed populations
is corrected (§6).~~ [109] The stage-108 audit (109) found that the presence record is a new datum
added to the primitive list, so changing parties required one **minimal necessary foundational
correction** (a conditional datum; no law changed; nothing proved before is false). Passages
corrected by 109 are marked [109].* *[110] The verification audit of 109
([consolidation/audit-109.md](consolidation/audit-109.md)) found that "derived from B" overstated
capacity as ability and coercion: both are expressible in B only given data CORE lacks (an outcome
map; for coercion also an acceptable set, a refusal cell and a baseline). Passages corrected by 110
are marked [110].*

**The aim** is irreducible complexity, not artificial simplicity. A component is kept separate when
a machine-checked pair (or a stated law) separates it from the others. It is merged only when a
bridge theorem identifies it with existing structure.

## 0. Classes

These follow core.md §3, which 94 adopted.

| Class | Meaning |
|---|---|
| **U** universal | needed for agreement in every form the log studies, under every fork |
| **C** conditional | holds or is needed only under a named fork branch or hypothesis |
| **O** optional | an extension needed only for some targets (e.g. attribution, agreement-that on necessary matters) |
| **S** specialised | a particular model with extra parameters (probabilities, discounting, rounds) |
| D, X | derived (no new structure) and integration (bridges only); used for modules, not components |

A component can be U in its primitive and D in most of its theorems.

---

## 1. Overview of the components

| # | Component | Class | Primitive or datum it carries | Main Lean modules |
|---|---|---|---|---|
| F | Outcome frame | U (as a parameter) | (X, grain q, reading mode), admissible readings | `OutcomeSpace`, `Profiles` |
| B | Branching and choice | U | tree of moments (P1a, order P1b), NC choice partitions (P2), act types | `Chains`, `Tree`, `TreeBridge`, `Escape`, `Limits`, `Infinite`, `Outcome` |
| I | Information and knowledge | U (partitions); O (belief, p-belief) | partitions (P3); plausibility for belief | `Knowledge`, `Common`, `Belief`, `Witness`, `Messenger`, `PBelief`, `Persons` |
| W | Wills and attitudes | U | set-wills at each level (P4a), evaluations (P4b), update laws | `Profiles`, `Primitives`, `WillShape`, `WillOrders`, `Scales`, `Restraint` |
| L | Role laws | U, but **stipulated** | act law (will guides choice), information law | `WillShape`, `Scales` |
| R | Joint consistency and layered forms | U (root); C/O (richer forms) | none new: JC is derived from W; components draw on I, B, T | `AgreementLayers`, `Gluing`, `Cyclic`, `Embedding`, `PrimarySense`, `Boundaries` |
| A | Aggregation, neutrality, difference-making | D over W | rules over profiles; mechanisms (O) | `Profiles` (rules), `Roles`, `NeutralRules`, `Deference`, `Intervene`, `Direction` |
| T | Time and abiding | U for covenant; O for agreement at a time | ℕ/ℤ clock for attitudes, partly bridged to B | `Commitment`, `Abide`, `Unformed`, `Unify` (time) |
| P | Persistence and attribution | O (C for subgroup endurance) | identification across times (P6) | `Persistence` |
| N | Normative layer | C (every result relative to T_S/T_N and readings) | R₀; bonds (bearer, owedTo, ben, source, content); powers with levels; entrenchment; **binding rule E** (for obligations arising from acts) | `Obligation`, `Directed`, `Hohfeld`, `Powers`, `BindingNorm`, `Normative`, `Threshold`, `ObligationFamilies`, `ReductiveTN`, `Collective` (sources) |
| C | Commitment (attitude and bond) | C (ext/sinc/cont) | the **validity record** (101); otherwise no new kind: attitude from W reflexively, bond from N (bridged for ext and sinc only) | `WillOrders` (§2), `AttitudeBond`, `Restraint` |
| J | Joint will and collectives | C (F-S/F-I; accP/ac) | joint will W (P4ˢ) under F-S; choice record; protocol | `JointWill`, `UnityLink`, `Collective`, `Powers` §7–9, `Indwelling` |
| E | Optional enrichments | O | description layer, awareness growth, mechanisms, entity provenance, standard g | `Reconceive`, `Intervene`, `Persons`, `UnityLink` §B |
| S | Specialised models | S | probability, discount, rounds, kinds | `Trust`, `Reputation`, `PBelief`, `Senses`, `Levels`, `Perfections`, `Source`, `Freedoms`, `Messenger` |
| X | Integration | X | — | `Bridges`, `TreeBridge`, `Consolidate`, `Unify`, `Challenge` |

---

## 2. The components in detail

### F. Outcome frame

- **Responsibility.** Fix what an agreement claim is about: the outcome set X, its grain (a map
  q : X → Y lumping outcomes together), the reading mode for wills finer than the grain (outer,
  inner, or restriction to saturated wills), and, for "incomparable", a class of admissible readings.
- **Assumptions.**
  - A frame is **given** for every verdict, **relative to well-founded time**: on ℕ-time with strict
    priority, requiring agreed frames regresses unless some frame was not agreed (100.THM14–16; the
    Lean content is the well-foundedness of ℕ, `no_infinite_descent` [immediate]). On ℤ-time a
    beginningless tower of agreed frames is consistent (100 [REV 102]), and that variant is kept
    (SYNTHESIS §6).
  - The mechanism that establishes the frame is independent of the foundational mathematics and is
    deferred (100.PHIL1). Its origin is a free label (`Origin`), used only to show it is idle.
- **Guarantees.**
  - Origin is idle for the verdict; legitimacy can still differ (`origin_idle`, `legitimacy_padoa`,
    100.THM19, CEX7) [by construction].
  - Pullback reflects JC (`jc_of_jc_pull`). With at least one party it preserves JC for every profile
    iff q is surjective (`jc_pull_iff`, `jc_pull_preserves_iff_surjective`, 100.THM2).
  - Outer coarsening preserves JC and can create concord (`jc_push`, `coarsening_creates_concord`);
    two-party disagreement survives iff q is injective (`push_reflects_iff_injective`) [substantive].
  - Inner coarsening can destroy JC (`inner_destroys_jc`). For saturated wills and a **surjective** q
    the readings coincide (`inner_eq_push_of_saturated`); without surjectivity they can differ
    (`saturated_needs_surjective`).
  - Robust agreement over all candidate grains = agreement at the finest (`robust_agree_iff_finest`).
  - Agreement about the matter and within it are independent (`about_within_independent`).
  - Incomparability is distinct from ignorance (100.CEX4–6), but bare comparability is trivial
    (`comparable_unit`), so it is relative to admissible readings.
  - **[108] Three named readings** (105): *lenient* (the outer reading, `push`), *strict* (the inner
    reading, `inner`) and *grain-respecting* (defined only when every will is saturated for q).
    With a surjective grain the grain-respecting reading is defined exactly when strict equals
    lenient (`respects_iff_inner_eq_push`). Where defined it returns the fine verdict, and otherwise
    "incomparable" (`respecting_fine_or_incomparable`; [109] with at least one party), so it can never manufacture agreement or
    disagreement. With a surjective grain and at least one party, all three coincide iff the wills
    respect the grain (`readings_coincide_iff`). On one frame they can give three different verdicts
    (`three_readings_diverge`).
  - **[108] A claim names its frame.** Neither the reading nor the grain can be dropped from a claim
    without changing some verdict (`reading_not_droppable`, `grain_not_droppable`).
  - **[108] Three notions of incomparability** (105.DEF3): under one reading; under every admissible
    reading; not known to be comparable. They are distinct (105.THM6–7, `undetermined_independent`).
    If the lenient or strict reading is admissible, "incomparable under every admissible reading" is
    impossible (`not_all_of_homogeneous`).
  - **[108] Grain relative to purpose (an extension).** A purpose is stated data: the distinctions it
    requires, given as a map p. A grain is *adequate* if it merges none of them (`Adequate`). An
    adequate grain preserves every verdict for wills that draw only purpose-required distinctions
    (`adequate_preserves_verdict`; [109] for a surjective grain and at least one party; without
    surjectivity it fails). Manufactured concord then always merges a purpose-required
    distinction (`manufacture_merges_required`). Inadequacy and change of verdict come apart both
    ways (105.CEX5–6), so coarsening is not illegitimate as such.
- **Dependencies.** None on other components. W's profiles are typed over X; I enters only for
  `KnowsVerdict`.
- **Composition.** Every result of R, W and A is read "at (X, grain, mode)". Most of the log works
  at one fixed X, where the mode is idle. 98's `AgreeOn` silently uses the outer mode (100.REV1), so
  `trichotomy` is stated for the outer reading.
- **Class.** U as a parameter. [108] The reading is a **supported variation** with three named
  constructions (lenient, strict, grain-respecting), kept apart by the user's decision after 103;
  no claim may silently substitute one for another. 98's `AgreeOn` uses the lenient reading.
- **Stipulation.** The frame is an explicit assumption, not a derived structure.
- **Lean.** `OutcomeSpace` (integration layer), over 98's `HProfile`.

### B. Branching and choice

- **Responsibility.** Possible courses of events; who chooses what and when; independence of choices;
  realisation of plans.
- **Assumptions.** S1 tree (`Chains.IsTree`: no backward branching, common root, histories as maximal
  chains); A2 (NC); A12 where strategies are used; dependent choice and Zorn for infinite cases;
  `Live` for the Tree ↔ Chains bridge.
- **Guarantees.** 14.THM1–2, 32.THM1–2, 38.THM1, 71 (`Chains.characterisation`), 77
  (`TreeBridge.path_bijective`), 78.THM3 (`Escape.robust_iff`), 50.THM2, 62.CEX2; act-type
  identification is idle for JC (87.THM2 `overlap_invariant`, immediate). See SYNTHESIS §5.1.
- **Independence.** `p1a_padoa`, `p1b_padoa`, `p2_choice_padoa`, `p2_types_padoa`,
  `Directed.identification_padoa` [all by construction]; `plurality_underdetermined` (81.THM5).
- **Dependencies.** K (kernel infrastructure) only.
- **Composition.** `Tree` is a special case of `Chains` given `Live` (77). `Limits` and `Infinite` are
  bridged to `Chains` since 94 (`limits_nc_chains`, `infinite_ia_iff_chains`; `Limits.NC` is strictly
  stronger, `chains_nc_not_limits`). `TreeBridge` does not transport 38.THM1, the but-for source or
  group agency (core.md §1.4).
- **Class.** U.

### I. Information and knowledge

- **Responsibility.** What each party can tell apart; knowledge, common knowledge, belief, testimony,
  sufficiency.
- **Assumptions.** P3 partitions; A6 (S5) for `Knows`; plausibility `pl` for `Belief` (KD45);
  probability for `PBelief`.
- **Guarantees.** 27.THM1–6, 33.THM1–4, 35, 36.THM1, 39.THM2, 43.THM1, 46, 49, 60.THM1, 69
  (SYNTHESIS §5.2). 94: `Unify.cg_K_eq_ck` bridges Belief's operator CK to `Common.CK`.
- **Independence.** `p3_padoa` [by construction]. Belief is not definable from partitions (factivity),
  argued only; no Padoa pair separates plausibility (core.md §1.1).
- **Dependencies.** K only. W enters only inside models (knowledge-conditioned wills).
- **Composition.** The most self-contained component. It feeds R (knowledge components of the layered
  forms), F (`KnowsVerdict`), N (60's entitlement and expectation) and the validity record of C
  ("understood", 101.Q2/Q4).
- **Class.** U for partitions; O for belief and p-belief.

### W. Wills and attitudes

- **Responsibility.** What each party accepts (will), what it prefers (evaluation), and how attitudes
  are shaped: conditional, graded, second-order.
- **Assumptions.**
  - P4a: at each level a will is a set (A7 as revised; 95.CEX3).
  - P4b: evaluation as a preorder, equivalently a chain of threshold sets (20.THM4).
  - Graph enrichment for conditional wills (82.THM1), with uniformity as the honesty criterion
    (83.REV7; 84.OPEN1 open).
  - Graded wills (95.DEF1) are a supported variation. A common scale is a hypothesis used only for
    interpersonal comparison (99.DEF1).
  - [108] Binary and graded wills are both kept; neither is claimed as the nature of will. "Strong
    agreement" is three named properties, never interchangeable (104.DEF1): **S1**, every party
    above its own reference point; **S2**, the minimum above a threshold on a common scale; **S3**,
    the aggregate above a threshold. A common scale is an **alignment**, a datum that may be supplied
    from outside, established by a calibrating case, or itself agreed (104.THM5, THM9).
- **Guarantees.** 82.THM1–4, 82.CEX3; 20.THM1; 29.THM3; 95.THM1–6; 99.THM1–6 (SYNTHESIS §5.3).
  [108] 104: S1 needs no interpersonal comparison (`refStrong_rescale`) and with anchor outcomes is
  a function of the orderings alone (`anchorStrong_ordinal`). S2 needs common levels
  (`minStrong_common_rescale`; not `minStrong_not_perParty_translation`). S3 needs a common unit
  (`sumStrong_translation`; not `sumStrong_not_common_monotone`). A high aggregate does not give S2
  or S1 (`sumStrong_not_minStrong`). S2 gives S3 at the same threshold when c ≥ 0
  (`sumStrong_of_minStrong_nonneg`), and [109] fails for every c < 0 when there are at least two
  parties (`minStrong_not_sumStrong_neg`); with one party S2 and S3 coincide. S2 and S3 verdicts depend on
  the alignment with the orderings fixed (`alignment_matters`).
- **Independence.** `will_not_from_evaluation`, `evaluation_not_from_will`,
  `graded_will_not_from_evaluation` [all by construction]; `common_graded_not_ordinal` [genuine,
  elementary]; Cantor (`no_space_records_all_wills`,
  `no_universal_profile_space`) bounds the material for self-inclusive wills.
- **Dependencies.** F (the outcome type). Nothing else.
- **Composition.** W is the hub. JC (R) is defined on W's profiles; A's rules take W's profiles; T's
  trajectories are W-profiles over time; C's attitude is W applied reflexively; N's obligations are
  satisfied by the same sets (72.THM1). Three representations of degree coexist: binary, ordinal
  (a chain of binary wills, `cuts_chain`), and common-scale (one extra datum, 99.THM6).
- **Class.** U (P4a, P4b). Graded-with-common-scale is O.

### L. Role laws (stipulated)

- **Responsibility.** Make a set a **will** rather than a belief, wish or evaluation, by how it
  updates and how it relates to action.
- **Assumptions (stipulated, 82.PHIL2).**
  - An information law: invariant (will) vs conditioning (belief).
  - An act law: acts are drawn from will ∩ feasible (`Guides`; `GuidesG` for graded wills).
- **Guarantees.**
  - `law_padoa` (82.CEX4): the same static profile under different laws gives different agreement.
  - `guidesG_rescale` (99.THM4): the act law sees only the ordering.
  - `role_from_law` (99.THM5): with the act law, a choice law and a divergence (costly restraint), the
    will is implicitly defined. `role_underdetermined_without_divergence` and `role_not_from_material`
    show both hypotheses are needed.
- **Dependencies.** W, B (feasibility).
- **Composition.** J3′ (non-coincidence, R) rests on the act law (98). The will/evaluation **role**
  distinction rests on it (99). Evaluation has no formalised law of its own (99 doubts).
- **Class.** U, but stipulated. It carries two of the six stipulated laws and explicit assumptions
  listed in §4.2 (L1 and L2).
- **Lean.** `WillShape` (§5), `Scales`.

### R. Joint consistency and layered forms

- **Responsibility.** The root relation among wills, and the richer forms of agreement as conjunctions
  of independent components.
- **Assumptions.** A frame (F); a profile (W). For the components: records (distinctness), I
  (knowledge), a response map (J3′), T (commitment), B (realisation).
- **Guarantees.** 98.THM0–6 (SYNTHESIS §2–3). The gluing theory: 28.THM1–2, 11.COR1, 41/61. The thin
  senses as JC under uniform encodings (84.THM1, immediate), conditional on 84.OPEN1. JC is necessary
  exactly for the factive forms and sufficient for none (layers.md §1.2).
- **Independence.** `seven_combinations`; `agr23_padoa`; `snapshot_padoa`; `compatible_not_aligned`,
  `aligned_not_jc`; `jc_not_realised`; `committed_not_jc`.
- **Dependencies.** W and F for the root. The richer forms depend on I, B, T and L as listed.
- **Composition.** The root is bridged to every earlier "agreement" notion (`jc_iff_commitment_agr`,
  `jc_iff_jointlySatisfiable`, `jc_iff_overlapAgr_id`, `Unify.ov_eq_agreementSet`). `Levels` is partly
  bridged (`k1_jc`); `Senses` and `Perfections` are not (68.OPEN1). Linking covenants are **not** a
  conjunction of R-components; they need J (98.PHIL1).
- **Class.** U for JC; C or O for each richer form (each form is an optional conjunction).
- **Note.** R adds no primitive. It is a derived component with its own vocabulary.

### A. Aggregation, neutrality and difference-making

- **Responsibility.** Rules from profiles to outcomes; leaders, deference, tie-breaking; when a neutral
  rule exists; who makes a difference.
- **Assumptions.** W; A4 for difference-makers; a domain of rules; a mechanism datum for
  interventions (O).
- **Guarantees.** 09.THM3, 17.THM1, 26.THM2/5, 76.THM3, 75.THM1, 80, 39–40, 55 (SYNTHESIS §5.4).
- **Dependencies.** W.
- **Composition.** Shares `Profile` and `agreementSet` with W. Its impossibility theorems constrain N:
  any reductive T_N(good) standard inherits 17.THM1 (75). Voting rules (92.OPEN1) belong here.
- **Class.** D over W; mechanisms O.

### T. Time and abiding

- **Responsibility.** How attitudes change over time; non-narrowing; endurance; records; abiding as
  a general stability property.
- **Assumptions.** A clock for attitudes (ℕ in most modules, ℤ in `Unformed` and `BindingNorm`; any
  preorder for `Abides`). W.
- **Guarantees.** 58.THM1–8; 07.THM3; 59.THM2; 96.THM1–3, CEX1–2; 94's transport
  (`covenant_endures_tree`) (SYNTHESIS §5.5).
- **Independence.** `Commitment.strangers_model` (agreement now, disagreement later); `p1b_padoa`.
- **Dependencies.** W; B only for 58.THM6–8 and the Unify transport.
- **Composition.** The clock is partly bridged to B's moment order: attitudes along one history
  transport, but attitudes that depend on the future do not glue across branches
  (`branching_not_glued`). Dense time is not covered (challenge item 9; 97 doubts).
- **Class.** U for covenant and every over-time target; O for agreement at a time.

### P. Persistence and attribution

- **Responsibility.** Who at t+1 is who at t; hence who breached, kept, departed; whose record and
  whose claim.
- **Assumptions.** A1; identification as a permutation per time (constant population); T.
  [108] For a variable population: a **presence record** Pres : ℕ → Set ι over a fixed universe of
  possible parties (107.DEF1) — [109] a **new datum** (§4.1 row 19), not derived; the fixed population is `Pres t = univ` (`jcon_univ_iff`). For
  splitting and merging: a **succession relation** and, at splits only ([110] among total rules; with extinction, at
  every succession), an **heir rule** (107.DEF3–4),
  an extension (component E).
- **Guarantees.** 81.THM1 (whole group, fixed population: `agr_relabel`), 81.THM2, 83.REV1, 88.THM7,
  90.CEX3, 96.THM4 (SYNTHESIS §5.6).
  [108] 107: agreement of the present parties is the root on a subtype (`jcon_iff_subtype`).
  Joining can end agreement and leaving can create it, with every will fixed
  (`join_ends_leave_creates`); covenant endures under replacement if each joiner accepts on arrival
  (`covenant_endures_pop`). No bond is inherited without the newcomer's act
  (`no_inheritance_without_act`, `inheritance_needs_assumption`). Departure ends membership duties
  and leaves personal bonds (`departure_two_ways`). [109] Among **total** heir rules, a split is exactly
  where a rule must be chosen (`split_iff_rule_choice`); once extinction (a non-total rule) is
  admitted, carry vs extinguish is a choice at every non-empty succession, merges included (109); and breach after it is relative to that rule
  (`breach_needs_rule`); the bijective case recovers 81 (`breachH_recovers_81`). A merger needs no
  rule but can make one holder's duties jointly impossible (`merge_conflict`). Collective continuity
  criteria are non-unique (`ship_identity`, `continuity_criteria_differ`). Bonds follow the person
  and role authority the role (`role_change`).
- **Independence.** `kept_not_definable_from_slices` [by construction]; `disclosure_breaks_criteria`
  [substantive]; `Challenge.pair_endures_not_persistence_free`.
- **Dependencies.** T.
- **Composition.** Clean for notions invariant under `Relabel` (`agr_relabel`, `JointWill.Wof_relabel`,
  `Hohfeld.claimed_relabel`). Needs a fixed identification for breach, keeping, departure, orphan
  claims, subgroup endurance and abiding.
- **Class.** O for whole-group agreement; C (needed) for subgroup endurance and all attribution.

### N. Normative layer

- **Responsibility.** Obligations, their sources, direction and beneficiaries; Hohfeld's eight
  positions; powers as state-changing acts (with levels for delegation); exit; networks of
  conditional covenants; why a promise binds.
- **Assumptions.**
  - **The binding rule E** (who may bind themselves when), or a conferring power, or a bridge `cv`.
    It is needed for obligations to **arise from acts**: every obligation under T_S, and the
    act-generated obligations under T_N. T_N's uncreated obligations bind without it (an `indep` duty
    in R₀ persists under every E, the empty rule included: `indep_persists_anyRule`). **Within models
    where every normative change exercises a held power** (97.PHIL2), and for the conferral and
    convention routes modelled, every grounding route ends in one unconferred element (97.PHIL1). In
    Lean this rests on `g_inert` for the one grounding model built (grant, adopt, bridge `cv`) and on
    `no_bootstrap`, which is immediate because its hypothesis is that modelling law.
  - **The modelling law** that every normative change exercises a held power (97.PHIL2). This is one
    branch of a fork whose other branch (promises bind intrinsically) is **unmodelled** (SYNTHESIS
    §6); every N result is conditional on it.
  - An initial state R₀ (T_S: no duties and no powers; T_N: richer).
  - A fixed act repertoire (92.THM1); power levels (96); the acceptance flags `ac` and `accP`.
  - Bridge principles where named: act-as-bound for networks (74.REV13), compliance and priority
    (67, 68.ARG1), entitlement (60).
  - Which acts count as valid is read from C's validity record only in `AttitudeBond` (101); the 92/97
    run itself has no validity record, so N does not depend on C.
- **Guarantees.** 60, 65, 66, 67, 70, 72, 87, 90, 92, 94 (Unify T_S notions, vows), 96.THM6–9, 97
  (SYNTHESIS §5.8). Central: 97.THM4 `tsR_iff_clean` (T_S ⇔ clean start, for every E); 97.THM5
  `tsorig_iff` (T_S on ℤ per obligation); 97.THM7–9 (grounding).
- **Independence.** `rule_padoa`, `bridge_padoa`, `tn_padoa`, `indep_not_determined`,
  `tn_direction_padoa`, `no_benefit_rule_ts`/`_tn`, `collective_padoa`, `procedure_padoa`,
  `acceptance_padoa`.
- **Dependencies.** W and A (72, 75); T through `UnityLink` and `Persistence`; not B (obligations are
  sets of histories, with no tree); I for 60.
- **Composition.**
  - Bridged: `Bridges.threshold_conj_eq_bindStep`; `Hohfeld.owed_iff_bduty`; `Directed.DirModel`
    extends `Obligation.NormModel`; since 94, Powers ↔ Hohfeld (`toHBond_injective`, `toFrame_laws`,
    losing the content-relativity of powers, `power_content_free`); three T_S notions ordered
    (`ts92_to_ts90`, `ts67_iff_ts90`, `ts67_not_ts92`); `runR_univ` (92's law = 97's with E univ).
  - Not bridged: `Bridges.ts_network` is a tautology (lean-audit F7; the theorem is unchanged, and
    its docstring now marks it an immediate restatement, 102.REV1); release exists in
    `AttitudeBond` but not in the 92/97 run; acts have no actor and no simultaneity (challenge item 8).
  - Conservativity: N is conservative over W only without bridge principles (68.ARG1, 74.REV9).
- **Class.** C. Every result is relative to the power-exercise law (97.PHIL2; its rival, intrinsic
  binding, is unmodelled), the T_S/T_N start, correlativity, the invalid-promise reading, the
  acceptance flags and the named bridge principles.

### C. Commitment: attitude and bond

- **Responsibility.** Commitment as an inner attitude (a will about one's own will) and as a bond (an
  obligation created by a valid promise), and how they are linked.
- **Assumptions.** W at second (and argued third) order; N's binding rule; the **validity record**
  (101: capacity, uncoerced, understood, genuine), which is C's own free data; a binding mode
  ext / sinc / cont; `rv` (revocation permitted); `pre` (initial bond, the T_N case).
- **Guarantees.** 95.THM4–5, CEX3–4; 101.THM1–7 (SYNTHESIS §5.9). The attitude needs no hierarchy
  (95.THM6). Divided wills are level conflicts, not breaches (95.CEX4). 101.THM1 (`six_realise`),
  `no_private_extinction` and `promiser_cannot_exit` assume `m ≠ .cont`.
- **Independence.** `famK_not_principal`; `sinc_private_padoa`; `defect_vs_insincerity`
  (definitional); `Restraint.commitment_not_definable` (from first-order wills).
- **Dependencies.** W (attitude), N (bond), T (trajectories), I ([108] understanding read as the
  promiser's knowledge of the content, `und_derived` — [109] a reading set by construction, whose
  adoption is unresolved, 106.OPEN1; under it the ext bond is not fully public, `und_private`).
- **[108] The validity fields, one by one** (106.THM5). They are not forced into one structure.
  *Understanding* ~~derives from I~~ [109] **can be read** in I: the promiser knows which content the
  act commits it to (`und_derived`, a definable reading set by construction; adopting it is UPC,
  106.OPEN1). *Capacity* read as a power is redundant with E (`cap_power_idle`); read as ability
  it is a real condition ~~needing a minimal extension~~ (`cap_ability_bound`) [109] ~~**derived from
  B**~~ [110] **expressible in B given an outcome map**: a real cell of the promiser's choice partition
  guaranteeing the content, given a map from histories to outcomes and a B moment for the act,
  neither of which is in CORE (`canSee_abilityOf` [an unfolding], `ability_representable_iff`,
  `bound_iff_ableB` [by construction]). Class: IE (the map) + DP over it. *Freedom from coercion*
  is not derivable from 34's freedoms (`coerced_with_all_freedoms`; [109] by construction, since
  `Coerced` does not read 34's data). [109] Against B and W it ~~derives given a baseline~~ [110] is
  **definable over B given further data**: an outcome map, an acceptable set (a reading of W, not
  formally tied to it), a refusal cell and a baseline cell. Attribution, defined from the baseline in
  `toCoGround`, is then redundant (`coerced_toCoGround` [by construction], `coercedB_iff`
  [immediate], `not_coercedB_of_no_dm`). The baseline is the datum argued to be normative
  (`baseline_free`, by construction; 109.ARG1). Class: IE (those data) + DP over them. *Genuineness* stays free data
  (`gen_free`). Actual validity is fact, not anyone's assessment: the promisee can be wrong about it
  and it can be unobservable to everyone while the bond is fixed (`fact_vs_knowledge`,
  `validity_unobservable`). A bond that tracks the promisee's assessment is a named variant, not
  adopted (`BoundAssess`).
- **Composition.** `bridge_ext`, `bridge_sinc`: under ext and sinc, from a clean start
  (`hpre : ¬ N.pre`) and with no extinguishing events, the bond coincides with 97's run on the record
  of valid acts, for creation and persistence only. sinc = ext with sincerity folded into validity
  (`sinc_eq_ext_fold`, a reduction). **cont has no bridge**: its bond is the run plus an
  intention-tracking lapse, which 97's run (no release) cannot express.
- **Class.** C (the mode fork; all three modes kept). **[108] Preferred normative model: ext** (user
  decision after 103): an otherwise valid promise binds without sincere intent. sinc and cont stay
  as named alternatives. The preference is **not a mathematical necessity**: the core laws hold in
  every mode (`coreLaws_hold`, `core_selects_no_mode` [immediate]). Where sincerity is required, the
  present intention (second-order will) and the resolve to keep it (third-order will) give distinct
  variants (`SVar`, `boundV_ofMode`, `intent_without_resolve`, `resolve_without_intent`). **No commitment primitive under ext and sinc**
  (101.THM7): the attitude is P4a applied reflexively, the bond is N's power used validly. For cont
  this is argued, not proved. K is free attitude data, not a new kind of structure (95.PHIL2).

### J. Joint will and collectives

- **Responsibility.** A joint will as its own bearer (F-S) or as the overlap (F-I); linking
  covenants; collective capability, commitment and culpability; binding by procedures; indwelling.
- **Assumptions.** W, T, P (for departure), N (legitimacy under T_S or T_N(obl)); a protocol for
  individual attribution; free choice (B) plus a power to select, for dynamic linking; the revision
  record; `accP`.
- **Guarantees.** 84.CEX4, 86, 88, 89, 92.THM7–9, CEX5, 73 (SYNTHESIS §5.7).
- **Independence.** `shared_padoa`, `hysteresis_padoa`, `wsel_irreducible`, `culprit_padoa`,
  `padoa_link_breach`.
- **Dependencies.** W, T, P, N, B.
- **Composition.** `Powers` §9 bridges its copies of `ov`, `Wof`, `IsRect`. F-S and F-I embed into each
  other only at a time with joint-content wills (88.THM2); over time iff the overlap changes only at
  revisions (`collapse_iff`). The emergent W never links under role wills (91.REV1); linking enters
  only through a non-rectangular selection (`wsel_linking`; lean-audit F9).
- **Class.** C.

### E. Optional enrichments

| Datum | Needed for | Evidence |
|---|---|---|
| description layer (D, int, acc) | agreement-that on necessary matters only | `hyper_padoa`; `overlap_intensional` (W never needs it) |
| awareness growth (an update law) | reconceiving | `aware_vs_excluded`, `unsurprised_switch_not_learning` |
| mechanisms (structural surgery) | difference-making among necessarily linked wills | `padoa_mechanisms` |
| entity profiles and provenance | knowledge of persons | `provenance_not_definable` |
| standard g, T_N(good) | love as aiming at the good | `good_not_from_will`; 75 (no neutral reduction) |
| giving (act + transfer + regard), reciprocal rules | giving, reciprocal purpose | `give_vs_take`, `rule_not_from_profile`, `consistent_iff_fixed` |

Class O. None adds a new kind of primitive (85.PHIL1; 96.PHIL1).

### S. Specialised models

`Trust` (63), `Reputation` (70), `PBelief` (49), `Messenger` (46), `Senses`, `Levels`, `Perfections`,
`Source`, `Freedoms`, `Direction`, `Unformed`. Class S. The trust copies (60, 63, 85) are now bridged
(`Consolidate.fits_eq`, `believed_iff`, `expects_iff`, `restore_from_reconceive`); the link between
70 and 63 is argued (74.REV10).

---

## 3. Dependency diagram

Arrows point from a component to what it depends on. Dashed arrows are optional or used by only part
of the component. Boxes with double borders carry a stipulated law or explicit assumption.

```mermaid
graph TD
  K[K: kernel infrastructure]
  F[[F: outcome frame X, grain, mode]]
  B[B: branching and choice]
  I[I: information]
  W[W: wills and evaluations]
  L[[L: act law and information law]]
  R[R: joint consistency and layered forms]
  A[A: aggregation, neutrality]
  T[T: time and abiding]
  P[P: persistence]
  N[[N: normative layer, binding rule E]]
  C[C: commitment, attitude and bond]
  J[J: joint will and collectives]
  E[E: optional enrichments]
  S[S: specialised models]

  B --> K
  I --> K
  W --> F
  L --> W
  L --> B
  R --> W
  R --> F
  R -.-> I
  R -.-> L
  R -.-> T
  R -.-> B
  A --> W
  T --> W
  T -.-> B
  P --> T
  N --> W
  N --> A
  N -.-> I
  N -.-> T
  C --> W
  C --> N
  C --> T
  C -.-> I
  J --> W
  J --> T
  J --> N
  J -.-> P
  J -.-> B
  E -.-> W
  E -.-> I
  E -.-> A
  S -.-> I
  S -.-> T
  S -.-> N
```

**Reading.** The graph is acyclic. The validity record belongs to C (§2 C): it lives only in
`AttitudeBond`, and N's 92/97 run does not read it, so there is no edge from N to C. The two component-level cycles in core.md §2.2 (N ↔ J through
`Powers`, W ↔ N through `WillShape` §2) came from modules that mix components; they are not genuine
dependencies. The Lean layer script places `AgreementLayers`, `OutcomeSpace`, `BindingNorm` and
`AttitudeBond` in the integration layer because of their imports, although R, F, N's binding rule and
C carry foundational content (compare 91.ARG1).

**Layering in words.**
1. F, B, I, W: the primitive material and its frame.
2. L: the laws that give W its roles (stipulated).
3. R and A: derived relations over W (JC; aggregation).
4. T and P: over time, and who is who.
5. N: obligations and powers, resting on an explicit binding rule.
6. C and J: commitment and joint will, built from W, T, N (and P, B).
7. E and S: optional or specialised.

---

## 4. Irreducible primitives

### 4.1 Primitive structures (free parameters)

Each is a free datum of the models that use it. The column "kind of independence evidence" says what
the cited result actually shows (stage-102 audit, A4):
- **definitional**: the datum is a free parameter by construction (for P1a–P5, a field of the free
  product `Consolidate.Prim`, 94.REV3). The pair shows that a notion reads its own datum, not that
  the datum is undefinable under further laws;
- **genuine separation**: a non-definability result that does not hold merely because the datum is a
  free field;
- **reduction (not a separation)**: the cited result folds the datum into others;
- **none**: no separating pair, or the cited result is not a separation pair.

| # | Primitive | Component | Cited evidence | Kind of independence evidence | Free or law |
|---|---|---|---|---|---|
| 1 | P1a branching | B | `Consolidate.p1a_padoa` | definitional | free |
| 2 | P1b order of moments | B | `p1b_padoa` | definitional | free |
| 3 | attitude clock (ℕ/ℤ) | T | `Commitment.strangers_model` (agreement now, not later) | none (not a separation pair) | free (partly bridged to the order, Unify) |
| 4 | P2 choice partitions; act types | B | `p2_choice_padoa`, `p2_types_padoa`, `Directed.identification_padoa`; `plurality_underdetermined` | definitional | free |
| 5 | P3 information partitions | I | `p3_padoa` | definitional | free |
| 6 | plausibility (for belief) | I | none (argued: partitions are factive, belief is not) | none | free; **not listed** as a primitive in DEPENDENCIES §1 |
| 7 | P4a will (each level a set; binary or graded) | W | `will_not_from_evaluation`; `graded_will_not_from_evaluation` | definitional (both over the free product `(Bool → ℕ) × _`) | free |
| 8 | P4b evaluation | W | `evaluation_not_from_will`; `restraint_not_threshold` | definitional (the pair). `restraint_not_threshold` is a hypothesis-relative non-monotonicity, not a separation of the datum | free |
| 9 | P5 propositions | W, R | `p5_padoa` | definitional, and only for a **naming map**: the pair varies the sentence-to-set map `val`; it does not show that propositions-as-sets (`Set H`) are a separate primitive | free (the material itself; core.md §1.3) |
| 10 | frame (X, grain, mode) | F | `grain_matters`; `push_reflects_iff_injective` | definitional: they show the verdict **depends on** the grain, not that the grain is undefinable; it is a parameter by fiat | free parameter, explicitly assumed (100) |
| 11 | P6 identification over time | P | `kept_not_definable_from_slices` (by construction), `disclosure_breaks_criteria`, `pair_endures_not_persistence_free` | **genuine separation** (relative to criterion c′ in a toy model) | free |
| 12 | P4ˢ joint will (F-S only) | J | `shared_padoa` (by construction), `hysteresis_padoa`, `wsel_irreducible` (near by construction) | **partly genuine**: `hysteresis_padoa` shows history-dependence; the rest definitional | free under F-S; absent under F-I |
| 13 | initial normative state R₀ (incl. P7) | N | `tn_padoa`, `indep_not_determined`; `natural_power_any_rule` | definitional (by construction: `eff` never produces `.indep`, so unreachability of an `indep` bond is a tag, `reachability_is_tag`). `natural_power_any_rule` is not a separation pair | free; fixes T_S vs T_N |
| 14 | direction datum (T_N) | N | `tn_direction_padoa` | definitional | free under T_N; under T_S the addressee |
| 15 | validity record | C | `defect_vs_insincerity`; `sinc_eq_ext_fold`; [108] `und_derived`, `cap_power_idle`, `coerced_with_all_freedoms`, `gen_free` | **mixed** [108, corrected 109]: understanding **admits a reading** in I (by construction); capacity-as-power reduces to E; coercion and genuineness are definitional (`coerced_with_all_freedoms` holds by construction) | free data (101) for genuineness; coercion [110] definable over B given an outcome map, acceptable set, refusal cell and baseline (IE + DP); understanding a reading whose adoption is UPC; capacity redundant as power, and [110] expressible in B as ability given an outcome map (IE + DP) |
| 16 | acceptance flags `ac`, `accP` | N, J | `acceptance_padoa`, `procedure_padoa`, `forks_distinct` | definitional (the flags are parameters of `eff`) | fork parameters |
| 17 | power levels | N | `natural_delegation_ungrounded` | none (not a separation pair: it shows that groundedness depends on R₀) | parameter (96) |
| 18 | common scale | W | `common_graded_not_ordinal`, `degree_needs_common_scale`; [108] `minStrong_not_ordinal`, `sumStrong_not_ordinal` | **genuine separation**, elementary: orderings do not fix the common graded set | **hypothesis**, interpersonal comparison only (99); [108] an alignment that may be supplied, established or agreed (104) |
| 19 | [108] presence record Pres | P | `join_ends_leave_creates` (verdict depends on presence with wills fixed) | definitional | free; [109] added by a minimal **necessary foundational correction**; **conditional**: variable-population targets only; the fixed population is `Pres t = univ` (107; 107.OPEN6 asks whether it derives from B) |

**The count, stated once** [108]. The table lists **nineteen primitive data**. By kind of evidence:
twelve definitional (rows 1, 2, 4, 5, 7, 8, 9, 10, 13, 14, 16, 19), two genuine separations (P6, the
common scale), one partly genuine (P4ˢ), one mixed (the validity record [109]: understanding read in I by
construction; capacity reduced to E as power and, [110] given an outcome map, expressible in B as ability; coercion
[110] definable over B given an outcome map, an acceptable set, a refusal cell and a baseline
(`baseline_free`, a Padoa pair by construction: the baseline is a parameter); genuineness definitional), and three with none (the attitude clock,
plausibility, power levels). Five of the nineteen are present only on a branch or for some targets:
P4ˢ (F-S), the direction datum (T_N), the common scale (a hypothesis, for interpersonal comparison),
plausibility (belief only) and the presence record (variable populations only). At stage 103 the
count was eighteen; row 19 generalises the fixed index set ι, which was assumed but never counted. The count does **not** include the
model-level free parameters that are not proposed as primitives: the response map (J3′), reciprocal
rules F₁, F₂, rivalry and actor of a transfer, the binding mode and `rv`, `pre`, [108] the
strong-agreement reading `Rd` (the alignment is row 18), the purpose map, the sincerity variant `SVar`, the
succession relation and heir rule (extensions), update laws, the
revision record, the choice record, the protocol, and the second-order will K (within P4a). Nor does
it include the stipulated laws and explicit assumptions, which are listed once in §4.2.

### 4.2 Laws and explicit assumptions (stipulated, not derived): the single list

There are **six**. Every other section refers to them by number.

| # | Law or assumption | Where | What rests on it | Evidence that it is not derivable |
|---|---|---|---|---|
| L1 | **act law**: the will guides choice (82.PHIL2) | L | the will/evaluation role distinction (99.THM5); J3′ (98); 82.THM5's `guided_fulfils` | `role_not_from_material`; `law_padoa`; 83.REV8: CEX4 holds by construction of the laws |
| L2 | **information law**: invariant vs conditioning (82.PHIL2) | L | will vs belief | `law_padoa`; `info_law_blind` |
| L3 | **binding rule E** / one unconferred element (97) | N | obligations **arising from acts**: every obligation under T_S, the act-generated ones under T_N (not T_N's uncreated obligations, `indep_persists_anyRule`); `ts_reachable_iff` (⇐), `exit_padoa`, `acceptance_padoa`, the binding half of `procedure_padoa`, `vts_reachable_iff` (⇐) (`witnesses_need_rule`) | `rule_padoa` (nearly by construction); `bridge_padoa`; `runR_inert`; `no_bootstrap` (immediate) |
| L4 | **every normative change exercises a held power** (97.PHIL2) | N | 97's "without some unconferred element nothing binds", and with it every N result | a modelling law; its rival (promises bind intrinsically) is an **unmodelled** fork branch (SYNTHESIS §6) |
| L5 | **frame given, not agreed** (100), **on well-founded time** | F | every verdict | `no_infinite_descent` (the well-foundedness of ℕ, immediate); origin idle. On ℤ-time a beginningless tower of agreed frames is consistent and is kept as a variation (SYNTHESIS §6) |
| L6 | **bridge principles in N**: act-as-bound, compliance, priority, entitlement | N | 65, 66, 70 networks; 60; 67 | named per result (68.ARG1, 74.REV13) |

The **binding mode** ext / sinc / cont (C) is not on this list: it is a fork, not a law to choose
(101.PHIL1; SYNTHESIS §6).

### 4.3 What is derived (no new primitive), with the bridge

| Notion | Derived from | Bridge |
|---|---|---|
| joint consistency | W | `jc_iff_sInter_range`; all earlier agreement notions bridged (§2 R) |
| conditional wills | W over C × X | 82.THM1 |
| 66's network consistency | JC | 82.THM2 |
| obligation families | JC | 72.THM1 |
| Hohfeld's eight positions | one relation | 90.THM2 |
| non-coincidence | difference-making + response map | 98.THM4 |
| commitment attitude | P4a reflexively | 95.THM4–5 |
| commitment bond (ext, sinc) | N's power used validly | 101.THM7 `bridge_ext`, `bridge_sinc` (clean start, no extinguishing events). Under cont: **no bridge** (§6) |
| abiding (non-narrowing, love-abiding, presence) | closure along time | 96.THM1–2 |
| reciprocal purpose | fixed points of rules on wills | 96.THM7–8 |
| delegation | levelled powers | 96.THM9 |
| F-I shared will | always-revising F-S | `fi_special` |
| will/evaluation role | act law on divergence | 99.THM5 |
| ordinal graded wills | chains of binary wills | 99.THM6 |
| reconceiving | a new update law, no new material | 85.PHIL1 |
| [108] S1 strong agreement with anchors | the parties' orderings | 104.THM2 `anchorStrong_ordinal` |
| [108] grain-respecting verdict | the fine verdict, or "incomparable" | 105 `respecting_fine_or_incomparable` |
| [108] understanding (validity) | I: knowledge of the content | 106.THM5d–e `und_derived` — [109] **conditional on adopting that reading** (set by construction; UPC, 106.OPEN1) |
| [108] joining, leaving, absence at a time | the root on the present parties | 107.THM1 `jcon_iff_subtype`, `jcon_iff_fill` — [109] **given the presence record**, a new datum (§4.1 row 19); the agreement notion is derived, the datum is not |

---

## 5. Where the core relies on stipulated laws or explicit assumptions

The laws are listed once, in §4.2 (L1–L6). This section says what each costs.

- **L1 (act law).** Without it, will and evaluation are told apart only as free data
  (`role_not_from_material`), and J3′ loses its meaning. With it, the will is the attitude that
  guides choice where the two diverge (`role_from_law`). Evaluation is identified only negatively.
  L2 (information law) separates will from belief in the same way.
- **L3 (binding rule).** T_S yields no obligations unless some self-directed enabling rule exists
  (`runR_inert`, `generative_iff`). That rule is unconferred under T_S as much as under T_N. T_N's
  uncreated obligations do not need it (`indep_persists_anyRule`); obligations that arise from acts
  do. The difference between the starts is that T_S excludes uncreated **obligations** and uncreated
  **powers**: `tsR_iff_clean` requires `R0.pow = ∅`, and `pow` includes self-pairs (p, p). So T_S
  also excludes uncreated self-procedure powers, not only powers over others (97.THM4, CEX1–2). 97's
  doubts record this: 92's `Traced` treats an unconferred self-power over a procedure as non-T_S, so
  97.THM4's line falls between self-binding **acts** and **procedure** powers. Grounding by conferral
  or convention moves the question but, within L4 and for the routes modelled, ends in one
  unconferred element (97.THM7–9; `g_inert` for the one grounding model built, and the immediate
  `no_bootstrap`).
- **L4 (power-exercise law).** It is the condition of every N result and of L3's grounding claim. Its
  rival, intrinsically binding promises, is unmodelled (SYNTHESIS §6).
- **L5 (frame).** Every verdict is relative to (X, grain, mode). Its origin is idle for the verdict but
  not for legitimacy. Who draws the grain can manufacture concord (100.THM8). "Given, not agreed" is
  forced only on well-founded time.
- **L6 (bridge principles in N)**: act-as-bound, compliance, priority, entitlement, named per result.

---

## 6. What does not fit the core cleanly

1. **Plausibility.** Belief needs a structure (`Belief.pl`) that is neither partitions nor wills, has
   no Padoa pair, and is not in the primitive list (core.md §1.1, still open).
2. **The validity record (101).** It is free normative data about acts (capacity, uncoerced,
   understood, genuine), placed in C (§2 C). "Understood" may belong to I, "uncoerced" to B's choice
   structure, and "capacity" may duplicate E (101 doubts; 101.Q4). Its only evidence is a reduction
   (`sinc_eq_ext_fold`) and a definitional pair. *[108: partly resolved by 106. "Understood" does
   belong to I (`und_derived`) — [109] can be read in I, by construction; capacity as power duplicates E (`cap_power_idle`); "uncoerced" does
   not reduce to 34's freedoms and needs a baseline-and-attribution extension; genuineness stays free.
   What still does not fit: coercion and genuineness remain free normative data in C.]* *[110: after
   109–110, capacity as ability and coercion are expressible in B given extension data (outcome map;
   for coercion also acceptable set, refusal cell, baseline); attribution is then redundant. What does
   not fit C: genuineness, and the coercion baseline, remain free; the outcome map from B's histories
   to X is not in CORE.]*
3. **"Own act" in N.** Acts in `Powers` and `BindingNorm` have no actor and no simultaneity, so
   T_S-reachability characterises a provenance tag (`Challenge.reachability_is_tag`). N is not yet
   linked to B's choice cells (challenge item 8; 97 doubts).
4. **Time.** T's clock and B's moment order are only partly bridged: future-dependent attitudes do not
   glue (`branching_not_glued`). Dense time is not covered by N or T.
5. **Evaluation's role.** P4b is an independent datum, but its role is defined only as "not guiding"
   (99.THM5). It has no law of its own.
6. **Linking covenants.** They are not a conjunction of R's components (98.PHIL1). They live in J and
   depend on the F-S branch (static `Mixed` with free W, or a non-rectangular free selection).
7. **The intrinsic, unformed one will** (scripture L3). Every dynamic joint-will construction is
   formed; the intrinsic sense survives only statically (12.COR2, 22.COR1, 80's optional mechanisms).
8. **Personhood, substance, eternity, presence.** Unrepresentable by construction (scripture.md
   §5.3).
9. **Release, waiver and breach semantics in N.** Release exists only in `AttitudeBond`; bonds have no
   breach semantics or due dates (92 doubts; 101 doubts). Forgiveness and restoration are deferred.
10. **Agree with (endorsement)** and the J6 source variants (conformity, obedience, coercion) have no
    component in R (98, open).
11. **84.OPEN1.** Without a criterion of honest encoding stronger than uniformity, the claim that JC
    generates the thin senses is conditional (`Challenge.disagreement_is_uniform_overlap`).
12. **cont has no bridge to N.** `bridge_ext` and `bridge_sinc` cover ext and sinc only, from a clean
    start and with no extinguishing events. Under cont the bond is the run plus an intention-tracking
    lapse, which 97's run (no release) cannot express; `six_realise`, `no_private_extinction` and
    `promiser_cannot_exit` exclude cont. "No commitment primitive" is therefore proved for ext and
    sinc and argued for cont. cont stays a kept fork.
13. **The power-exercise law (L4) has an unmodelled rival.** Intrinsically binding promises (97.PHIL2)
    have no model, so every N result sits on one branch of that fork.
14. **Infinitely many parties.** `JointConsistent` is full intersection for every ι. The alternatives
    (every finite subgroup consistent; ultrafilter-many parties) were never compared, and the choice
    is unmade (24.OPEN1; SYNTHESIS §6).

**Scope boundaries (stage-102 audit, A15).** These are limits of what the core can state, recorded
so that the release is read within them.
- **Fixed populations.** *[108: corrected. The statement below was too strong for entry and exit.]*
  The index set ι of parties is fixed in every component: persistence is an `Equiv.Perm ι` per time
  (P), joint wills are `Wof` over a fixed ι (J), bond bearers are elements of ι (N), and commitment is
  a bond of a fixed bearer (C). ~~Fission, fusion, entry, exit and successors are not statable.~~
  [108] **Entry, exit and absence are statable** as derived notions [109: derived given a new datum,
  the presence record, which is a minimal necessary foundational correction to §4.1]: take ι as the
  universe of possible parties and a presence record (107; `jcon_iff_subtype`; bonds need no change, since
  `Bound` has no presence argument). At a single time absence is indistinguishable from neutrality
  (`jcon_iff_fill`), but over time it is not, and absence vs leaving is not fixed by the record so far
  (107.CEX2). **Fission, fusion and successors** need a succession relation and an heir rule, an
  extension of which 81's bijections are the special case (107.THM5–6). Inheritance by a successor is
  statable there and is relative to the heir rule ([109] not formalised: heir rules are not wired into
  101's `Bound`, 107.OPEN1). J's joint wills over a variable population, and a
  covenant with later generations, are statable over the presence record but were not formalised in
  107. 81.OPEN1 was investigated as a potential foundational question at the user's request; it
  forces no correction to the core's content (108.ARG1). [109] Corrected: it forces one minimal
  correction, the presence record in §4.1; no law or component changes.
- **Agreement of wills only.** "Agreement" in this core is practical agreement of wills. R's
  components and agreement-that are defined on wills. Agreement **on facts** has no formal object
  beyond the attitude-blind root (JC of belief sets is statable, and will-equality gives an
  Aumann-style "same posterior", 09.REM2, a remark). Agreement **about norms** (each party's view of
  what E or R₀ is) has no formal object: N models norms, not attitudes towards them.

---

## 7. Size of the core, stated plainly

- **For joint consistency at a time, in a fixed frame:** F (as a parameter) and W. The rest of R's
  layered forms add I, B, L and T as each form requires.
- **For agreement as stage 00 meant it** (distinct parties with stances on a common matter): F, W, R's
  components (comparability, meaningful or shared stance, distinctness), with I for knowledge and B
  and L for non-coincidence.
- **Over time:** add T (clock, abiding) and, for subgroups and attribution, P; [108] for changing
  membership, P's presence record, and for splitting and merging, the succession extension.
- **For obligation and covenant:** add N, with its explicit binding rule, R₀, and the forks; C for
  commitment as attitude and bond, with its validity record.
- **For joint will:** add J under F-S, or nothing beyond R under F-I.
- **Everything else** (E, S) is optional, each separated by a pair, most by construction.

The core is small only for joint consistency at a time. For the investigation's own targets it is a
layered set of components with **nineteen primitive data** [108] (§4.1; five of them branch- or
target-conditional), **six stipulated laws or explicit assumptions** (§4.2, L1–L6), and the kept
forks of SYNTHESIS §6 (twenty-two rows after [108], one of them with an unmodelled branch). Of the nineteen data,
only P6 and the common scale have genuine separation results, and P4ˢ partly (`hysteresis_padoa`)
([109] the validity record is not among them: `coerced_with_all_freedoms` holds by construction);
the others are free parameters by construction, a reduction, or have no separation evidence (§4.1).
That is the irreducible complexity the notes support, stated with the strength of its evidence.
