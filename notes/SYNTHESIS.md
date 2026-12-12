# AGREE: a definitive synthesis at stage 102 (covers 00–101)

*Consolidation document. It covers notes 00–101, the consolidation reports in `notes/consolidation/`,
and the Lean library in `lean/Agree/`. It adds no new result and changes no earlier note. Where a
note was revised by a later `[REV]` marker, the revised reading is used and the revision is cited.
Nothing here is declared stable (DEPENDENCIES §10; 94.REV4 withdrew 93's closure).*

*Status: the findings A1–A18 of the stage-102 adversarial audit
([consolidation/audit-102.md](consolidation/audit-102.md)) have been applied to this document. The
audit's two scratch lemmas were added to the library as `jc_pull_preserves_iff_surjective` (A7) and
`saturated_needs_surjective` (A8).*

*Update at stage 108: the bounded investigations 104–107, made after the user's decisions on
release 0.1.0, are summarised in §11 and entered where they change a section; every such change is
marked [108]. The five-way classification of every remaining question is in 108 ([110] of the questions decided after 103 and of §8; every open label: consolidation/open-classification.md and 110). Lean now has 68
modules and 1379 theorems; the counts in the conventions below are those of stage 102.*

*[109] Lean after 109: 70 modules, 1423 theorems. The stage-108 audit (109) corrected several [108] passages; corrections are marked [109]. In
particular, changing parties needed one minimal necessary foundational correction (the presence
record), understanding is a reading of the `und` field set by construction, and the independence of
coercion from 34's freedoms holds by construction.*

**Conventions.**
- A citation such as 98.THM2 names a labelled paragraph of a note. Lean names are given in backticks,
  qualified by module where a short name is ambiguous (lean-audit §2c: `all_combinations` exists in
  six modules).
- **✓L**: machine-checked. Lean 4 + Mathlib, 64 modules, 1200 theorems (DEPENDENCIES §6), no unfinished
  proofs, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`). The theorem count is the
  one `scripts/axiom_report.py` reported after the audit repairs (1198 before them, plus the two
  lemmas added for A7 and A8).
- **Strength tags**, as the notes use them (91.ARG2, standing check (g)):
  - **[immediate]**: `rfl`, `Iff.rfl`, one unfolding or a projection;
  - **[by construction]**: a Padoa pair or model whose separating datum is a free parameter, so it
    shows only that the parameter is free in that model class (94.REV3);
  - **[substantive]**: neither of the above;
  - **[argued]**: prose or paper proof only.
- **Frame.** After 100.DEF1 every agreement claim is relative to a frame (X, grain, mode). [108] A
  claim names its space, grain and reading (lenient, strict or grain-respecting, 105); neither can
  be dropped (`reading_not_droppable`, `grain_not_droppable`). Where a
  result below does not name one, it holds for a single fixed outcome set X at its own grain, where
  the reading mode is idle.

---

## 1. Plain-language overview

The investigation asked what it is for distinct parties to agree, starting from stage 00's question
about "a stance toward a common matter". It found a **root** and a **family of layered forms** above
it, not a single primary sense.

- **The root is joint consistency (98).** Some outcome lies in every party's will: everyone's will
  can be satisfied at once. The log called this "agreement" from stage 09. Stage 98 renamed it
  without strengthening it. It is stage 00's own word "compatibility" (00.DEF2). It sees only the
  set of wills. It cannot see who holds them, how many parties there are, whether anyone takes a
  stance, or why the wills match.
- **Richer agreement is joint consistency, or something else, plus independent components.** The
  components are comparability, a meaningful stance, a shared stance, distinctness, knowledge of the
  fit, non-coincidence, commitment over time, and realisation. Each can fail while the others hold
  (98.THM1–2). Absence of opposition is not agreement (98.THM3).
- **Every claim is made in a frame (100).** The frame is the outcome set, its grain, and a reading
  mode for wills drawn more finely than the grain. Coarsening the grain can create agreement under
  the outer reading and destroy it under the inner one (100.THM3, THM3a). Who supplies the frame is
  idle for the verdict (100.THM19). It is kept as an explicit, deferred assumption. That it is given
  rather than agreed is forced only on well-founded time; on ℤ-time an agreed tower is kept as a
  variation (§6).
- **Attitudes are several and do not reduce to one another.** Will, evaluation and information are
  independent data (25.THM1; Consolidate Padoa pairs, all by construction). Will and evaluation can be
  told apart **given** the stipulated act law: the will is the attitude that guides choice, where the
  two diverge (99.THM4–5; 82.PHIL2). Degrees of will are a supported variation. A common scale is
  needed only for comparisons between parties (99.THM1–3).
- **Over time**, a non-narrowing commitment keeps joint consistency (58.THM1). Non-narrowing is one
  case of a general "abiding" (96.THM2). Who is who over time (persistence) is idle for whole-group
  agreement in a fixed population, but not for subgroups or for attribution (81; 94.REV2).
- **The normative layer** (obligations, Hohfeld's positions, powers) is built on two separately kept
  starting points. T_S says all obligations come from one's own acts. T_N says some exist uncreated.
  Stage 97 made explicit what is needed for obligations to **arise from acts**: **a binding rule**.
  T_S needs it for every obligation. T_N needs it for the obligations created by acts, but T_N's
  uncreated obligations bind without it (under T_N(obl), an `indep` duty in R₀ persists under every
  rule E, the empty rule included: `BindingNorm.indep_persists_anyRule`). Having the power to bind
  oneself, using it, the resulting obligation, and the power's source are four different things. The power is not derivable from acts and
  attitudes (`rule_padoa`, nearly by construction). **Within models where every normative change
  exercises a held power** (97.PHIL2), and for the conferral and convention routes modelled, every
  grounding route ends in **one explicit unconferred element** (97.PHIL1). In Lean this rests on
  `g_inert` for the one grounding model built (grant, adopt, bridge `cv`) and on `no_bootstrap`, which
  is immediate because its hypothesis is that modelling law. It is a necessity within the model, not
  a philosophical one.
- **Commitment** has two coexisting readings: an attitude (a will about one's own will, 95) and a
  bond (the valid use of the power to bind oneself, 97). How the two are linked is a three-way fork
  (ext, sinc, cont). **For ext and sinc**, no commitment primitive is needed (101.THM7): `bridge_ext`
  and `bridge_sinc` identify the bond with 97's run, from a clean start (no initial bond) and with no
  extinguishing events. **For cont** no bridge exists: its bond is the run plus a lapse that tracks
  the intention, which 97's run cannot express, and `six_realise` excludes cont. That cont needs no
  primitive is argued, not proved. cont remains a kept fork.
- **Forks are kept.** Wherever the mathematics does not decide, both or all readings are kept as
  separately identifiable models, and the exact point where they differ is proved (§6). One fork
  has an unmodelled branch: intrinsically binding promises, against the power-exercise law (§6).
- **Scope.** "Agreement" here means practical agreement **of wills**, in a **fixed population** of
  parties. Agreement on facts and agreement about norms have no formal object beyond the
  attitude-blind root, and parties cannot enter, leave, split, merge or have successors (§9).

---

## 2. The root: joint consistency (98)

**Definition (98.DEF1).** `JointConsistent P := (agreementSet P).Nonempty`, i.e. ⋂ᵢ Lᵢ ≠ ∅ for a
profile P : ι → Set X. This is the log's Agr₀₉ (09.DEF1/2), 23.DEF2's "aligned", 58's
`Commitment.Agr`, 72's `JointlySatisfiable`, 82's `OverlapAgr id`, and `JointWill.ov t ≠ ∅`
(`Unify.ov_eq_agreementSet`). The bridges are [immediate] (consolidation/layers.md §1.1).

**Structure (98.THM0; layers.md R1–R9).** Hypothesis: a profile of set-wills over one X.

| | Statement | Lean | Strength |
|---|---|---|---|
| R1 | upward closed in every will | `jc_mono` | general |
| R2 | parties with no stance (Lᵢ = X) are consistent, for non-empty X | `jc_univ` (`[Nonempty X]`) | general |
| R3 | one empty will defeats it | `not_jc_of_empty` | general |
| R4 | invariant along surjective reindexing: it cannot count parties | `jc_comp_surj` | general |
| R6 | depends only on the set of wills present | `jc_iff_sInter_range` | immediate |
| R7 | the family is consistent iff one combined will is (00.CONJ1 for the root) | `jc_iff_one_party` | immediate |
| — | the same notion is joint satisfiability of obligations (72.THM1) | `jc_iff_jointlySatisfiable` | immediate |

**Verdict (98.PHIL1).** The rename is accurate and the notion is not strengthened. 00.CONJ1
("agreement is consistency across entities") is exactly true of the root and false of every richer
form (98.REV1). There is no single primary sense of agreement.

**Conditions on the root.**
1. **Frame.** JC is stated at (X, grain, mode) (100.REV1). 98's three-valued `AgreeOn` silently used
   the outer reading. That reading biases towards "agree" as the grain coarsens (100.THM4).
2. **Honesty of encodings (84.OPEN1, open, class F since 94.REV4).** 84.THM1 [immediate] shows that
   sameness, will-equality, co-determination and fit at x are JC after a **uniform** encoding. The
   challenge found that pairwise total disagreement is also a uniform overlap
   (`Challenge.disagreement_is_uniform_overlap`). So "joint consistency is the root of the thin
   senses" holds only conditionally on 84.OPEN1 (93 [REV 98.REV1]). The negative half holds without
   the condition: sameness and fit never generate overlap (84.CEX1–2, `overlap_not_from_sameness`,
   `overlap_not_from_fit`, substantive).
3. **Terminology (98.REV1).** "Coincide" in 09, 12, 33 and 84 means **will-equality**. "Coincidence"
   in 00.ARG1 means an accidental match. `ActualAgr` and `NecessaryAgr` (Consolidate) read as actual
   fit and necessary fit.

---

## 3. Layered forms (98; consolidation/layers.md §2)

### 3.1 Components

| Component | Formal property | Lean (`AgreementLayers`) |
|---|---|---|
| comparability | every stance has a reading on a common matter | `Comparable`, `AgreeOn`/`DisagreeOn` |
| joint consistency | ⋂ Lᵢ ≠ ∅ | `JointConsistent` |
| meaningful stance | each Lᵢ ≠ ∅ and Lᵢ ≠ X | `AllMeaningful` |
| shared stance | some outcome everyone excludes (⋃ Lᵢ ≠ X) | `SharedStance` |
| distinctness | the parties' records differ | `Agr23` |
| knowledge, recognition | E or CK of consistency or of fit; knowing the other's will | `EachKnowsJC`, `CommonKnowsJC`, `KnownFit`, `Recognises` |
| non-coincidence (J3′) | another's will makes a difference to one's contribution | `CrossResponsive`, `CrossResponsiveOn` |
| commitment | the will does not narrow (58) | `Committed`, `Covenant` |
| realisation | the actual outcome lies in every will | `Realised` |

Concord := JC ∧ SharedStance.

### 3.2 Forms and their components

The conjunctions are definitional. The content is the non-redundancy witnesses and the dependencies.

| Form | Components | Key results |
|---|---|---|
| Agr₂₃ (23.DEF5) | JC ∧ distinct | `agr23_padoa`: distinctness is not a function of the will profile |
| stance-bearing agreement | JC ∧ AllMeaningful | `seven_combinations` [model] |
| concord | JC ∧ SharedStance | `compatible_not_aligned`, `aligned_not_jc`; `meaningful_of_concord`: concord ⇒ AllMeaningful |
| agreement-that φ, on wills | ∀ i, Lᵢ ⊆ φ | `shared_iff_agreeThat`; independent of JC both ways (`agreeThat_vs_jc`) |
| fit / realisation | x ∈ ⋂ Lᵢ | `jc_not_realised`; ⇒ JC |
| GJ (16) | J2 ∧ J3′ ∧ J4 ∧ J5 (J1 redundant) | `knownFit_realised` [immediate] (J4 ⇒ J1 under S5, with at least one party: `[Nonempty ι]`); `picnic_full_information`, `responsive_not_known` |
| covenant over time | Committed ∧ JC at s | `covenant_endures` (⇒ JC at every t ≥ s); `committed_breaks_concord` (concord not preserved) |
| K3–K5 (11, 54) | free data | `Levels.all_combinations`; `levels_without_fit` |
| linking covenant (86, 89) | joint will W ∧ commitment | **not** a conjunction of individual components (12.THM4); kept as a separate form, a recorded fork (98.PHIL1) |
| degree d (95) | JC of the d-cuts | one JC statement per degree |

**98.THM1 (`seven_combinations`) [model].** For two parties and three outcomes, (JC, AllMeaningful,
SharedStance) take every truth-value combination except (T, F, T). The one dependency is
`meaningful_of_concord` [general].

**JC is necessary for a form exactly when the form contains a factive fit or consistency clause**
(realisation, known fit, known JC, Agr₂₃, concord, covenant). It is sufficient for none of the richer
forms (layers.md §1.2).

### 3.3 Absence of opposition (98.THM3) [models; general, except where tagged]

- Neutral parties (Lᵢ = X) are invisible to JC (`neutral_party_invisible`). Abstention is read as
  neutrality; it differs from neutrality only by the act of not submitting (`abstention_is_neutrality`,
  [by definition]: `withAbstention` defines an abstaining party's will as X).
- Indifference (flat evaluation) is independent of neutrality (`neutral_indifferent_independent`,
  immediate).
- ¬JC is exactly "some party is incoherent alone, or coherent parties conflict"; the root conflates
  these (`not_jc_iff`, `incoherent_not_conflict`).
- Pairwise consistency does not give JC (00.CEX1, `pairwise_not_joint`; also 11.COR1
  `Gluing.hollow_simplex`).
- Identical acts can hide disjoint wills (`identical_acts_not_jc`). A realised outcome can come with no
  stance (`realised_no_stance`).

### 3.4 Non-coincidence (98.THM4) [models]

- A snapshot of wills, acts and outcome cannot tell coincidence from agreement (`snapshot_padoa`;
  00.ARG1 machine-checked).
- Non-coincidence comes from existing difference-making (09.DEF3, 80). No new primitive is needed.
- It does not require that disagreement be possible. Under necessary alignment it survives in the
  counterpossible reading (`necessary_alignment_noncoincident`). In the restricted reading it needs
  wills that can vary, not wills that can conflict (`necessary_jc_restricted_noncoincident`).
- **Dependence:** J3′ rests on the stipulated law that wills guide acts (82.PHIL2). This is recorded
  as open in 98.

**98.THM5 (`trichotomy`) [general, outer reading].** Agree / disagree / incomparable via `HProfile`.
`AgreeOn` reads finer wills by the outer reading (100.REV1), so the trichotomy is stated for that mode. After
100.THM11, "incomparable" is meaningful only relative to a stated class of admissible readings,
since a trivial common coarsening always exists.

**98.THM6 [models].** JC is upward closed and hereditary but does not glue. Shared stance is
downward closed. Concord is neither (`concord_not_monotone`).

---

## 4. Primitives, data and assumptions in force after stages 94–101

### 4.1 Primitive structures (DEPENDENCIES §1, updated by 94–101)

The column "kind of evidence" follows the stage-102 audit (A4):
- **definitional**: the datum is a free parameter of the model class by construction, and the pair
  shows only that (94.REV3);
- **genuine separation**: a non-definability result that does not hold merely because the datum is a
  free field;
- **reduction**: the cited result folds the datum into others; it is evidence of a bridge, not of
  independence;
- **none**: no separating pair, or the cited result is not a separation pair.

| ID | Structure | Independence evidence | Kind of evidence | Status after 101 |
|---|---|---|---|---|
| P1a | branching: tree of moments, histories as maximal chains (`Chains.IsTree`) | `Consolidate.p1a_padoa` | definitional | basic |
| P1b | time: the order of moments; separately, ℕ/ℤ clocks for attitudes | `Consolidate.p1b_padoa` (order); `Commitment.strangers_model` (clock) | definitional (order); none for the clock (`strangers_model` shows agreement now and not later, not a separation pair) | basic. The clock is **partly** bridged to the tree: attitudes along one history transport (`Unify.transportC_spec`), and 58.THM1 holds on every branch (`covenant_endures_tree`). Future-dependent attitudes are not covered (`branching_not_glued`) (94) |
| P2 | choice: NC partitions per agent and moment, with act types | `p2_choice_padoa`, `p2_types_padoa` (cross-time), `Directed.identification_padoa` (cross-agent); 81.THM5 `plurality_underdetermined` | definitional | basic. Act-type identification is idle for JC (87.THM2) |
| P3 | information: partitions πᵢ | `p3_padoa` | definitional | basic. Plausibility for belief (`Belief`'s `pl`) is a further structure, not listed as a primitive (core.md §1.1) |
| — | plausibility (for belief) | none (argued: partitions are factive, belief is not) | none | not in DEPENDENCIES §1; CORE §6 item 1 |
| P4a | will: the admissibility role; at each level a set (95.CEX3); binary or graded | `Primitives.will_not_from_evaluation`; `graded_will_not_from_evaluation` | definitional (both pairs are over the free product `(Bool → ℕ) × _`) | basic. Graded wills a supported variation (95, 99) |
| P4b | evaluation: preference, a chain of sets | `Primitives.evaluation_not_from_will`; `restraint_not_threshold` (20.THM1) | definitional (the pair); `restraint_not_threshold` is a hypothesis-relative non-monotonicity, not a separation of the datum | basic as data. Its **role** is identified only as "the attitude that does not guide" (99.THM5); evaluation has no formalised law of its own (99 doubts) |
| P4ˢ | shared or joint will W | `PrimarySense.shared_padoa`, `JointWill.hysteresis_padoa`, `Powers.wsel_irreducible` | partly genuine: `hysteresis_padoa` shows history-dependence; `shared_padoa` definitional; `wsel_irreducible` near definitional | interpretation-dependent: absent under F-I, a datum under F-S (§6) |
| P5 | propositions as sets of histories | `p5_padoa` | definitional, and only for a **naming map** (the sentence-to-set map `val` is free); it does not show that propositions-as-sets are a separate primitive (they are `Set H`) | basic. An optional description layer is needed only for agreement-that on necessary matters (85.PHIL2; `hyper_padoa`) |
| P6 | persistence and plurality | `kept_not_definable_from_slices` (by construction), `disclosure_breaks_criteria` (83.REV1), `Challenge.pair_endures_not_persistence_free` | **genuine separation** (relative to criterion c′ in a toy model) | primitive for attribution and for subgroup endurance; idle for whole-group JC in a fixed population (81.THM1 with 94.REV2) |
| P7 | objective good / independent obligation (part of R₀) | `Obligation.indep_not_determined`, `Powers.tn_padoa` | definitional (`eff` never produces `.indep`, so unreachability of an `indep` bond is by construction: `reachability_is_tag`) | only under T_N; since 92 a choice of initial normative state; since 97 split into "uncreated obligations" vs "uncreated enabling rules" |

Further data exposed in 94–101 (frame, R₀, direction, validity record, acceptance flags, power
levels, common scale) are classified in §4.2. The single count of primitive data, and the single
list of stipulated laws and explicit assumptions, are in CORE §4.1–4.2; this section does not
repeat them.

All the attitudes live on one material: sets of outcomes or histories, and chains of such sets
(25.THM3). Under grading, the material difference between will and evaluation disappears (95.THM2).
The roles are then told apart only by laws (95.PHIL1, as revised by 99.REV1).

### 4.2 Explicit data and parameters introduced or exposed in 94–101

These are not new kinds of primitive. Each is free data in its model or an explicit law. The kind of
evidence uses the categories of §4.1.

| Datum | Introduced | Role | Evidence | Kind of evidence |
|---|---|---|---|---|
| **frame (X, grain q, reading mode)**, with a class of admissible readings for comparability | 100.DEF1 | explicit parameter of every agreement claim; mechanism deferred | `grain_matters`; `push_reflects_iff_injective`; `origin_idle` [by construction] | definitional: these show that the verdict **depends on** the grain, not that the grain is undefinable from other data; it is a parameter by fiat |
| **self-binding rule E : ℕ → Set ι** (who may bind themselves when) | 97.DEF1 | explicit law-parameter; the **one unconferred element** (or a bridge `cv`, or a conferring power `conf`), within the power-exercise law (97.PHIL2) | `runR_univ` (92's law = E univ) [by construction]; `rule_padoa` [nearly by construction]; `bridge_padoa`; `runR_inert`, `generative_iff` | definitional (`rule_padoa`, `bridge_padoa`); `runR_inert` and `generative_iff` show what depends on E, not its independence |
| **initial normative state R₀** (duties, powers, entrenchment; contains P7) | 92, 97 | free; fixes T_S vs T_N | `tsR_iff_clean` (for every E) [substantive]; `tn_padoa` | definitional (`tn_padoa`; `indep_not_determined`). `tsR_iff_clean` characterises T_S, it does not separate R₀. `natural_power_any_rule` is not a separation pair |
| **direction** under T_N | 87 | free datum under T_N; the addressee under T_S | `tn_direction_padoa` | definitional |
| **power levels** (level 0 imposes duties; level n+1 confers level-n powers) | 96.DEF1 | parameter | `dts_grounded`, `delegation_witness`, `natural_delegation_ungrounded` | none: these show that groundedness depends on R₀, not that levels are independent |
| **validity record** (capacity, uncoerced, understood, genuine) | 101.DEF1 | **new free data** (component C) | `defect_vs_insincerity`, `defect_blocks`, `sinc_eq_ext_fold` | reduction (not a separation): `sinc_eq_ext_fold` folds sincerity into validity; `defect_vs_insincerity` only separates two free fields (definitional) |
| **binding mode** ext / sinc / cont; revocation permission `rv`; release; initial bond `pre` | 101.DEF1 | fork parameters | `traj_iff`, `scenarios` | — (a fork, characterised per branch) |
| **second-order will K** (and third-order M, argued) | 95.DEF1, 101.DEF1 | attitude data within P4a, applied reflexively | `famK_not_principal`; `conflict_without_violation`, `violation_without_conflict` | definitional |
| **common scale** (levels or unit), per-party vs common rescaling classes | 95, 99.DEF1 | a **hypothesis**, needed only for interpersonal comparison | `common_graded_not_ordinal`; `degree_needs_common_scale`; `agreeDeg_common_scale_iff` | genuine separation, but elementary: orderings do not fix the common graded set |
| **acceptance flags** `ac` (decision) and `accP` (procedure) | 92.DEF1; Unify (94.REV1) | fork parameters; independent | `acceptance_padoa`; `procedure_padoa`; `forks_distinct` | definitional (the flags are parameters of `eff`) |
| **act law** (will guides choice) and **information law** (invariant vs conditioning) | 82.PHIL2 | **stipulated laws** (CORE §4.2) | `law_padoa`; `guidesG_rescale`; `role_from_law` | definitional in the laws (83.REV8) |
| response map (J3′) | 98.DEF1 | free | `snapshot_padoa` | definitional |
| reciprocal rules F₁, F₂ | 96.DEF1 | free | `rule_not_from_profile` | definitional |
| rivalry of items; actor of a transfer | 96.DEF1 | free | `give_vs_take` | definitional |

### 4.3 Assumptions (DEPENDENCIES §2, with later status)

| ID | Assumption | Status after 101 |
|---|---|---|
| A1 | parties given as an indexed plurality | still assumed (P6). Persistence identification is fixed by a `Perm ι`, so the population is constant (challenge item 6) |
| A2 | NC | standard (stit) |
| A3 | IA as a condition, not an assumption | — |
| A4 | finitely many parties where difference-makers are used | fails for infinitely many (24.REV1). For infinitely many parties the definition of agreement is itself an **unmade definitional choice** (24.OPEN1): `JointConsistent` is full intersection for any ι, but "every finite subgroup" or "ultrafilter-many parties" are alternatives. Full intersection is the one used, not one chosen (§6) |
| A5 | party-neutral outcomes where identity gives alignment | conditional (24.REV3) |
| A6 | knowledge as S5 partitions | belief (KD45, 35) and p-belief (49) available |
| A7 | wills are sets | at each level a set (95.CEX3). WLOG for conditional wills via the graph enrichment (82.THM1). Degrees are WLOG via the graph of cuts (95.THM1). A common scale is needed only for interpersonal comparison (99.REV1) |
| A8 | finitely many relations where gluing is used | weakened by dependent choice (50.THM1) |
| A9 | the T_S / T_N fork | kept; restated by 97.THM4 as two questions |
| A10 | the one-will choices JC, JO, DW (six interpretations) | kept open by instruction |
| A11 | ought implies can | not adopted (29.ARG1) |
| A12 | discrete time, finite histories where strategies are used | weakened (50, 62, 71). The normative and commitment layers also run on ℕ, which A12 does not list (challenge item 9). 97 gives T_S on ℤ (97.THM5), but not on dense time (97 doubts) |
| — | **every normative change is the exercise of a held power** | the modelling law under which 97's necessities hold (97.PHIL2). A theory of intrinsically binding promises rejects it. That branch is unmodelled, so this is a fork with one modelled branch (§6), and every N result is conditional on it |
| — | **a frame is given** for every verdict | **relative to well-founded time.** 100.THM14–16 (ℕ-time, strict priority): requiring agreed frames regresses unless it bottoms out in a frame that was not agreed. The Lean content is the well-foundedness of ℕ (`no_infinite_descent`); the frame enters only in the reading of `est`. On ℤ-time a beginningless tower of agreed frames is consistent (100 [REV 102]; 59.THM2, 97.THM5), so there "every frame agreed" is a kept variation (§6) |

---

## 5. Main theorems by theme

Each entry restates its hypotheses. Strength tags follow the notes.

### 5.1 Branching, choice and realisation (component B)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 14.THM1: IA at a moment ⇔ the choices form a product | finite discrete tree, NC | `Tree.ia_iff` | substantive |
| 14.THM2: IA everywhere ⇒ every profile realisable | A12 | `Tree.allRealisable_of_iaAll` | substantive |
| 32.THM1–2: realisable ⇔ viable; viable ⇔ IA everywhere iff no nature | A12 | `viable_iff_allRealisable`, `viable_iff_iaAll_of_noNature` | substantive |
| 32.CEX1: nature can rescue every plan without IA | model | `natureRescue_viable_not_iaAll` | model |
| 38.THM1: every plan robustly achievable ⇔ IA at every node | A12 | `allRobust_iff_iaAll` | substantive |
| 71: every profile realised ⇔ IA everywhere ∧ no busy chooser | partial-order trees, NC, global NoNature; Zorn | `Chains.characterisation`, `noBusy_iff` | substantive |
| 77: finite inductive trees are partial-order trees; NC, IA, realisation agree | `Live` (no dead ends); `dead_end` shows it is needed | `TreeBridge.path_bijective`, `ia_iff`, `realises_iff` | substantive |
| 78.THM3: robust realisation ⇔ IA ∧ escapability | no NoNature needed | `Escape.robust_iff` | substantive |
| 50.THM2: IA ⇔ realisation on ω-histories | dependent choice | `Infinite.realised_of_ia`, `ia_of_realised` | substantive |
| 62.CEX2: busy choosers break realisation | limit moments | `Limits.busy_chooser` | model |
| 94: Limits/Infinite bridged to Chains | — | `Consolidate.limits_nc_chains`, `chains_nc_not_limits`, `infinite_ia_iff_chains` | small substantive |
| 81.THM5: plurality and guarantees depend on how choices are indexed | same tree | `plurality_underdetermined`, `ia_depends_on_count` | model |

### 5.2 Information and knowledge (component I)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 27.THM1: sufficiency characterised; 27.THM2: no least sufficient information | partitions | `Knowledge.sufficient_iff`; THM2's witnesses `sufficient_is0`, `sufficient_is2`, `insufficient_nothing` | substantive; THM2 a model |
| 27.THM6: testimony needs knowledge of the witness | P3 | `testimony_needs_trust` | substantive |
| 33.THM1–2: transparency ⇔ CK; the largest transparent part is CK | monotone knowledge suffices for THM1 | `Common.transparent_iff_ck`, `largest_transparent` | substantive |
| 33.THM3–4: interdependent knowledge-conditioned intentions coincide and generate CK | P3, P4a | `interdependent_gives_ck`, `interdependent_coincide` | substantive |
| 35: under belief, common belief but no coincidence | KD45, self-belief | `Belief.interdependentB_not_coincide` | substantive |
| 43.THM1: GJ without CK of fit | non-nested information | `Witness` (with `nonnested_no_ck`) | model |
| 46: a messenger channel gives no CK and no coordinated attack | lossy channel | `Messenger` | substantive |
| 49: p-conditioned intentions possible iff p ≤ (1−ε)/(2−ε) | p-belief **in the specific ε-lossy messenger model** (Rubinstein-type cells), not p-belief in general; `no_interdependentP_general` also assumes intentions formed after the first message (`hX : ∀ i, X i ⊆ {n ∣ 1 ≤ n}`) | `PBelief` | substantive (in that model) |
| 60.THM1: trust in a free agent is not knowledge | j's information does not anticipate i's choice | `Normative.no_knowledge_of_free_choice` | substantive |
| 69: provenance is not definable from information | — | `Persons.provenance_not_definable` | model |
| 94: Belief's operator CK with op = K is `Common.CK` | — | `Unify.cg_K_eq_ck`; `cb_ne_ck` | small |

### 5.3 Wills, evaluation and degrees (component W)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 25.THM1 (P4 rows): will and evaluation mutually non-definable | free product model space | `will_not_from_evaluation`, `evaluation_not_from_will` | by construction. The docstring's former claim "even when wills are required to be upward closed" (lean-audit F5a; challenge item 11) was removed in 102.REV1; it now says upward closure is not imposed |
| 20.THM1: threshold wills cannot express restraint | some a ∈ L, b ∉ L, u a ≤ u b | `restraint_not_threshold` | substantive (short) |
| 29.THM3: commitment not definable from first-order wills | — | `Restraint.commitment_not_definable` | model |
| 82.THM1: conditional wills = sets over C × X | — | `graphEquiv` (a def), `graphOf_iInter`, `agreeAt_iff_graph` | immediate |
| 82.THM2: 66's consistent states = an agreement set; forced performers its least element | 66's networks | `consistent_iff_mem_agreementSet`, `lfp_least_of_agreementSet` | substantive |
| 82.THM3: uniform overlap notions are hereditary; non-hereditary ones (a unique agreed outcome) are overlap under no uniform encoding | uniform encoding | `overlap_hereditary`, `not_overlap_of_not_hereditary`, `settled_not_hereditary` | substantive |
| 82.CEX3: with per-party encodings everything is overlap | — | `overlap_trivial` | general |
| 82.THM4 (Cantor): no space records every will over itself | — | `no_space_records_all_wills` | immediate |
| 82.CEX4: same static profile, different update law, different agreement | stipulated laws | `law_padoa` | model (by construction in the laws, 83.REV8) |
| 28.THM1–2, 11.COR1: gluing; frustrated triangle; hollow simplex | finite relations, or dependent choice | `extends_of_consistent`, `triangle_no_joint`, `hollow_simplex` | substantive |
| 41.THM0: LK without GE for every family ⇔ cyclic | BFMY imported; (⇐) a paper sketch (28.COR1) | `Cyclic.cycle_no_joint`, `Embedding.embedding` | ✓L modulo BFMY |
| 95.THM1: graded wills = sets over D × X with principal down-set fibres; agreement to degree d = overlap at d; = maximin ≥ d for finite non-empty parties | D a linear order | `hyp_range_iff`, `agreeDeg_iff_overlap` [immediate], `agreeDeg_iff_maximin` | general |
| 95.THM2: a graded will is not definable from the evaluation; costly restraint excludes any monotone function | free product model space `(Bool → ℕ) × GradedWill` for the first | `graded_will_not_from_evaluation` [by construction], `graded_restraint_not_monotone` [general] | by construction; general |
| 95.CEX1: `Lift` ("someone more than lukewarm") is overlap under no uniform encoding | — | `lift_not_overlap` | model |
| 99.THM1: threshold, ordering and common-top agreement are invariant under per-party rescaling | per-party strictly monotone maps | `thrAgree_rescale` [by construction], `sameOrder_rescale`, `commonTop_rescale`; `commonTop_iff_jc` [immediate] | general |
| 99.THM2: degree-d agreement and maximin need common levels | — | `agreeDeg_not_translation_invariant`, `common_graded_not_ordinal` (Padoa) | model |
| 99.THM3: sum and intensity need a common unit, not a common zero | positive affine maps | `sumBest_affine`, `moreIntense_not_scale` | general |
| 99.THM3a: a common scale is a level-indexed system of per-party thresholds; at one level it adds nothing | — | `agreeDeg_common_scale_iff`, `thresholds_as_common_degree` | general |
| 99.THM4: the act law depends only on the ordering | — | `guidesG_rescale` | general |
| 99.THM5: without a law the role is not recoverable; with the act law, the choice law and a divergence, the will is implicitly defined; without divergence it is underdetermined | stipulated act law | `role_not_from_material` [near-immediate], `role_from_law`, `role_underdetermined_without_divergence`, `info_law_blind` [immediate] | general |
| 99.THM6: binary = Bool-graded with top cut; ordinal graded = a chain of binary wills | — | `binary_scale_free`, `cuts_chain`, `jc_iff_agreeDeg_top` | general; some immediate |

### 5.4 Aggregation, neutrality and difference-making (component A, derived over W)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 09.THM3: anonymity excludes a leader | rules over profiles | `Profiles.anonymous_differenceMaker` | substantive |
| 17.THM1: no neutral resolute rule | any number of parties (24.REV2); at least two outcomes (`[Nontrivial X]`) | `no_neutral_resolute` | substantive |
| 26.THM2: the agreement set is anonymous and neutral | — | `Roles.agreementSet_neutral` | substantive |
| 76.THM3: a neutral determinate rule exists iff every profile's symmetries fix some outcome | domain closed under relabelling | `NeutralRules.neutral_exists_iff` | substantive |
| 75.THM1: a determinate standard computed from wills or evaluations is never neutral | at least two outcomes (`[Nontrivial X]`) | `ReductiveTN.determinate_standard_not_neutral` (`:= no_neutral_resolute std`) | immediate (a restatement of 17.THM1) |
| 80.THM1–2: among necessarily linked wills no one alone makes a difference; the whole group is a difference-maker within the possible iff the rule varies on the possible profiles; who makes the difference is mechanism-relative | 83.REV9 | `Intervene.no_differenceMakerOn_of_linked` (carries "among necessarily linked wills"), `grand_coalition_iff` (linkage plays no role in it: `CoalitionDMOn R f univ ↔ ∃ P Q ∈ R, f P ≠ f Q`), `padoa_mechanisms` | immediate (80.THM1–2, as note 80 and the docstring tag them); model |
| 40, 55: no leader by deference under symmetric dependence; partial symmetry allows one | anonymous rule | `Deference.no_total_leader_of_symmetric`, `leader_in_singleton_orbit` | substantive |

### 5.5 Time, commitment over time, abiding (component T)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 58.THM1: if every party is non-narrowing, JC at s gives JC at every t ≥ s | ℕ-clock; finite wills (`Commitment.covenant_endures`, over `Finset`) or set-wills (`AgreementLayers.covenant_endures`, a separate theorem with the same short name) | `Commitment.covenant_endures`, `AgreementLayers.covenant_endures` | substantive. Preserves JC, **not** concord (`committed_breaks_concord`, 98.REV1) |
| 58.THM2: if JC holds at t and fails at t+1, some party narrowed | — | `end_needs_narrowing` | general |
| 58.THM4, 07.THM3: a broken record stays broken; restored agreement with a broken record | — | `record_stays_broken`, `restored_but_record_broken` | general; model |
| 58.THM6–8: faithfulness composes; all commitments jointly keepable ⇔ every profile realised; robustly ⇔ IA everywhere | `DTree` strategies | `realises_iff_faithful`, `keepable_iff_allRealisable`, `robustlyKeepable_iff_iaAll` | substantive |
| 59.THM2: agreement without a beginning | ℤ | `agreement_without_beginning` | model |
| 94: attitudes along one history transport to the tree; 58.THM1 on every branch; branching attitudes do not glue | compatible families | `Unify.covenant_endures_tree`, `branching_not_glued`, `Ha_not_nat` | substantive |
| 96.THM1: closure along ≤ is abiding (an upper set of times) | any preorder (ℤ included) | `closed_le_iff_abides` | immediate |
| 96.THM2: non-narrowing = abiding of every admission; 58.THM1 is "JC abides" | — | `nonNarrowing_iff_abides`; `covenant_abides` [immediate] | general |
| 96.CEX1: closure along time goes one way only | — | `time_one_way` | model |
| 96.CEX2: indwelling and love-tracking can hold at 0 and fail at 1 | — | `indwelling_need_not_abide`, `love_need_not_abide` | model |
| 96.THM3: 73's MutualIn is closure along "same value", not along time | — | `mutualIn_iff_closed` | general |

### 5.6 Persistence and attribution (component P)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 81.THM1: whole-group JC is invariant under re-identification; covenant endures under some identification | **whole group, fixed population** (94.REV2) | `agr_relabel`, `covenant_endures_some_identification` | near-immediate; substantive |
| 94 (challenge item 6): subgroup endurance depends on persistence | three holders, identical slices | `Challenge.pair_endures_not_persistence_free` | model |
| 81.CEX1: keeping is not definable from slices | slices as `Set.range` (drops multiplicity; lean-audit F8) | `kept_not_definable_from_slices` | by construction |
| 83.REV1: after full disclosure, memory and causal links allow both identifications | toy model, criterion c′ | `disclosure_breaks_criteria` | substantive |
| 81.THM2: no slice criterion separates twins | — | `twins_not_separated` | general |
| 88.THM7: saying **who** departed needs an identification | — | `JointWill.departure_needs_identity` | general |
| 96.THM4: "every holder's admissions abide" is not fixed by slices; persistence is a precondition of abiding | via 81.CEX1 | `abiding_not_persistence_free` | model |

### 5.7 Joint will and collectives (component J)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 84.CEX4: role wills do not fix the shared will | Bool × Bool | `PrimarySense.shared_padoa` | by construction |
| 88.THM3: rectangular joint wills ⇔ product ⇔ conditionally free | two parties | `rect_iff_product`, `rect_iff_condFree` (12.THM4) | general |
| 88.THM4, CEX2: the emergent W persists between revisions; same current profile, different W | revision record c | `emergent_persists`, `hysteresis_padoa` | general; model |
| 88.THM5: F-I is the always-revising case; F-S and F-I coincide iff the overlap changes only at revisions | — | `fi_special`, `collapse_iff` | general |
| 88.THM8: under F-I no one can depart from the shared will | — | `fi_no_departure` | immediate (one unfolding plus `fi_special`) |
| 91.REV1: the emergent W never links under role wills | role-restricted wills | (88 caveat) | argued from structure |
| 92.THM7–8: if the chooser's selection is fixed by their will, nothing new; under free selection W is not a function of the wills and revision record, but is of these plus the choice record | free choice (P2) | `wsel_own_will`, `wsel_irreducible` | general; model, near by construction |
| 92.THM9, CEX5: rectangular wills and selections give rectangular W; a diagonal selection gives a linking W | room inside the overlap | `wsel_rect`, `wsel_linking` | substantive; model. Linking enters only through a non-rectangular selection (lean-audit F9) |
| 89.THM1–2: "we match" is realisable and committable only by the pair | non-empty role wills | `diag_collective_not_individual`, `only_pair_commits` | model |
| 89.THM6, THM8: duties of an adopted protocol guarantee the covenant; every failure is someone's | protocol adopted | `duties_guarantee`, `comm_attributable` | substantive |
| 89.CEX1–3: the culprit depends on the protocol; failure without culpability; violation without failure | — | `culprit_padoa`, `failure_without_culpability`, `violation_without_failure` | model |
| 73: mutual information-containment = equal partitions; mutual will-containment = one will; reflexive relations never discern | — | `Indwelling.mutualIn_iff_same_partition`, `will_containment_collapse`, `reflexive_never_discerns` | general |

### 5.8 The normative layer (component N)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 60.THM1–9: trust, entitlement and expectation under T_S | T_S by construction; entitlement a bridge principle | `Normative.*` | mixed; 60.THM9 by construction (64.REV1) |
| 65: rings of conditional covenants are all or nothing; one breach unravels | act-as-bound (74.REV13) | `ring_all_or_nothing`, `breach_unravels` | substantive |
| 66.THM1–2: a network is determinate iff it has no self-supporting group; forced performers = least fixed point | act-as-bound | `determinate_iff`, `forced_performers` | substantive |
| 67.THM1–6: T_S as the special case of a T_N model; independent obligations not definable; dilemma vs priority | named bridge principles | `ts_obligations` [immediate], `indep_not_determined` [by construction], `dilemma`, `determinate_standard_forces` | mixed |
| 70: threshold networks (k-core); reputation deters iff g ≤ δr/(1−δ) | act-as-bound; mechanical grim j | `Threshold.determinate_iff`, `Reputation.self_enforcing_iff` | substantive |
| 72.THM1: joint satisfiability of obligations = JC of the same sets | — | `jointly_iff_agreement` | definitional |
| 87.THM2: overlap and fit are invariant under per-agent relabelling of acts | — | `overlap_invariant`, `fit_invariant` | immediate |
| 87.CEX2–3: direction is an addressee under T_S, a further datum under T_N; not recoverable from benefit | — | `ts_direction_padoa`, `tn_direction_padoa`, `no_benefit_rule_ts`, `no_benefit_rule_tn` | by construction; model |
| 90.THM1–2: Hohfeld's eight positions from one relation, without loss | correlative frame | `correlatives` [immediate], `laws_iff_frame` | substantive |
| 90.THM3, CEX2: liberty, power and immunity have no correlative duty by nature; a collective can owe what no member owes | — | `entitlements_without_duty`, `collective_padoa` | model |
| 90.THM4: surplus entitlement re-expressible with a placeholder bearer, which may be an orphan | half-correlative | `ent_dissolves` | by construction (91.REV3: "dissolves" withdrawn; there is no 90.THM5–6) |
| 90.THM9, CEX4: 87's `Owed` is the bond duty; bearer, addressee, beneficiary, source and content are distinct fields | — | `owed_iff_bduty`, `fields_distinct` | general; model |
| 90.THM10–13: invalid at inception never binds; override and extinction coincide iff no obstacle that arose after valid inception ever clears; they coincide at t0 | `Timed` | `inception_invalid` [immediate], `override_eq_extinguish_iff`, `revive_vs_extinguish`, `single_moment_collapse` | immediate; substantive |
| 90.THM14: after a blocked promise either the primary or a secondary duty holds | free predicate | `primary_or_secondary` | by construction; the content claim is argued (91.REV2) |
| 92.THM1–2: from `empty`, every duty traces to an act of its bearer; a bond is reachable iff its source is not `indep` | this act repertoire; **and** the self-binding rule (97.THM0, 97 dependence list) | `ts_traced`, `ts_reachable_iff` | substantive. `ts_reachable_iff` (⇐) depends on the rule |
| 92.CEX2: an unconferred power over another yields an untraced duty | — | `tn_natural_power` | model |
| 92.THM4–6: only own acceptance confers power over oneself; exit is prospective; the state depends only on earlier acts | not entrenched; no re-acceptance (no witness that this hypothesis is needed, lean-audit F16) | `immunity_preserved`, `prospective_exit`, `run_local` | substantive |
| 94: three T_S notions reconciled: TS92 ⇒ TS90 ⇔ TS67 (all bearers); the converse fails | — | `Unify.ts92_to_ts90`, `ts67_iff_ts90`, `ts67_not_ts92`, `ts92_iff_clean` | substantive |
| 94: vows (`owedTo` none) under T_S | — | `vts_traced`, `vts_reachable_iff` | substantive |
| 94: Powers states map into Hohfeld frames, losing content-relativity of powers | — | `Consolidate.toHBond_injective`, `toFrame_laws`, `power_content_free` | small |
| 96.THM6: in 92, a received power can never be passed on | — | `no_onward_giving` | general (induction) |
| 96.THM9, CEX6: with levelled powers from an empty start, every power over x traces to x's acceptance at that level or above; a natural level-1 power yields a power with no acceptance | levels | `dts_grounded`, `delegation_witness`, `natural_delegation_ungrounded` | general; model |
| 97.THM1, CEX3–4: a self-duty needs both the power and its use; same everything, with and without the rule | duty-free start, ac = false | `self_duty_needs_both`, `rule_padoa`, `power_without_act` | general; nearly by construction; immediate |
| 97.THM2–3: with E empty nothing arises; a duty is reachable iff E is somewhere non-empty | — | `runR_inert`, `generative_iff` | general |
| 97.THM4: **for every rule E**, T_S holds on all histories iff R₀ has no duties and no powers | — | `tsR_iff_clean` | substantive |
| 97.CEX1–2: an unconferred self-binding rule is compatible with T_S; an unconferred power over another breaks T_S under every E | — | `rule_not_obligation`, `natural_power_any_rule` | model |
| 97.THM5–6: on ℤ, every duty originates in a promise iff each duty was absent at some earlier time and is self-sourced; a duty present at all times is the T_N case | ℤ-trajectories; discrete | `tsorig_iff`, `beginningless_not_orig` [immediate] | substantive; immediate |
| 97.CEX6: the weak "some earlier promise" version is vacuous | — | `regress_idle` | model |
| 97.THM7–9, CEX9: conferral moves the question up a level; convention needs a non-derivable bridge; circular adoption never fires | grounding model | `g_inert`, `no_bootstrap` [immediate], `bridge_padoa`, `g_duty_source`, `g_power_source` | general; model |

### 5.9 Commitment: attitude and bond (component C)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 95.THM4: "committed to φ" is membership in `within φ`; non-narrowing is faithfulness to `keepOpen` | — | `committed_iff`, `nonNarrowing_iff_second` | immediate |
| 95.THM5: a second-order will is `within φ` iff down-closed and contains its union; `keepOpen L` iff up-closed and contains its intersection | — | `eq_within_iff`, `eq_keepOpen_iff` | general |
| 95.CEX3: 58.THM5's family is neither form: a genuine second-order will is already in use | link to `Commitment.fam 0` by inspection | `famK_not_principal` | model |
| 95.THM6: no space carries every profile of wills over itself; wills conditioned on others' first-order wills are graphs | non-empty holders | `no_universal_profile_space`, `conditioned_on_other_is_graph` [immediate] | general |
| 95.CEX4: a divided will (level conflict) without violation, and violation without conflict | — | `conflict_without_violation`, `violation_without_conflict` | by construction |
| 101.THM1: six notions (willing an outcome, intending, maintaining, undertaking validly, being bound, fulfilling) independent except for genuine dependencies | **modes ext and sinc only** (`six_realise` has `hm : m ≠ .cont`); 64 patterns checked; 48 occur when the rule is absent at the relevant time | `six_realise`, `bound_traces`, `fulfils_bound`, `tn_bound_without_undertaking` | models; several immediate |
| 101.THM2: under ext the promisee's claim depends only on the public record | — | `ext_attitude_invariant` [by definition], `ext_claim_of_record` | general |
| 101.THM3: under sinc, private disposition at the moment of promising changes the claim | — | `sinc_private_padoa` | model; `sinc_claim_not_blind` close to definitional |
| 101.THM4: under sinc a later change of heart cannot extinguish a formed bond; under cont it can | `no_private_extinction` has `hm : m ≠ .cont` | `no_private_extinction`, `cont_private_extinction`, `bound_congr` | general |
| 101.THM5: sinc is ext with sincerity as one more validity condition | — | `sinc_eq_ext_fold`, `defect_vs_insincerity` | general; model |
| 101.THM6: exact characterisation of (intention, bond) histories per mode; without permission to revoke the promiser cannot exit | `promiser_cannot_exit` has `hm : m ≠ .cont` | `traj_iff`, `scenarios`, `promiser_cannot_exit` | general |
| 101.THM7: **under ext and sinc**, no commitment primitive: the attitude from P4a reflexively (95), the bond from 97's power | from a clean start (`hpre : ¬ N.pre`), with no extinguishing events (`hn : ∀ u, ¬ Ext …`); the bridge covers creation and persistence only. **Under cont there is no bridge**: the bond is the run plus an intention-tracking lapse, which 97's run cannot express; "no primitive" for cont is argued, not proved | `bridge_ext`, `bridge_sinc`, `claim_iff_bound` [by definition], `sinBound_not_abides` | general (ext, sinc) |

### 5.10 The outcome frame (100)

Hypotheses throughout: a map q : X → Y (the grain), profiles over X, and the reading mode named.

| Result | Lean | Strength |
|---|---|---|
| 100.THM0–1: a homogeneous frame is always comparable | `frame_comparable`, `agreeOn_frame_iff` | immediate |
| 100.THM2: pulling coarse wills back to X reflects JC; with at least one party, pullback preserves JC for every profile iff q is surjective | `jc_of_jc_pull`, `jc_pull_iff` (⇐), `jc_pull_preserves_iff_surjective` (both directions, `[Nonempty ι]`; added after audit A7), `jc_pull_not_surj` (an instance) | general |
| 100.THM3 (outer): coarsening preserves JC and can create concord; can lose stances | `jc_push`, `coarsening_creates_concord`, `coarsening_loses_stance` | general; models |
| 100.THM3: two-party disagreement survives coarsening iff q is injective | `push_reflects_iff_injective` | substantive |
| 100.THM3a (inner): for surjective q, inner JC implies fine JC; inner coarsening can destroy JC; for saturated wills and **surjective q** the readings coincide (without surjectivity they can differ: `saturated_needs_surjective`, added after audit A8) | `jc_of_jc_inner`, `inner_destroys_jc`, `inner_eq_push_of_saturated` (`hq : Surjective q`), `jc_push_iff_of_saturated`, `saturated_needs_surjective` | general; the last a model |
| 100.THM3a: image ⊣ preimage ⊣ inner | `push_subset_iff`, `pull_subset_iff_inner` | immediate (a three-line Galois half) |
| 100.THM5: agreement at every candidate grain iff at the finest; disagreement at every grain iff at the coarsest | `robust_agree_iff_finest`, `robust_disagree_iff_coarsest` | substantive |
| 100.THM8: for a profile with at least one party (`[Nonempty ι]`), coherent wills and a shared stance (`SharedStance P`), some yes/no grain built from the wills yields concord | `grain_manufactures_concord` | close to a trivialisation |
| 100.THM9–11: different spaces per party; bare comparability is trivial | `independent_aspects_talk_past`, `comparable_unit` | general |
| 100.THM12–13: agreement about the matter and within it are independent; an agreed grain does not fix the verdict | `about_within_independent`, `agreed_grain_decides` | model |
| 100.THM14–16: no infinite descent of prior agreed frames | ℕ-time, strict priority | `no_infinite_descent`, `grounded_of_prior` | immediate: the well-foundedness of ℕ. No frame occurs in either statement; the frame content is in the reading of `est`. On ℤ-time the result fails (100 [REV 102]) |
| 100.CEX4–6: incomparability vs ignorance | `insufficient_knowledge`, `genuine_incomparability` [by construction], `unknown_comparability` | models |
| 100.THM19, CEX7: origin idle for the verdict; legitimacy can differ | `origin_idle`, `legitimacy_padoa` | by construction |

### 5.11 Giving, reciprocal purpose (96)

| Result | Hypotheses | Lean | Strength |
|---|---|---|---|
| 96.CEX3: giving is an act, not a change of state: same holdings, gift or taking | — | `give_vs_take` | by construction |
| 96.THM5: receipt without acceptance; non-rival giving keeps; disclosure refines | — | `receipt_without_acceptance`, `nonrival_keeps`, `disclose_refines` | immediate; general |
| 96.THM7–8: consistent reciprocal pairs are fixed points; monotone rules always have one | rules F₁, F₂ : Set X → Set X; THM8 needs both monotone (Knaster–Tarski via `OrderHom.lfp`) | `consistent_iff_fixed`, `monotone_consistent` | general |
| 96.CEX4–5: one-sided contrariness has no consistent pair; the rule is a datum | — | `spite_none`, `rule_not_from_profile` | model; by construction |

"For the other", which separates a gift from a transfer, is 73's `love_not_from_acts` pair (96.PHIL1).

---

## 6. The forks, and exactly where they differ

No fork is resolved here. "Where they differ" names the result that locates the difference.

| Fork | Branches | Where they differ | Where they agree |
|---|---|---|---|
| **T_S / T_N** (A9) | T_S: all obligations from one's own acts. T_N(obl): some uncreated obligations. T_N(good): a supplied standard g | **R₀** (97.THM4 `tsR_iff_clean`, for every rule E); `tn_padoa`; `indep_persists` [by construction]; on ℤ, a duty present at all times (97.THM6). After 97: "which obligations exist uncreated" (T_N proper) vs "which enabling rules exist uncreated" (T_S needs at least one, self-directed: 97.CEX1–2) | `Collective.ts_le_tn` (T_S binding ⇒ T_N binding) [by definition: the `Legit` table is a definition, and T_N's table is T_S's plus `.indep`; so T_N is **modelled** as an extension of T_S]; 86.THM4 `tn_network_ts_equivalent` is a tautology (91.REV9), so "covenant needs only T_S" is argued |
| T_S definitions | TS67 (indep = ∅), TS90 (all bonds commit-sourced), TS92 (reachable from clean start) | TS92 ⇒ TS90 ⇔ TS67-for-all-bearers; `ts67_not_ts92` | — |
| **F-S / F-I** (shared will) | F-S: W its own bearer. F-I: W = current overlap | F-I is the always-revising case (`fi_special`). They coincide iff the overlap changes only at revisions (`collapse_iff`). `hysteresis_padoa`. Departure and error exist only under F-S (`fi_no_departure`). Linking F-S: static `Mixed` with free W, or dynamic via free selection (`wsel_linking`) | at a time with joint-content wills each embeds in the other (`fi_to_mixed`, `fs_to_fi`, immediate). *Vocabulary:* DEPENDENCIES and 22 use the interpretations I1–I6 and the trigger T-DW ("P4ˢ needed under I3–I6 with T-DW"); 22 calls I6 "F-S proper". No theorem bridges the I1–I6 vocabulary to F-S/F-I; the correspondence is by that label only |
| **divergence / error / breach / legitimate revision** | four notions (88.CEX3) | `four_way` [by construction in standing, K, O]; breach without departure (`breach_without_departure`); departure from a past overlap is divergence unless committed (`overlap_departure`) | under T_S, if W's standing comes only from the member's own commitment to defer, error collapses into breach (88.PHIL1, argued) |
| **collective covenant** | the pair as bearer (89 (a)) vs individual duties | individual duties come only from an adopted protocol; the culprit depends on it (`culprit_padoa`, `comm_culprit_padoa`) | failure and fault come apart both ways (89.CEX2–3) |
| **binding without acceptance** | T_S: needs a prior own act; T_N(obl): an unchosen membership binds | `ts_binding_traces` vs `tn_binds_without_act`; coercion is theory-relative (`classification_splits`) | "others' shared will alone never binds" holds by stipulation of the `Legit` table (91.REV5) |
| **accP** (accepting a procedure commits) | true / false | `Unify.procedure_padoa`; `unity_iff_all_accepted_cond` (89.THM15 is the true instance); `unity_false_needs_tn`. The binding half depends on the rule E (97) | `forks_distinct`: independent of `ac` |
| **ac** (accepting a decision commits) | true / false | only after annulment of the decision: still bound by one's own act, or not (`acceptance_padoa`, `ac_only_duty`). Depends on the rule E (97) | `accDec_idle` [immediate] |
| **Hohfeld correlative / non-correlative** | Frame (correlative) vs free entitlement | only on **orphan claims** (90.PHIL1): `laws_can_fail`, `ent_further_padoa`; the half-correlative model uses a placeholder bearer that cannot be told from an orphan (91.REV3) | THM10–14 and CEX4 hold independently of correlativity |
| **direction of obligation** | T_S: addressee; T_N: free direction datum; vows (no addressee) | `ts_direction_padoa` vs `tn_direction_padoa`; benefit is separate (`no_benefit_rule_ts`/`_tn`, `fields_distinct`) | one bond field `owedTo : Option` for both (90.PHIL2); vows by `Unify.vts_traced` |
| **invalid promises** | void / override (revives) / extinction (secondary duty) / dilemma / priority | override vs extinction differ exactly when an obstacle that arose after a valid inception later clears (`override_eq_extinguish_iff`, `revive_vs_extinguish`). 87.CEX5's gap mixed two readings (`priority_gap_closed`) | invalid at inception: identical (`inception_invalid`); at t0 identical (`single_moment_collapse`); each reading correlative (90.THM15, immediate) |
| **commitment: attitude / bond** | attitude (second-order will, 95); bond (97's power); linked by ext / sinc / cont | 101.THM6 table: (b) bond with no intention ever: ext yes, sinc no, cont no; (c) intention lost, bond persists: ext yes, sinc yes, cont no; (d) intention after the bond: ext yes, sinc no, cont no. Only cont lets private change extinguish another's claim (`cont_private_extinction`); sinc lets private disposition **prevent** but not extinguish (`sinc_private_padoa`, `no_private_extinction`) | (a) intention before the promise, and (e) termination with intention: all three yes. sinc = ext with sincerity as a validity condition (`sinc_eq_ext_fold`). [108] ext is the **preferred normative model** (user decision after 103); sinc and cont are kept as named alternatives, and the preference is not a mathematical necessity (`core_selects_no_mode`). Only ext and sinc are bridged to 97's run (`bridge_ext`, `bridge_sinc`); cont has no bridge, and `six_realise` excludes it |
| **graded wills** | binary; graded-ordinal; graded with a common scale. [108] Strong agreement: S1 (own reference point), S2 (minimum on a common scale), S3 (aggregate), never interchangeable (104) | only on interpersonal notions: common-d agreement, maximin, the common graded set (common levels: `common_graded_not_ordinal`), sum and intensity (common unit: `sumBest_not_scale`) | binary = Bool-graded (`jc_iff_agreeDeg_top`); ordinal = chain of binary wills (`cuts_chain`); threshold, ordering and common-top agreement are scale-free (99.THM1); [108] S1 needs no comparison, S2 needs common levels, S3 a common unit; S3 ⇏ S2 (`sumStrong_not_minStrong`) |
| **reading mode** | [108] lenient = outer (used by 98's `AgreeOn`) / strict = inner / grain-respecting (defined only on saturated wills); a supported variation, kept as three named constructions by the user's decision (105) | exactly when wills do not respect the grain: outer coarsening can create concord (`coarsening_creates_concord`), inner can destroy JC (`inner_destroys_jc`) | for saturated wills and a surjective grain the readings coincide (`inner_eq_push_of_saturated`, which needs `hq : Surjective q`; `saturated_needs_surjective` shows it fails otherwise) and nothing is lost (100.THM3a) |
| **power-exercise law vs intrinsic binding** (97.PHIL2) | every normative change exercises a held power / promises bind intrinsically | **only the first branch is modelled.** Every N result, and the claim that every grounding route ends in one unconferred element, is conditional on it | — (the second branch has no model) |
| **frame given vs agreed frames all the way down** (100.THM14–16) | well-founded (ℕ) time: some frame is given, not agreed / ℤ-time: a beginningless tower of agreed frames | only on the time branch: the no-regress result is the well-foundedness of ℕ (`no_infinite_descent`); on ℤ an ungrounded tower is consistent (100 [REV 102]; compare 59.THM2, 97.THM5) | origin is idle for the verdict on both (`origin_idle`) |
| **agreement for infinitely many parties** (24.OPEN1) | full intersection (used) / every finite subgroup consistent / ultrafilter-many parties | a definitional choice that is **unmade**: `JointConsistent` is full intersection for any ι, by use, not by decision. The candidates can differ only with infinitely many parties (for instance, every finite subfamily consistent and the whole family not); no result compares them | the first two coincide for finitely many parties |
| [108] **sincerity variant** (sinc-type modes) | present intention (second-order will) / resolve to keep it (third-order will) | `intent_without_resolve`, `resolve_without_intent`; the two lapse rules give opposite verdicts (`lapse_intent_vs_resolve`) | `boundV_ofMode` recovers ext, sinc, cont |
| [108] **heir rule at a split** (107) | duplicate / designate one / extinguish | breach differs across the rules (`split_rules`, `breach_needs_rule`) | among **total** rules, no choice without a split (`heir_unique`, `split_iff_rule_choice`); [109] extinction is not total, and admitting it makes carry vs extinguish a choice at every non-empty succession, merges and bijections included (109); the bijective case is 81 (`breachH_recovers_81`) |
| [108] **collective continuity** (107) | chain of overlapping membership / same constitution | each holds where the other fails (`continuity_criteria_differ`); chain continuity allows two successors (`collective_fission`; [109] constitution is not tested there) | [109] fixed-set identity fails under gradual replacement while chain continuity holds (`ship_identity`; constitution not involved) |
| [108] **bond read from fact or from assessment** (106) | actual validity (adopted) / the promisee's assessment (`BoundAssess`, named, not adopted) | `assess_variant_diverges` | [109] they agree where the promisee's information decides validity (`assess_variant_cellwise` is constant on its cells); `warranted_bound` concerns the actual bond only |
| one-will choices JC / JO / DW, interpretations I1–I6 (A10) | 19, 22 | each idle without its trigger (22.THM1, proof by inspection, 24.REV7) | kept open by instruction |

---

## 7. What is known NOT to be derivable (Padoa pairs)

Each row is a machine-checked pair: two models agreeing on everything listed, differing on the
target. Most hold **by construction** over free data (94.REV3). They show that each notion reads
its own datum, not that the primitives are independent under further laws.

| Not derivable | From | Pair | Strength |
|---|---|---|---|
| branching (P1a) | the rest of `Prim` | `Consolidate.p1a_padoa` | by construction |
| time (P1b) | other fields, present value of the course | `p1b_padoa` | by construction |
| choice (agent vs nature) | everything but partitions | `p2_choice_padoa` | by construction |
| cross-time act types | partitions | `p2_types_padoa` | by construction |
| cross-agent act types | scenarios, kernels | `Directed.identification_padoa` | by construction |
| information (P3) | everything but π | `p3_padoa` | by construction |
| propositions (P5) | all attitudes | `p5_padoa` | by construction |
| will | evaluation | `will_not_from_evaluation` | by construction |
| evaluation | will | `evaluation_not_from_will` | by construction |
| graded will | evaluation | `graded_will_not_from_evaluation` | by construction |
| the will role | static material, without a law | `role_not_from_material` | near-immediate |
| update law | static profile and evidence | `WillShape.law_padoa` | model |
| shared will | role wills | `PrimarySense.shared_padoa`; `UnityLink.padoa_link_breach` | by construction |
| emergent joint will | current overlap | `JointWill.hysteresis_padoa` | model |
| freely selected joint will | wills plus revision record | `Powers.wsel_irreducible` | near by construction |
| commitment (first-order data) | wills | `Restraint.commitment_not_definable`; `UnityLink.covenant_not_from_acts` | model |
| keeping / breach attribution | per-time slices | `kept_not_definable_from_slices`; `disclosure_breaks_criteria` | by construction; substantive |
| subgroup endurance | slices | `Challenge.pair_endures_not_persistence_free` | model |
| distinctness (Agr₂₃) | will profile | `agr23_padoa` | model |
| non-coincidence | snapshot | `snapshot_padoa` | model |
| degree agreement | per-party ordinal rankings | `degree_needs_common_scale`; `common_graded_not_ordinal` | model |
| independent obligation | acts and promises | `Obligation.indep_not_determined`; `Powers.tn_padoa` | by construction |
| direction | benefit; addressee under T_N | `no_benefit_rule_ts`, `no_benefit_rule_tn`, `tn_direction_padoa` | by construction |
| collective duty | individual duties | `Hohfeld.collective_padoa` | model |
| self-binding power | acts and attitudes | `BindingNorm.rule_padoa`; `bridge_padoa` | nearly by construction |
| procedure / decision acceptance flags | acts, powers, attitudes | `procedure_padoa`; `acceptance_padoa` | by construction (the flags are parameters of `eff`) |
| the culprit | covenant and outcome | `Collective.culprit_padoa` | model |
| awareness | plausibility | `Reconceive.aware_vs_excluded` | by construction |
| description content | possibility content | `Reconceive.hyper_padoa` | by construction |
| mechanism | admissible profiles | `Intervene.padoa_mechanisms` | model |
| provenance | information | `Persons.provenance_not_definable` | model |
| standard g | will | `UnityLink.good_not_from_will` | by construction |
| giving vs taking | holdings | `give_vs_take` | by construction |
| reciprocal rule | profile | `rule_not_from_profile` | by construction |
| sincerity's effect on the claim | public record | `sinc_private_padoa` | model |
| legitimacy | frame origin and verdict | `legitimacy_padoa` | by construction |

---

## 8. What remains open

Grouped by kind. "F" is 79.ARG3's foundational class; "E" extensible.

### 8.1 Foundational (F) items opened in 94 and their status

*[109] Every recorded open label (214) and every item of this section is classified one by one in
[consolidation/open-classification.md](consolidation/open-classification.md), with the five codes
of 108.DEF1. That table also lists the items whose resolution could force a change to CORE
(challenge item 8, breach semantics, release in N, 84.OPEN1, the self-inclusive part of 82.OPEN1,
plausibility, coercion's baseline, a law for evaluation, 24.OPEN1) and the mis-recordings below,
which are corrected here by [109] notes rather than by rewriting.*

| Item | Status |
|---|---|
| 94.F1 outcome space and grain | **answered as an explicit parameter** (100; REV at 94). The mechanism of establishment is deferred. User questions 100.Q1–Q3 open. [108: decided; 105] |
| 94.F2 binding norm | **answered** (97; REV at 94): not derivable from acts and attitudes (`rule_padoa`, nearly by construction); needed for obligations to **arise from acts** (all of T_S; the act-generated part of T_N), not for T_N's uncreated obligations, which bind without it (`indep_persists_anyRule`). **Within models where every normative change exercises a held power** (97.PHIL2), and for the conferral and convention routes modelled, every grounding ends in one unconferred element; in Lean this rests on `g_inert` for the one grounding model built and on the immediate `no_bootstrap`. No ultimate justification attempted |
| 84.OPEN1 honesty criterion stronger than uniformity | **open (F)**; [109] classed UPC in 108.THM2. The root's status as "root of the thin senses" is conditional on it (93 [REV 98.REV1]) |
| A7 degrees | investigated (95, 99). User questions 95.Q1, 99.Q1–Q3 open. [108: decided; 104] |
| [108] 81.OPEN1 changing parties | investigated as a potential foundational question (107): joining, leaving and absence derived over a presence record; splitting and merging an extension; ~~no foundational correction, scope text corrected (108.ARG1)~~ [109] one **minimal necessary foundational correction** (the presence record, a conditional datum, CORE §4.1 row 19); the 7 × 7 matrix of cases and consequences is in 109 |
| 82.OPEN1 wills about wills | foundational only in its **self-inclusive** part (95.PHIL2); open there; [109] classed IE in 108.THM2 |

### 8.2 Recorded user questions (both or all readings kept meanwhile)

*[108: all of the questions below were decided by the user after release 0.1.0. They are kept here
as asked; the answers are in 104 (95.Q1, 99.Q1–Q3), 105 (100.Q1–Q3) and 106 (95.Q2, 101.Q1–Q4), and
the class of each answer is in 108.THM1.]*

- **95.Q1.** Is accepting an outcome binary by nature, or can one will to a degree? If degrees, are
  they comparable across parties?
- **95.Q2.** Does a promise bind without the inner commitment? Now the choice among ext, sinc and cont
  [REV 101].
- **99.Q1.** Does "agree strongly" mean everyone above a public anchor, the worst-off high on a
  shared scale, or a high total?
- **99.Q2.** Action fixes only the ordering. Are degrees beyond the ordering part of the will, or
  evaluative content?
- **99.Q3.** Is a calibration between scales itself an agreement the framework should treat, or a
  precondition outside it?
- **100.Q1.** Outer reading (current), inner, or restrict claims to saturated wills?
- **100.Q2.** Should incomparability be relative to an explicit class of admissible readings?
- **100.Q3.** Should grain manipulation (100.THM8) be recorded under 89 as a legitimacy item?
- **101.Q1.** Adopt ext, or keep sinc and cont live?
- **101.Q2.** Are understanding and genuineness read objectively (public)? If private, ext inherits
  sinc's kind of privacy.
- **101.Q3.** If sincerity is required, does it attach to the present intention or to the resolve to
  persist?
- **101.Q4.** Should the validity record be derived from freedom (21, 34) and knowledge (27, 33), or
  kept as free data?

### 8.3 Open items recorded in 95–101 (not numbered as OPEN)

- J3′ (non-coincidence) rests on the stipulated act law (82) (98, open).
- "Agree with" (endorsement) has no formal component (98, open; 84 standing check: argued only).
- The J6 source variants (conformity, obedience, coercion; 00.ARG2, 00.OPEN3) are not layered (98).
- 95 doubts: `Lift` may be selection rather than agreement; that K guides revisions is argued; the
  bag literature is unchecked; nested witnesses for joins argued (95.THM3).
- 96 doubts: `Closed` is thin; 59.PHIL9's ἵνα is causal and was modelled as wills about wills (a
  plan-tree version would be closer); entrusting persons (John 17:6) argued only.
- 97 doubts: 92's `Traced` treats an unconferred self-power over a procedure as non-T_S, so 97.THM4's
  line falls between self-binding acts and procedure powers; ℤ results are discrete and cover
  promises only; no withdrawal of grants, no third-order power; one E covers promise, accept and
  acceptDec together; "own act" is a provenance label not yet linked to P2 (challenge item 8).
- 99 doubts: maps exist only on degrees used; per-party thresholds may be binary agreement in
  disguise; evaluation has no formalised law; the social-choice attribution is REF?.
- 100 doubts: a fair "fix the grain before the wills" restriction is not formalised; the meta level
  is JC only; 100.THM14 assumes well-founded time, whereas under 59's "without beginning" an
  ungrounded tower is consistent; case 6 (different spaces) only through common refinement
  ([109] now 105.OPEN4).
- [109] Of the 101 doubts below, "capacity may duplicate E" is answered by 106.THM5a (as power, yes) and
  109 (as ability, expressible in B given an outcome map, 110.REV1), and "the resolve-to-persist variant M argued only" by 106.THM4.
  The OPEN items of 104–108 are listed in the classification table, not here.
- 101 doubts: whether an intention really is a second-order will (not linked to choice); breach and
  due dates not modelled; one act per time; capacity may duplicate E; the bridge to 97 covers only
  creation and persistence (92 has no release); all models over Bool; the resolve-to-persist variant
  M argued only. Not recorded in 101 (audit A2): there is no bridge for cont, and `six_realise`,
  `no_private_extinction` and `promiser_cannot_exit` all assume `m ≠ .cont`, so "no commitment
  primitive" and the six-notion independence are proved for ext and sinc only.

### 8.4 Extensible (E) items carried from 93 and earlier

80.OPEN1 (mechanisms as structural equations); 81.OPEN1 (fission and fusion); 85.OPEN1
(surprise-specific reconceiving); 85.OPEN2 (logic of the description layer; a fork deferred; [109]
a philosophical choice per 85, UPC);
90.OPEN2 (collective duties reduced to members' conditional duties); [108: 81.OPEN1 investigated in
107, see §8.1; [109] reclassified NFC (minimal), no longer E]; 92.OPEN1 (voting rules and scope
in the powers model; delegation now added by 96); 77.OPEN1; 78.OPEN1; 70.OPEN1–3 ([109] 70.OPEN3 is a definitional decision, UPC); 73.OPEN1
(a symmetric reflexive "in" that discerns); 58.OPEN1 (wills over histories: partly answered by the
Unify transport; future-dependent attitudes open); 24.OPEN1 (definition of agreement for infinitely
many parties; [109] UPC in 108.THM2); 03.OPEN4 (constituted vs continual dependence; [109] also L8 in
§8.6: classed IE in the table); 10.OPEN1–4 ([109] 10.OPEN1 closed by 17.THM1, 10.OPEN2 UPC, 10.OPEN4
partly answered by 48); and the remaining E items of
79's census (66 at stage 75, less those closed since; 83.REV14).

### 8.5 From the consolidation reviews (94): what is still open

Items repaired in 102.REV1 are no longer listed here (see Appendix A).

- **Challenge item 8:** acts in `Powers`/`BindingNorm` have no actor and no simultaneity; T_S
  reachability characterises a provenance tag (`Challenge.reachability_is_tag`).
- **Challenge item 9:** discrete time in the normative layers; A12 does not list them (97 doubts:
  dense time).
- **Challenge item 10:** no release or waiver in `Powers`/`BindingNorm` (`Challenge.self_bond_permanent`).
  101 adds release in `AttitudeBond`, but not in the 92/97 run.
- **Lean audit (stage 93 snapshot; not re-run here):**
  - F5(a) and challenge item 11: **repaired** in 102.REV1. The `will_not_from_evaluation` docstring
    now says upward closure is not imposed;
  - F7: theorem unchanged (`Bridges.ts_network` is still a propositional tautology that never
    mentions T_S); its docstring now marks it an immediate restatement (102.REV1), as does
    lean/README;
  - F8: `Slices` drops multiplicity;
  - F11: several immediate proofs untagged (54.THM0, 82.THM5, 88.THM4, 89.THM14–15);
  - F15: at least five "breach" notions with different types, mostly unbridged;
  - F16: no Lean witness that these hypotheses are needed: 85.THM2 (`hlow`, `hex`), 85.THM4
    (`hbreach`, `ht`), 92.THM5 (`hno`), 80.THM4 (`hloc`), 89.THM15 (`hne`);
  - F17: 157 build warnings (deprecated `if_pos`/`if_neg`/`if_true`, a deprecated import,
    never-executed tactics);
  - F18: `axiom_report.py` scans a narrower token list;
  - §2c: 150 of 737 theorem names were never cited, a few of them substantive
    (`allRealisable_of_iaAll_via_chains_wf`, `realised_of_noBusy`, `cliqueGap_embedding`,
    `ck_public`, `eit_of_transparent`, `neutral_iff`, `viable_of_iaAll`, `allRealisable_of_viable`,
    `conv_implements`, `kerLe_joint_iff`). Counts as of stage 93; the 444 theorems added since were
    not audited for citation.
- **Core review (94) composition items:** plausibility (`Belief.pl`) not listed as a primitive; the
  agreement notions of `Senses` and `Perfections` unbridged to JC (68.OPEN1; `Levels` partly bridged
  by `k1_jc`); layer-0 roster mismatches (`Kernel`, `Gluing` derived; `Tree` an instance of `Chains`).

### 8.6 Scripture gaps still open (consolidation/scripture.md §4)

- L3: the intrinsic, unformed sense of "one will" survives only statically (12.COR2, 22.COR1, 80's
  optional mechanisms). Every dynamic joint-will construction is formed.
- L6: love as the ground of giving and showing: half-answered (96 links giving's "for the other" to
  73's pair; nothing links love to the acts it grounds).
- L8: 03.OPEN4, constituted vs continual dependence, with the edition differences at John 16:13, 16:15.
- L9: full mutual knowledge forcing primitive persistence (81.PHIL2), not carried back to Matt 11:27
  / John 10:15.
- L10: chained provenance (single-channel only).
- "In my name" (John 14:26) not modelled.
- Unrepresentable by construction: persons beyond an index, "of one substance", eternity, presence.

### 8.7 Deferred by instruction

Forgiveness and restoration (07.CONJ1; 92 doubts; 91.REV16: remedy and substitution deferred with
restoration).

---

## 9. Frontiers, and whether they threaten the sufficiency of the core

"Sufficiency" means: the components of CORE.md suffice to express the investigation's targets
(agreement in its layered forms, covenant, breach, obligation, joint will). The checks below are
argued, not proved.

| Frontier | What is known | Threat to sufficiency? |
|---|---|---|
| **Wills about wills (self-inclusive part)** | Cantor bites only when a will must range over the whole attitude, itself included, in one space (95.THM6; 82.THM4). Commitment (95.THM4–5), wills conditioned on others' first-order wills (`conditioned_on_other_is_graph`) and reciprocal purpose at depth 1 closed by a fixed point (96.THM7–8) need no hierarchy | **No for current targets; yes in principle.** No current target needs a self-inclusive will. A target that does (a will about the whole profile including itself) would need a hierarchy, i.e. an extension of W's material, not a new kind of attitude (82.OPEN1, argued) |
| **Type hierarchies** | the analogue for beliefs is Brandenburger–Keisler (REF?) | the same as above: an extension of W; the core's JC operation applies level by level (95.PHIL1: "at each level a will is a set") |
| **Fission and fusion** (81.OPEN1) [108: superseded by 107; see the paragraph after this table] | persistence is a bijective `Perm ι` per time; ι is fixed in every component (T, P, J, N, C); absent members can only be faked as neutral wills (`abstention_is_neutrality`) | **A real expressive limit of P, J, N and C, not of the root alone.** Whole-group JC in a fixed population is persistence-free (81.THM1), but subgroup endurance (94.REV2), breach attribution, departure (88.THM7) and orphan or successor claims (90.CEX3) all read the identification. J's `Wof` is over a fixed ι and N's bearers are elements of ι, so inheritance of bonds by successors, or a covenant with later generations, cannot be written. Replacing bijections by relations changes those, and probably the "same parties later" precondition of abiding (96.THM4). The audit suggests reclassifying 81.OPEN1 from E to F; that classification is left to the user |
| **Collective duties** (90.OPEN2) | collective bearers are already expressible (`Hohfeld.collective_padoa`); individual duties need a protocol (89) | **Low.** If irreducible, collectives become bearers, which the bond structure already allows. The gap is that P2 has no collective chooser except group agency (14.THM6), and 97's E is indexed by individuals |
| **Voting** (92.OPEN1) | `Collective` has a majority procedure with scope; `Powers.decide` is single-holder | **Low for the core; real for A ↔ N composition.** Voting rules are aggregation (component A), where 17.THM1 applies. Integration with powers is missing in Lean |
| **Delegation** | levelled powers (96.THM9, CEX6); grounding is 97's question | **None found.** Levels are a parameter; delegation is grounded from a clean start and ungrounded with a natural level-1 power |

**[108] Changing parties after 107.** Entry, exit and absence are statable over a presence record
(the root on the present parties, `jcon_iff_subtype`); bonds need no change. Fission and fusion need a
succession relation and, at splits only ([110] among total rules; with extinction, at every succession), an heir rule: an extension, with 81's bijections as the
special case. So the row above is a limit of the fixed-universe core, met by a stated extension, not a
threat to sufficiency. Still not formalised: joint wills (J) over a variable population, and heir
rules over 101's multi-step `Bound` (107.OPEN1).

**Scope boundaries of this release (audit A15).** Two boundaries are stated, not resolved:
- **Fixed populations.** *[108: corrected for entry, exit and absence, which are statable (107); see
  the paragraph above. What remains a boundary is fission and fusion without the succession
  extension.]* Every component fixes the index set ι of parties. Fission, fusion, entry,
  exit and successors are not statable. This limits P, J, N and C (row above), not only P.
- **Agreement of wills only.** "Agreement" here is practical agreement: R's components and
  agreement-that are defined on wills. Agreement **on facts** (doxastic) is reached only through the
  attitude-blind root: JC of belief sets is statable (JC reads only sets, not which attitude they
  carry; `jc_iff_jointlySatisfiable` applies the same notion to obligations), and will-equality gives an Aumann-style "same posterior" (09.REM2,
  a remark only). Agreement **about norms** (each party's view of what E or R₀ is) has no formal
  object: N models norms, not attitudes towards them. Stage 00 asked about "a stance"; this release
  answers for stances that are wills.

Two further pressure points, not frontiers in the brief's list:
- **The stipulated act law** carries the will/evaluation role distinction (99.THM5) and J3′ (98).
  Without it, will and evaluation differ only as free data. The core is sufficient only **relative
  to** that law.
- **The validity record** (101) is new free data. If 101.Q4 is answered by derivation from freedom
  and knowledge, it leaves the primitive list; if not, it stays a normative datum. [108: answered in
  part by 106. Understanding derives from knowledge ([110] can be read as knowledge, set by construction; adoption UPC); capacity as power is redundant with E; coercion
  and genuineness stay free. The record stays in the list, with mixed evidence (CORE §4.1 row 15).]

---

## 10. Scripture: structural observations only

*This is not theology. Nothing here proves, supports or refutes a doctrine. A "fit" is one of shape
only, and a misfit is a limit of the framework, not a claim about the text. No significance is given
to the number three. Sources as named in consolidation/scripture.md §1: KJV via BibleGateway (the
page does not name the KJV edition), with Bible Hub as a second witness; Greek from Bible Hub's
Nestle 1904 and Scrivener's Textus Receptus 1894, with Westcott–Hort 1881 where noted; Bible Hub
morphology (base text unnamed) quoted only where both named editions have the same form.*

**Wording [LING].**
- No passage fetched in the consolidation review (scripture.md §1.2 lists them) says "one will". Of
  the fetched passages, those that name a will contrast **two**, each with a possessive: John 5:30
  (τὸ θέλημα τὸ ἐμόν / τὸ θέλημα τοῦ πέμψαντός με; the TR adds πατρός, so the KJV's explicit "the
  Father" there follows the TR) and Luke 22:42 (τὸ θέλημά μου / τὸ σόν, in both editions; the
  request is itself conditioned on βούλει). This is not a claim about the text as a whole: passages
  not fetched name **one** will, for instance John 4:34 and John 6:39–40. They were not read for the
  log and are named here only as unfetched counter-instances to a universal reading. (scripture.md
  §3.1 also cites John 6:38, which contrasts two wills, from the KJV.)
- "One" in John 10:30 (ἐγὼ καὶ ὁ πατὴρ ἕν ἐσμεν, Nestle 1904 and Scrivener 1894) and in John 17:11
  (ἵνα ὦσιν ἓν καθὼς ἡμεῖς, both editions) is neuter ἕν with a plural verb. In 17:21 ἕν is in
  Scrivener 1894 only (ἐν ἡμῖν ἓν ὦσιν; Nestle 1904 ἐν ἡμῖν ὦσιν). In 17:22 both have neuter ἕν, with
  the verb ἐσμεν in Scrivener 1894 and no verb in Nestle 1904 (scripture.md §2.5). The text does not
  say what is one.
- The only "three … one" verse (1 John 5:7) is in the TR 1894 and absent from Nestle 1904. The log
  never relied on it.
- John 5:22 δέδωκεν (Nestle 1904; δέδωκε in Scrivener 1894) is "has given", which places "committed
  all judgment" with the δίδωμι family of John 17.

**Distinctions the mathematics sharpens (scripture.md §5.2).**
- "One will" vs "necessarily coinciding wills" (12.THM2): they differ only relative to interventions,
  role restriction or change rules.
- John 5:19's derivation and 10:30's oneness have the shapes of different mechanisms with identical
  possible profiles (80.CEX4 with 12.COR2).
- Distinctness under unity must be carried by asymmetric relations or a bare index, never by a
  reflexive indwelling (30.THM1 with 73.THM4).
- Equal standing with asymmetric roles is consistent (03.THM1, 26.THM4).
- Luke 22:42 has the shape of divergence without departure on one reading, and of legitimate
  revision on the other; not breach (88.CEX3; 94).
- A command between the parties is T_S (needs acceptance), T_N(obl), or a natural power: three
  non-equivalent readings (92).
- Love as tracking the will vs love as aiming at the good come apart in an ungranted request (73, 86).

**What 95–97 did with the gaps the review found.**
- **μένω** (96). In John 14:10 (μένων) and 15:9–10 (μείνατε, μενεῖτε, μένω) both editions have μένω.
  In John 14:16 the TR 1894 has μένῃ ("abide", as in the KJV) and Nestle 1904 has ᾖ ("be"), so that
  verse counts as a μένω verse only on the TR. Structurally, continuing presence and abiding in love
  are both `Abides` (a relation that, once it holds, keeps holding: 96.THM1). Non-narrowing
  commitment is the same structure (96.THM2). Indwelling (73) is closure across possible histories,
  not through time (96.THM3), and can fail to abide (96.CEX2). Persistence is a precondition of
  abiding, not an instance (96.THM4). So the three-way split was partly one of naming.
- **Giving and receiving** (96): giving is an act, not a change of state (96.CEX3); receiving and
  accepting are independent (96.THM5).
- **Reciprocal purpose** (96): fixed points at depth 1 (96.THM7–8). The ἵνα clauses are causal, and
  modelling them as wills about wills is a stated doubt.
- **Delegation** (John 5:22, 5:27, 17:2): closed by power levels (96.THM9). A conferral of authority
  whose subjects do not accept it has the T_N shape structurally (96.CEX6). This is an observation,
  not a claim.
- **T_S without a first moment** (L4): T_S is coherent on ℤ, given that each obligation began
  somewhere (97.THM5, CEX7).

**What the framework cannot represent** (scripture.md §5.3): personhood beyond an index (the count of
agents is description-relative, 81.THM5); nature or substance ("of one substance" cannot be told from
"related to one object" in a set-theoretic model); eternity (ℤ-time is successive; 69's results need
determinism, which removes free choice); love as more than a ranking rule; presence (73.LIM1).

**The number three.** Nothing in the mathematics forces it. n ≥ 3 is where pairwise overlap can hold
while joint overlap fails (00.CEX1, 84.CEX1), and the same holds for every larger n.

---

## 11. [108] Stages 104–107: the bounded investigations after release 0.1.0

The user decided the recorded questions of §8.2 and asked for four bounded investigations. Each kept
every reading it was told to keep. None changed a component or a law of CORE (108.ARG1).

### 11.1 Degrees: three strong agreements (104; `StrongAgreement`)

- **Definitions.** S1 `RefStrong`/`AnchorStrong` (each party above its own reference level or
  outcome); S2 `MinStrong` (minimum above c on a common scale); S3 `SumStrong` (sum above c, on ℚ).
  "Exceeds" is weak or strict, an explicit parameter `Rd`. An alignment is a family of maps into a
  common scale.
- **What each needs.** S1 is invariant under independent per-party strictly monotone rescaling
  (`refStrong_rescale`, by construction for levels) and, with anchors, is ordinal
  (`anchorStrong_ordinal`) ~~[substantive, small]~~ [109: near-immediate]. S2 survives a common monotone rescaling and fails
  under per-party shifts (`minStrong_common_rescale`, `minStrong_not_perParty_translation`). S3
  survives per-party shifts with one common factor and fails under a common non-affine rescaling
  (`sumStrong_translation`, `sumStrong_not_common_monotone`). So S2 needs common levels without a
  common unit, and S3 a common unit without common levels.
- **Relations.** S1 ⇔ S2 when each party's reference maps to c (`minStrong_iff_refStrong_calibrated`).
  S2 ⇒ S3 at n·c always and at c when c ≥ 0 (`sumStrong_of_minStrong`, `_nonneg`); [109] for every
  c < 0 it fails when there are at least two parties (`minStrong_not_sumStrong_neg`), while with one
  party S2 and S3 coincide. S3 ⇏ S2 and S3 ⇏ S1 (`sumStrong_not_minStrong`): a high total does
  not make everyone keen.
- **Source of the scale.** Supplied, established by a calibrating case
  (`minStrong_iff_anchorStrong_common_anchor`), or agreed: agreement on an alignment is JC over a
  second outcome space (`agreedMin_iff_jc` [immediate]). A supplied alignment gives verdicts with no
  agreement on it (`external_without_agreement`, close to by construction). Agreed (∃) and robust (∀)
  readings differ (`agreed_not_robust`). "No regress forced" is argued (104.ARG1).
- **Binary case.** On yes/no wills strict S1 above "reject" is JC (`exists_refStrong_bool_iff_jc`).

### 11.2 Outcome space: three readings, incomparability, purpose (105; `Readings`)

- **Readings.** Lenient (`push`), strict (`inner`), grain-respecting (`respecting`, Option-valued).
  Respecting is defined iff strict = lenient (surjective grain; `respects_iff_inner_eq_push`); where
  defined its verdict is the fine verdict, otherwise "incomparable"
  (`respecting_fine_or_incomparable`). Strict agreement implies lenient (surjective). All three
  coincide iff the wills respect the grain (`readings_coincide_iff`, surjective, ≥ 1 party). One frame
  can give agree, disagree and incomparable (`three_readings_diverge`).
- **Claims.** `Claim` records space, grain, will and reading; neither reading nor grain can be dropped.
- **Incomparability.** Under a reading; under every admissible reading; insufficient knowledge
  (`ComparabilityUndetermined`). (b) ⇒ (a) for a non-empty admissible set [immediate]; (c) is
  independent of both (`undetermined_independent`, using 100's single-reading models).
- **Purpose.** `Adequate q p` (ker q ⊆ ker p). Adequate grains preserve verdicts for p-saturated wills
  (`adequate_preserves_verdict`; [109] surjective grain, at least one party); manufactured concord then merges a purpose-required distinction
  (`manufacture_merges_required`); adequacy is exactly the absence of false lenient agreement relative
  to p (`adequate_iff_no_false_agree`, two-party ⇐). Inadequate without change, and adequate with
  change, both occur (105.CEX5–6).

### 11.3 Commitment: validity, sincerity, the preferred model (106; `ValidityConditions`)

- **Preferred model.** ext, by the user's decision. The core laws hold in every mode (`coreLaws_hold`,
  a repackaging of 101), so nothing in the core selects ext (`core_selects_no_mode` [immediate]); all
  three modes are realisable and pairwise distinct (`modes_realisable`, `modes_differ`).
- **Three conditions.** Understanding, genuineness and sincerity are independent (`ugs_realise` [by
  construction]). The lying borrower: genuine, understood, insincere; bound under ext only
  (`genuine_understood_insincere`).
- **Fact vs assessment.** `fact_vs_knowledge`, `assessment_errs`, `validity_unobservable`; the
  assessment-tracking bond `BoundAssess` is named, not adopted.
- **Intention vs resolve.** `SVar` with `BoundV` recovers the three modes (`boundV_ofMode`); intention
  without resolve and resolve without intention both occur; the two lapse rules give opposite verdicts.
- **Derivation of the validity fields.** Understanding ~~derives from~~ [109] can be read as knowledge
  (`und_derived`, set by construction; adoption UPC); under that reading it is private to the promiser, so ext's bond is not fully public (`und_private`). Capacity as power
  duplicates E (`cap_power_idle`); as ability it needs a minimal `Ability` structure ([110] which is B's choice structure given an outcome map: IE + DP, 109 §A). Coercion is not
  derivable from 34's freedoms (`coerced_with_all_freedoms`, [109] by construction); `CoGround` (baseline plus attribution)
  is an extension ([110] coercion is definable over B given an outcome map, an acceptable set, a refusal cell and a baseline; attribution is then redundant; IE + DP, 109 §A). Genuineness stays free (`gen_free`; 106.ARG1 argues the reduction to intent to
  undertake is circular).

### 11.4 Changing parties (107; `Membership`)

- **Join, leave, absence.** Presence record ([109] a new datum); `JCon S` is JC on the subtype (`jcon_iff_subtype`).
  Leaving never ends agreement among those who remain (`jcon_anti`); joining can end it and leaving
  create it (`join_ends_leave_creates`). 58.THM1 with joiners (`covenant_endures_pop`); if agreement
  ends, someone narrowed or joined (`end_needs_narrowing_or_joining`).
- **Absence, death.** Absence vs leaving is not fixed by the record so far (`absence_vs_leaving_padoa`).
  A bond whose promisee never acts again lasts for ever under ext and sinc (`orphan_bond`).
- **Departure and inheritance.** Personal bonds survive departure; membership duties end
  (`departure_two_ways`). No bond without one's own act from a clean start
  (`no_inheritance_without_act`); joining with assumption binds (`inheritance_needs_assumption`).
- **Split, merge.** Partial injections are exactly the successions with no split and no merge
  (`pInj_iff`); join/leave is the succession inside the identity (`sub_id_eq_stay`; [109] the relation
  records only the stayers, `stay S T = stay (S ∩ T) (S ∩ T)`, so joiners and leavers are read from the
  presence record). Among total heir rules a rule choice exists iff there is a split
  (`split_iff_rule_choice`; [109] with extinction admitted, at every non-empty succession); four rules give different breach verdicts
  (`split_rules`, `breach_needs_rule`); the bijective case is 81 (`breachH_recovers_81`). A merger can
  make one holder's duties jointly impossible (`merge_conflict`).
- **Collectives, roles.** `ship_identity`, `continuity_criteria_differ`, `collective_fission`;
  `role_change`, `bond_role_invariant` [by construction].
- **Limits.** Heir rules are a one-step toy, not linked to 101's multi-step `Bound` (107.OPEN1);
  knowledge and attitude under splits are argued; all models have two or three parties. [110] 109
  proves the attitude half (`split_attitudes_diverge`) and joining/leaving for static knowledge
  (`ck_subgroup`, `ck_join_fails`); see §12.

---

## 12. [110] Stages 109–110: audit repairs, agency, the changing-parties matrix

- **Changing parties needed one minimal foundational correction** (109.REV1): the presence record
  is a new datum (CORE §4.1 row 19), conditional on variable-population targets; no law changes,
  and the fixed population is `Pres t = univ`.
- **Capacity as ability and coercion against B** (109 §A, as corrected by 110.REV1–2). Both are
  *expressible* in B's choice structure, but only given data CORE does not have: a map from
  histories to outcomes and a B moment for the act; for coercion also an acceptable set (a reading of
  W, not formalised), a refusal cell and a baseline. Given those, 106's attribution datum is
  redundant (`coercedB_iff`), and there is no coercion where the other agent's choice makes no
  difference (`not_coercedB_of_no_dm`). The baseline separates the gunman from the non-donor only by
  an argued normative reading (`baseline_free`, by construction). Class: IE + DP over it.
- **Heir rules** (109.THM5, CEX3): with extinction admitted, a choice exists at every non-empty
  succession, merges and bijections included; among total rules only at splits.
- **The 7 × 7 matrix** (109 §B, recounted by 110.REV6): 27 cells cite a Lean theorem with
  case-specific content (four of them by construction in their case-specific part), 17 hold by
  construction, 1 is argued, 4 are open (109.OPEN1–3; 107.OPEN3). Examples: a dead promisee's claim
  persists (`dead_claim_persists`); a dead promiser's bond can be discharged by an outcome, because
  fulfilment is an outcome in 101's model (`dead_promiser_discharged`; 109.OPEN5); common knowledge
  passes to subgroups and can be destroyed by joining (`ck_subgroup`, `ck_join_fails`); a merged
  holder holds both claims while its duties may conflict.
- **Classification** of every open label: consolidation/open-classification.md (213 labels, plus
  SYNTHESIS §8 items; 109.OPEN1–5 in 110).

---

## Appendix A. Discrepancies found between notes and indexes

Found while drafting this document. Items 1–5 and 7–10 were **repaired in the same commit (102.REV1)**;
items 6 and 11 are still open. Item 6 was then repaired after the stage-102 audit (A17).

**Found and repaired in 102.REV1.**
1. DEPENDENCIES §6, Hohfeld row: it read "90.THM1–15", although note 90 has no THM5 or THM6 (91.REV3;
   lean-audit F1). It now reads "90.THM1–4, 90.THM7–15, 90.CEX1–5 (no THM5–6; 91.REV3)".
2. DEPENDENCIES A7: it said degrees cost a common-scale datum without 99.REV1's correction. It now
   carries 99.REV1 (a common scale is needed only for interpersonal comparison, and is not part of
   being a will).
3. DEPENDENCIES P6 row and the §4 row "81.THM1–5": they said persistence is idle for agreement and
   its endurance without 94.REV2's restriction. Both now carry it (whole-group joint consistency in a
   fixed population).
4. DEPENDENCIES §10 ("each backed by separating pairs"; time-dependent notions unformalised; "five
   irreducible roles"): a REV 102 marker now marks §10 superseded by CORE.md and SYNTHESIS.md, records
   that the pairs for P1–P5 hold by construction (94.REV3) and that time is formalised, and lists the
   data made explicit in 96, 97, 100 and 101.
5. DEPENDENCIES header: it said "Last updated: stage 94"; it now says stage 101.
7. 96.THM2 ("58.THM1 is 'agreement abides'"): a REV 102 marker at 96 now reads "joint consistency
   abides" (98.REV1).
8. 95.PHIL2 vs 29.THM3 vs 101.THM7: a REV 102 marker at 101 now states the reconciliation ("no
   commitment primitive" means no new kind of primitive, not no new data).
9. 92.THM1 / 93's T_S summary vs 97: a REV 102 marker at 93 now records that the T_S summary relies on
   the binding rule (`ts_reachable_iff` (⇐) fails when no one may bind themselves;
   `witnesses_need_rule`).
10. 100.THM14 vs 97.THM5 / 59.THM2: a REV 102 marker at 100 now records that THM14 assumes
    well-founded ℕ-time and that on ℤ-time an ungrounded tower of frames is consistent.

Also repaired in 102.REV1 (§8.5): the `will_not_from_evaluation` docstring (lean-audit F5a) and the
`ts_network` docstring (F7, the theorem itself unchanged).

**Still open after 102.REV1.**
6. DEPENDENCIES §1 had no row for the binding rule E / unconferred element (97), the frame (100), the
   validity record (101) or power levels (96), and §2 had no assumption for 97.PHIL2's modelling law.
   **Repaired after the stage-102 audit:** DEPENDENCIES §1 now has these four rows, with their
   evidence kinds, and §2 an entry for the power-exercise law.
11. **Layering by import vs by content.** The root (`AgreementLayers`), the frame (`OutcomeSpace`), the
    binding rule (`BindingNorm`) and the attitude/bond link (`AttitudeBond`) sit in the Lean
    integration layer (layer_check.py) because of their imports, although by 74.ARG1(e) they carry
    foundational content. This repeats 91.ARG1's pattern for `PrimarySense`. **Still open.**
