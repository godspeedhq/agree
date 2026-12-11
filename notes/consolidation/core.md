*Consolidation review report (stage 94), written by an independent agent and kept verbatim as evidence. Repairs and responses are in notes/94-consolidation-review.md.*

# AGREE: the candidate foundational core and its components

*This consolidation was written on 2026-12-11 against branch `research/stages-00-24` at commit e6f1a57 (stage 93). It is analysis only: no repo file was changed.*

**Sources read:**
- notes: DEPENDENCIES, 25, 57 (§1–2), 68, 74 (audit table and ARG1), 77, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92 (statements and verdicts), 93;
- `lean/scripts/layer_check.py`, which I ran; it passes;
- the header and theorem list of every file in `lean/Agree/`;
- the import graph, parsed from the `import Agree.X` lines, and a name-usage scan that records which imported declarations each module actually uses. The scripts are in this folder: `graph.py`, `uses.py`, `comp.py`.

**Notation:**
- **✓L**: a machine-checked theorem, with its Lean name given.
- **argued**: a claim made in prose or a paper proof only.
- **by constr.**: a Lean Padoa pair whose separating datum is a free parameter of the model. It is machine-checked, but it shows only that the parameter is free in that model class.

**Counts:**
- **54 modules, not 55.** `Agree/` has 54 `.lean` files, and `layer_check.py` reports 54. The task brief said 55.
- **754 theorems.** That figure is confirmed: 752 plain `theorem` declarations plus two `@[simp] theorem`s.

---

## 0. Summary of findings

1. **What agreement needs at a single time:** a core of four primitive structures on one material: the tree with indexed choices, information partitions, wills as sets, and evaluations. Branching and the order of moments are one structure in the Lean (`Chains.IsTree`), not two.
   - Plausibility, used for belief, is a fifth structure. It is used in layer 1 but is not listed as a primitive.
   - P5 (propositions) is not a separate structure. It is the material itself (`Set Ω`). The extra structure, a description layer, is optional (85).
   - P7 (objective good) is not a separate kind of structure. Since 92 it is a choice of initial normative state (T_N(obl)), or a supplied standard g (T_N(good)).
2. **Layer 0 is both too large and too small.**
   - *Too large.* `Kernel` and `Gluing` add no primitive; they are derived mathematics. `Tree` is a special case of `Chains`, given `Live` (77, `TreeBridge.path_bijective`). `Profiles` and `Knowledge` mix a primitive with derived theorems.
   - *Too small.* Time as a clock for changing attitudes (P1b as it is actually used) is not in layer 0. It is introduced separately, as a `ℕ` index, in at least seven layer-2/3 modules, and none of them is bridged to the moment order of `Chains`.
   - Commitment (the reflexive law of a will) is proved non-definable (`Restraint.commitment_not_definable` ✓L) but lives in layer 2.
3. **For the investigation's own targets** (covenant, breach, obligation, joint will), the theory needs many more independent data than "a small set of primitives" (93.ARG2) suggests. Each is separated by a ✓L Padoa pair, though most are by construction:
   - a clock for attitudes, and commitment;
   - persistence;
   - a normative state (bonds with source and direction; powers; entrenchment);
   - addressee and direction, and a collective bearer;
   - act-type identification;
   - awareness, a description layer and mechanisms;
   - adopted protocols;
   - the acceptance flag.

   The core is small only for agreement at a time.
4. **Of the 25.THM1 independence rows, only the will/evaluation rows are ✓L as Padoa pairs.**
   - P2 (choice) is ✓L indirectly, through 81.THM5.
   - P1b (time) has ✓L witnesses, but not in Padoa form.
   - P1a (branching) and P3 (information) are argued only, though trivially true.
   - P6, P4ˢ, P7, act types, direction, awareness and the description layer all have ✓L pairs.
5. **The import graph confirms the separability of most components**, with three qualifications:
   - **Two cycles at the component level:**
     - normative ↔ collective: `Powers → JointWill/UnityLink`, `UnityLink → Obligation`;
     - wills ↔ normative: `WillShape → Normative`, `Directed → WillShape`.

     Both come from modules that mix components (`Powers` §7–9, `WillShape` §2). They are not genuine dependencies.
   - **Three imports are unused:** `Belief → Common`, `Directed → WillShape`, `Persistence → Primitives`.
   - **22 of the 54 modules import nothing from `Agree`.** They are separable only because they re-declare what they need. Several of those re-declarations are unbridged duplicates.
6. **The normative component has three unbridged representations:**
   - `Obligation.NormModel`;
   - `Hohfeld.Bond`/`Frame`;
   - `Powers.St`/`Bond`.

   Within them, T_S is defined three non-equivalent ways, and `Powers.Bond.owedTo` cannot express a vow. 89.OPEN1 is also ambiguous between accepting a *decision* (the fork in 92) and accepting a *procedure* (stipulated in 89 and 92). See §7.

---

## 1. The smallest currently justified collection of structures

### 1.1 The core for agreement at a time: universal (U)

| # | Structure | Lean carrier | Primitive IDs | Independence evidence | Status |
|---|---|---|---|---|---|
| S1 | **Tree of moments**: a partial order with no backward branching and a common root; histories are maximal chains. This carries both branching and the order of time. | `Chains.IsTree`, `Chains.IsHistory`; special case `Tree.DTree` | P1a + P1b (order) | Branching: 25.THM1 row "keep linear time" (**argued**). Order of moments: 25.THM1 row "single moment" (**argued**); see S6 for the ✓L witnesses. | Necessity **argued** (trivial: without branching there is no modality) |
| S2 | **Indexed choice structure**: for each agent i and moment m, a map from histories to cells (NC); the index set gives plurality | `Chains.NC`, `Chains.IA`; `Tree.Moment.ch`, `Tree.nc_iff_factors` | P2, plus the plurality half of P6 (81.ARG1) | ✓L: `Persistence.plurality_underdetermined`, `guarantee_depends_on_description`, `ia_depends_on_count` (81.THM5): the same tree with different choice indexings gives different guarantees and different IA. 25.THM1's "the branch is i's or nature's" is **argued**; `Tree.natureRescue_viable_not_iaAll` (32.CEX1 ✓L) is related. | ✓L (model) |
| S3 | **Information**: partitions π : Ω → C | `Knowledge.Knows` | P3 | 25.THM1 row (**argued**). No Lean theorem isolates P3 in Padoa form. Information is a free parameter in every model that uses it (for example `Normative.obligation_unknown`, `Common.nonnested_no_ck`), so independence holds by construction. 25.THM3(d), "wills are not knowledge, because of factivity", is **argued**; `Knowledge.knows_true` is the ✓L half. | **argued** (trivial) |
| S4 | **Wills as sets** over outcomes, in profiles | `Profiles.Profile`, `Profiles.agreementSet` | P4a | ✓L `Primitives.will_not_from_evaluation` (25.THM1 / 20) | ✓L |
| S5 | **Evaluations** as preorders, equivalently chains of threshold sets | `Primitives` (`u : X → α`, `le_iff_thresholds`) | P4b | ✓L `Primitives.evaluation_not_from_will`; `restraint_not_threshold` (20.THM1) | ✓L |

**The material.** S3–S5 are all subsets of, or chains of subsets of, one space (25.THM3). 82 recasts the difference of role as update laws: ✓L `WillShape.law_padoa`, same static profile and different law.

**The operation.**
- **Overlap** (`agreementSet` non-empty) is the root sense under *uniform encodings* (84.THM1 ✓L): `PrimarySense.sameness_iff_overlap_singleton`, `coincidence_iff_overlap`, `fit_iff_overlap_restrict`.
- The converse fails (✓L): `overlap_not_from_sameness`, `overlap_not_from_fit`.
- This is a theorem about generation by overlap, not a further primitive.

**A structure not listed as a primitive.**
- **S3′ plausibility** (`Belief`'s `pl : Set Ω`; `Trust`'s plausibility ranking of kinds). Belief (KD45) is not definable from partitions, since partitions are factive and belief is not.
- DEPENDENCIES §3 mentions it only parenthetically ("P3 (and plausibility for belief)").
- `Belief` sits in layer 1, even though it adds `pl`. By 74.ARG1(e) it belongs in layer 2, or P3 should be restated as "information + plausibility".
- No Padoa pair separates plausibility from partitions in Lean (**argued**; trivial).

### 1.2 Structures needed beyond a single time: conditional (C) or optional (O)

Each row is needed for some target the log pursues, and each is separated by a Padoa pair. The column "by constr." flags pairs that separate a free parameter.

| # | Structure | Needed for | Lean carrier | Independence (Padoa or other) | ✓L? | by constr.? |
|---|---|---|---|---|---|---|
| S6 | **A clock for attitudes**: will trajectories `L i t` over ℕ | commitment, breach, restoration, endurance | `Commitment` (ℕ-indexed `Finset`s) | No Padoa theorem. ✓L witnesses: `Commitment.strangers_model` (agreement now, disagreement later, no commitment); `restored_but_record_broken` (same current agreement, different record); `covenant_without_act`. | ✓L witnesses | partly |
| S7 | **Commitment**: the reflexive law of a will (non-narrowing) | restraint, covenant, breach | `Commitment.NonNarrowing`; `Restraint` | `Restraint.commitment_not_definable` (29.THM3); `UnityLink.covenant_not_from_acts` (86.CEX3); `Persistence.kept_not_definable_from_slices` | ✓L | 86.CEX3 yes |
| S8 | **Persistence**: cross-time identification of holders | attribution (breach, keeping, records); **idle** for agreement | `Persistence.Relabel` | `kept_not_definable_from_slices`, `nonNarrowing_not_persistence_free` (81.CEX1); `disclosure_breaks_criteria` (83.REV1; replaces the flawed 81.CEX2 `criteria_admit_both_breach_differs`); `twins_not_separated` (81.THM2). Idleness: `agr_relabel`, `covenant_endures_some_identification` (81.THM1). Entitlement and records: **argued** (83.REV2). | ✓L | CEX1 yes; the disclosure pair is substantive (two holders, two times) |
| S9 | **Shared/joint will W** (P4ˢ) | breach vs error (22.THM4, **argued**, "proof by inspection"); linking covenants | `JointWill` (`Mixed`, `Wof`); `Powers.Wsel` | `PrimarySense.shared_padoa` (84.CEX4: role wills do not fix W); `UnityLink.padoa_link_breach` (86.CEX1, by constr.); `JointWill.hysteresis_padoa` (88.CEX2); `Powers.wsel_irreducible` (92.THM8) | ✓L | 86.CEX1 yes; 92.THM8 nearly |
| S10 | **Normative state**: bonds (bearer, owedTo, source, content), powers, entrenchment | obligation, entitlement, binding, exit | `Powers.St`; `Hohfeld.Bond`/`Frame`; `Obligation.NormModel` | Powers: `tn_padoa` (92.CEX1), `tn_natural_power` (92.CEX2), `exit_padoa` (92.CEX3), `acceptance_padoa` (92.CEX4). Bonds: `Hohfeld.laws_iff_frame` (90.THM2, substance), `collective_padoa` (90.CEX2). | ✓L | CEX1 by constr. |
| S10a | **Source tag** (self / proc / indep): the T_S / T_N fork | whether a duty is chosen | `Powers.Src`, `Hohfeld.Source`, `Obligation.NormModel.indep` | `Obligation.indep_not_determined` (67.THM2, by constr.); `Powers.tn_padoa`; `Collective.tn_binds_without_act` (89.CEX5) | ✓L | yes |
| S10b | **Direction**: the addressee under T_S, or a direction datum under T_N | "owed to" | `Directed.DirModel.addr`, `.dirN`; `Hohfeld.Bond.owedTo` | `Directed.ts_direction_padoa`, `tn_direction_padoa`, `no_benefit_rule_ts`/`_tn` (87.CEX2–3) | ✓L | yes |
| S10c | **Collective bearer** | claims with no individual obligor | `Hohfeld.Frame` over sets of agents | `Hohfeld.collective_padoa` (90.CEX2) | ✓L | model |
| S11 | **Act-type identification across agents** | type-sameness only; idle for agreement | `Directed` §A | `Directed.identification_padoa` (87.CEX1). Idle for agreement: `overlap_invariant`, `fit_invariant` (87.THM2). | ✓L | yes |
| S12 | **Adopted protocol or convention** | individual attribution in collective covenants | `Collective` | `Collective.culprit_padoa` (89.CEX1), `comm_culprit_padoa` (89.CEX4) | ✓L | model |
| S13 | **Awareness set**: an update law, not static material | reconceiving | `Reconceive` | `aware_vs_excluded` (85.CEX2), `unsurprised_switch_not_learning` (85.THM3) | ✓L | CEX2 yes |
| S14 | **Description layer** (D, int, acc) | agreement-*that* on necessary matters only | `Reconceive` | `hyper_padoa` (85.CEX3); `agrThat_intensional`, `overlap_intensional` (85.THM5, immediate) | ✓L | yes |
| S15 | **Mechanism or generator**: structural surgery | difference-making among necessarily linked wills | `Intervene` | `padoa_mechanisms` (80.CEX4) | ✓L | model |
| S16 | **Entity profiles and provenance** | knowledge of persons | `Persons` | `provenance_not_definable` (69) | ✓L | model |
| S17 | **Standard g**: T_N(good) | love as aiming at the good beyond the will | `UnityLink` §B | `good_not_from_will` (86.CEX5); `ReductiveTN.determinate_standard_not_neutral` (75.THM1: no neutral reduction) | ✓L | CEX5 yes |
| S18 | **Probability, discount, rounds** | p-belief, reputation | `PBelief`, `Trust`, `Reputation` | none (these are model parameters) | — | — |

### 1.3 Primitives whose necessity is only argued

| Primitive | What is argued | What would make it ✓L |
|---|---|---|
| **P1a branching** | the 25.THM1 row: linear time loses modality | a Padoa pair between a one-history model and a two-history model, differing on `Tree.necessary_iff_noninterfering`-type necessity (trivial to build) |
| **P1b time** as a separate primitive | the 25.THM1 row; DEPENDENCIES §1 | ✓L witnesses exist in `Commitment`, but not in Padoa form. More importantly, in the Lean, time is either the order inside S1 or a ℕ-clock S6, and the two are never identified (§1.4). |
| **P3 information** | the 25.THM1 row; trivial by construction | a Padoa pair holding tree, choices and wills fixed and varying π, differing on `Common.CK` or on J4 |
| **P4ˢ, in the breach/error role** | 22.THM4, "proof by inspection" (24.REV7) | the ✓L pairs cover other roles of W (84.CEX4, 86.CEX1, 88.CEX2), not 22.THM4 itself |
| **P5** as a primitive | 25.THM1 row 8 | not needed: P5 is the material. Only the description layer (S14) is extra, and that is ✓L. |
| **P6 for entitlement and records** | 81.PHIL1, 83.REV2 | breach and keeping are ✓L; entitlement and records are argued |
| **Covenant needs only T_S** | 86 verdict; 86.THM4 was a tautology (91.REV9) | — |
| **"Unity does not need T_N"** | 89, conditional on 89.OPEN1 (91.REV6) | see §5.5: the Lean fork covers a different act |

### 1.4 Layer-0 structures that are derivable, and structures missing from layer 0

| Module (layer 0) | What it adds | Verdict |
|---|---|---|
| `Kernel` | kernel inclusion and factorisation (01.THM1), co-determination (01.THM2) | **Derived or infrastructure.** Pure mathematics, plus a derived notion (co-determination). Adds no primitive. Imported by `Knowledge` and `Tree` for `KerLe` only. |
| `Knowledge` | `Knows` (P3), plus 27.THM1–7 | **Mixed.** The primitive is one line; the rest is derived (layer-1 content). |
| `Profiles` | `Profile`, `agreementSet` (P4a), plus rules, difference-makers, 09.THM3, 10.THM2/4, 17.THM1 | **Mixed.** P4a plus the derived aggregation component (§2, component A). |
| `Gluing` | cylinder relations over sub-groups; 28.THM1–5; `hollow_simplex` | **Derivable.** Wills (P4a or P4ˢ) over a product outcome space `N → X`. DEPENDENCIES itself says "P4ˢ (or any relations)". By 74.ARG1(e) it belongs in layer 1. |
| `Tree` | inductive finite-depth trees, `Moment` | **Special case of `Chains`**, given `Live` (77): `TreeBridge.isTree`, `path_bijective`, `nc`, `iaAll_iff`, `realises_iff`, `allRealisable_iff`. `Live` cannot be dropped (`TreeBridge.dead_end`, 77.CEX1). **Not transported:** robust realisation (38.THM1, `Tree.allRobust_iff_iaAll`), but-for source (`butFor_defined`), group agency (`group_exceeds_members`), 15.THM1–2 (83.REV12). Tree therefore keeps independent content, but no independent primitive. |
| `Primitives` | P4b; the Padoa method | **Foundational** (P4b) plus method. Three importers (`Persistence`, `Persons`, `Indwelling`) use only the method, and `Persistence` uses nothing from it. |
| `Chains` | P1a/S1 and P2/S2 in general form | **Foundational.** The genuine carrier of S1–S2. |

**Duplicates of S1 outside layer 0, not bridged** (68.OPEN1 is still open):
- `Limits` (layer 1) redefines `Undivided` and `NC` on partial orders, without importing `Chains`.
- `Infinite` (layer 1) redefines `IA` on ω-histories, with its own successor structure.

By 74.ARG1(e), each re-introduces P1a in another form. `Chains` contains `limit_split` and `two_limits`, but not `Limits.nc_inseparable` (62.THM1) or `Limits.busy_chooser` (62.CEX2).

**Missing from layer 0: the clock for attitudes (S6).** Time appears as a separate index in each of these:
- `Commitment` (`ι → ℕ → Finset α`);
- `Persistence` (ℕ, with relabelling per time);
- `JointWill` (`ι → ℕ → Set X`);
- `Powers` (`run : ℕ → St`);
- `Hohfeld` (`Timed`);
- `Trust` and `Reputation` (rounds);
- `Unformed` (ℤ).

None of these is bridged to the moment order of `Chains`. 58.THM6–8 (`Commitment.realises_iff_faithful`, `keepable_iff_allRealisable`, `robustlyKeepable_iff_iaAll`) relate commitments to *strategies* in `DTree`. They do not relate will trajectories to positions along tree histories: "wills over histories" is still open (58.OPEN1). DEPENDENCIES §10 says time-dependent notions on moments are unformalised, and that is still true.

**Consequence.** "P1a/P1b" is, in practice, two unconnected structures:
- the order of moments in the tree;
- a linear clock indexing attitudes.

The core statement should say so, or a bridge should be built.

---

## 2. Decomposition into components

### 2.1 Assignment of modules to components

| Component | Modules (layer) |
|---|---|
| **K** substrate | `Kernel` (0) |
| **B** choice and branching | `Chains` (0), `Tree` (0), `TreeBridge` (4), `Escape` (1), `Limits` (1), `Infinite` (1, part B), `Outcome` (1), `Source` (3), `Freedoms` (3) |
| **I** information and knowledge | `Knowledge` (0), `Common` (1), `Belief` (1), `Messenger` (3), `PBelief` (3), `Witness` (3), `Persons` (2) |
| **W** wills and overlap (with evaluation) | `Profiles` (0, agreement-set part), `Primitives` (0), `Gluing` (0), `Cyclic` (1), `Embedding` (1), `Infinite` (1, part A), `Boundaries` (1), `Identity` (1), `Restraint` (2), `WillShape` (2), `PrimarySense` (2), `Senses` (3), `Levels` (3), `Perfections` (3) |
| **A** aggregation, neutrality and difference-making | `Profiles` (0, rules part), `Roles` (1), `NeutralRules` (1), `Deference` (1), `Intervene` (2), `Direction` (3) |
| **T** time and commitment | `Commitment` (2), `Unformed` (3) |
| **P** persistence and attribution | `Persistence` (2) |
| **N** normative bonds (T_S/T_N, Hohfeld, powers) | `Normative` (2, network part), `Obligation` (2), `Threshold` (2), `ObligationFamilies` (2), `Directed` (2), `Hohfeld` (2), `Powers` (2, §1–6), `ReductiveTN` (2) |
| **J** collective and joint will | `UnityLink` (2), `JointWill` (2), `Collective` (2), `Indwelling` (2), `Powers` (2, §7–9) |
| **R** trust and reputation | `Normative` (2, trust part, 60), `Trust` (2), `Reputation` (2), `Reconceive` (2) |
| **X** integration | `Bridges` (4), `TreeBridge` (4) |

### 2.2 Import edges between components

These are all 21 cross-component edges, from `comp.py`. A usage figure is the number of declarations from the imported module that are actually used.

| From → To | Edges (usage) | Genuine dependency? |
|---|---|---|
| B → K | `Tree→Kernel` (KerLe, factorisation) | yes, infrastructure |
| I → K | `Knowledge→Kernel` (KerLe) | yes, infrastructure |
| I → W | `Persons→Primitives` (Padoa lemma only) | **method only** |
| A → W | `Roles/Deference/NeutralRules→Profiles` | yes: A is built on S4 |
| T → B | `Commitment→Tree` (9 names) | yes, but only for 58.THM6–8. 58.THM1–5 need no tree. |
| P → T | `Persistence→Commitment` (Agr, NonNarrowing, covenant_endures, end_needs_narrowing) | yes |
| P → W | `Persistence→Primitives` (**0 names used**) | **spurious import** |
| N → W | `ObligationFamilies→Profiles,Gluing`; `ReductiveTN→Profiles`; `Directed→WillShape` (**0 used**) | first two genuine (a reinterpretation); third spurious |
| N → A | `ReductiveTN→Roles` (NeutralSet) | yes: 75 is a neutrality theorem |
| W → N | `WillShape→Normative` (NetConsistent, bindStep, forced_performers) | **bridge content** (82.THM2: 66's consistent states = an agreement set). This makes W depend on N. |
| J → N | `UnityLink→Obligation` (NormModel, Satisfies, Valid, valid_ts) | yes: T_S/T_N for unity and love |
| J → T | `UnityLink→Commitment` (NonNarrowing, keepPoint, openWill) | yes |
| J → P | `JointWill→Persistence` (Relabel) | yes: 88.THM7 `departure_needs_identity` |
| J → K, J → W | `Indwelling→Kernel` (KerLe), `→Primitives` (Padoa lemma) | infrastructure or method |
| N → J | `Powers→JointWill,UnityLink` | **bridge-only.** Powers re-declares `ov`, `Wof` and `IsRect`, and proves them equal (`ov_eq_jointWill`, `wof_eq_jointWill`, `isRect_iff_unityLink`). |
| X → I, N, T, W | `Bridges→…` | integration |

**Reading the table.**
1. **At component level the graph is acyclic except for two cycles, N ↔ J and W ↔ N.** Both come from modules that mix components:
   - `Powers` puts normative powers (§1–6) and joint-will selection (§7–9) in one file;
   - `WillShape` §2 is an N-to-W bridge placed inside W.

   Splitting `Powers` at §7 and moving `WillShape` §2 into `Bridges` would leave this order:

   ```
   K → {B, I, W};  B → T → P;  W → A;  W, A → N;  T, P, N → J;  R stands alone
   ```

   No genuine cycle exists.
2. **Three imports are unused:** `Belief→Common`, `Directed→WillShape`, `Persistence→Primitives`. They inflate the apparent coupling.
   - `Belief` generalises 33.THM1 to monotone operators (`cg_of_transparent`), but never proves that its `Cg` with `op = K` equals `Common.CK`. That bridge is missing.
3. **22 modules import nothing from `Agree`:**
   - `Chains`, `Gluing`, `Primitives`, `Profiles`, `Kernel`;
   - `Normative`, `Trust`, `Threshold`, `Reputation`, `Reconceive`;
   - `Limits`, `Infinite`, `Outcome`, `Restraint`;
   - and every layer-3 module except `Messenger` and `Witness`.

   Their independence is partly bought by **re-declaration**, as these examples show.

   | Re-declaration | Bridge |
   |---|---|
   | `Normative.Knows` | ✓ `Bridges.normative_knows_eq` |
   | `Commitment.Agr` | ✓ `commitment_agr_eq` |
   | `Threshold` steps | ✓ `threshold_conj_eq_bindStep` |
   | `Powers.ov/Wof/IsRect` | ✓ (bridged in `Powers` §9) |
   | `Reconceive.Fits` vs `Trust.Fits` | **none** |
   | `Limits.NC` vs `Chains.NC` | **none** |
   | `Infinite.IA` | **none** |
   | `JointWill.ov` vs `agreementSet` | **none** (trivial) |
   | `Senses`/`Levels`/`Perfections` agreement | **none** (68.OPEN1) |
   | `Powers.Bond` vs `Hohfeld.Bond` | **none** (§5.6) |

### 2.3 Components in detail

#### B: choice and branching
- **Responsibility:** possible courses of events, who chooses what and when, and whether choices are independent.
- **Assumes:** S1 and S2; A2 (NC); A12 (discrete or well-ordered histories) where strategies are used; dependent choice and Zorn for the infinite cases.
- **Guarantees (✓L):**
  - **14.THM1:** IA ⇔ product at a moment (`Tree.ia_iff`).
  - **14.THM2:** IA everywhere ⇒ every profile is realisable (`Tree.allRealisable_of_iaAll`).
  - **32.THM1–2:** realisable ⇔ viable ⇔ IA, without nature (`viable_iff_allRealisable`, `viable_iff_iaAll_of_noNature`).
  - **32.CEX1:** a counterexample with nature (`natureRescue_viable_not_iaAll`).
  - **38.THM1:** robust realisation (`allRobust_iff_iaAll`).
  - **14.THM4–6:** `butFor_defined`, `no_guarantee_against`, `group_exceeds_members`.
  - **15.THM1–2:** `necessary_codetermination`, `necessary_iff_noninterfering`.
  - **71:** the maximal-chain characterisation (`Chains.characterisation`, `thm3`, `noBusy_iff`).
  - **78.THM3:** robust ⇔ IA ∧ escapability (`Escape.robust_iff`).
  - **50.THM2:** `Infinite.realised_of_ia`, `ia_of_realised`.
  - **62.THM1, 62.CEX2:** `Limits.nc_inseparable`, `busy_chooser`.
  - **37.THM1–2:** `Outcome.sel_exec`, `fac_exec`, `exec_iff_of_fits`.
- **Depends on:** K only.
- **Composition:** `TreeBridge` composes `Tree` into `Chains` cleanly under the extra hypothesis `Live` (77.CEX1 shows it is needed; `live_of_wellFormed_iaAll` shows it is automatic under IA). The bridge covers NC, IA, realisation and 14.THM2, but not 38, but-for source or group agency. `Limits` and `Infinite` do not compose with `Chains`: no bridge exists.

#### I: information and knowledge
- **Responsibility:** what each party can tell apart, and therefore knowledge, common knowledge, belief, testimony and sufficiency.
- **Assumes:** S3; A6 (S5) for `Knows`; S3′ (plausibility) for `Belief`; probability for `PBelief`.
- **Guarantees (✓L):**
  - **27.THM1:** `Knowledge.sufficient_iff`.
  - **27.THM6:** `testimony_needs_trust`.
  - **33.THM1–2:** `Common.transparent_iff_ck`, `largest_transparent`.
  - **33.THM3–4:** `interdependent_gives_ck`, `interdependent_coincide`.
  - **36.THM1:** `graph_strongly_connected_ck`.
  - **39.THM2:** `coarsest_knowledge_common`.
  - **43.THM1:** `nonnested_no_ck` with `Witness`.
  - **35.THM0–3:** `Belief.cg_of_transparent`, `interdependentB_common`, `interdependentB_not_coincide`.
  - **46:** `Messenger`.
  - **49:** `PBelief`, with the p ≤ (1−ε)/(2−ε) threshold.
  - **69:** `Persons.knows_dispositions_iff`, `what_who_independent`, `provenance_not_definable`.
- **Depends on:** K only. W enters only inside models, as wills that are conditioned on knowledge and declared locally.
- **Composition:** I is the most self-contained component.
  - `Normative.Knows` is bridged (`Bridges.normative_knows_eq`), and 60.THM1 is transported (`no_knowledge_of_free_choice_core`).
  - `Belief`'s operator-generic CK is not bridged back to `Common.CK`.

#### W: wills, overlap and evaluation
- **Responsibility:** what each party accepts, what it prefers, and when acceptances overlap, locally and globally.
- **Assumes:** S4 and S5; A7 (wills are sets); A8 (finite gluing, or dependent choice); BFMY, imported, for 41's (⇐) direction.
- **Guarantees (✓L):**
  - **01.THM2:** `Kernel.each_carries_whole_iff`.
  - **11.COR1:** `Gluing.hollow_simplex`.
  - **28.THM1–2, 28.THM5:** `extends_of_consistent`, `triangle_no_joint`, `safe_iff_product`.
  - **41/47/61:** `Cyclic.clique_no_joint`, `cycle_no_joint`; `Embedding.embedding`.
  - **50.THM1:** `Infinite.path_glues`.
  - **20.THM1, 20.THM4:** `Primitives.restraint_not_threshold`, `le_iff_thresholds`.
  - **29.THM2–3:** `Restraint`.
  - **82.THM1:** `WillShape.agreeAt_iff_graph`.
  - **82.THM4:** the Cantor limit, `no_space_records_all_wills`.
  - **84.THM0–1:** `PrimarySense`.
  - **23 (corrected):** `Identity.aligned_of_swap_fixed`, with the counterexample `symmetric_but_disjoint`.
  - **Boundaries:** `Boundaries.agreementSet_no_parties`.
- **Depends on:** K (co-determination). Its dependence on N is a misplaced bridge (§2.2).
- **Composition:** W is the hub. `Commitment.Agr` composes with `agreementSet` through `commitment_agr_eq`, and 66's networks through `WillShape.consistent_iff_mem_agreementSet` (82.THM2). `ObligationFamilies.jointly_iff_agreement` (72.THM1) shows that obligations reuse W's gluing theory unchanged. `Senses`, `Levels` and `Perfections` do not compose: they have their own agreement notions and no bridge.

#### A: aggregation, neutrality and difference-making
- **Responsibility:** rules from profiles to outcomes; leaders, deference, authority and tie-breaking; when a neutral rule exists.
- **Assumes:** S4; A4 (finitely many parties) for difference-makers; a domain of rules. **A mechanism datum** (S15) for interventions.
- **Guarantees (✓L):**
  - **09.THM3:** `Profiles.anonymous_differenceMaker`.
  - **17.THM1:** `no_neutral_resolute`.
  - **10.THM4(a):** `leader_cannot_delegate`.
  - **24.REV1:** `eventuallyTrue_noDifferenceMaker`.
  - **26.THM2, 26.THM5:** `Roles.agreementSet_neutral`, `no_discretion_on_singletons`.
  - **39–40, 55:** `Deference.no_total_leader_of_symmetric`, `leader_in_singleton_orbit`.
  - **76.THM3:** `NeutralRules.neutral_exists_iff`.
  - **80:** `Intervene.grand_coalition_iff`, `padoa_mechanisms`.
  - **75:** `ReductiveTN.determinate_standard_not_neutral`.
  - **48:** `Direction`.
- **Depends on:** W.
- **Composition:** A composes cleanly with W, through the shared `Profile` and `agreementSet`. ReductiveTN shows that A's impossibility theorems constrain N (T_N(good)): any reductive standard inherits 17.THM1.

#### T: time and commitment
- **Responsibility:** how wills change over time, non-narrowing commitment, endurance, breach records and restoration.
- **Assumes:** S4, S6 and S7. Not S8: endurance needs only *some* identification (81.THM1). S1–S2 are needed only for 58.THM6–8.
- **Guarantees (✓L):**
  - **58.THM1:** `Commitment.covenant_endures`.
  - **58.THM2:** `end_needs_narrowing`.
  - **58.THM4:** `record_stays_broken`.
  - **07.THM3:** `restored_but_record_broken`.
  - **59.THM2:** `agreement_without_beginning`.
  - **58.THM6–8:** `realises_iff_faithful`, `keepable_iff_allRealisable`, `robustlyKeepable_iff_iaAll`.
  - **58.CEX3:** `conflict_through_world`.
  - **69:** `Unformed.no_first_moment`.
- **Depends on:** W, and B (for THM6–8 only).
- **Composition:** composes with W through `Bridges.covenant_endures_core`. With B, the composition is strategies only; will trajectories along tree histories are not formalised (58.OPEN1).

#### P: persistence and attribution
- **Responsibility:** who at t+1 is who at t, and hence who breached, who kept, whose record it is.
- **Assumes:** S6 and S8.
- **Guarantees (✓L):** 81.THM1–5 and CEX1–2; `disclosure_breaks_criteria`; `core_determines`; `twins_not_separated`; `plurality_underdetermined`.
- **Depends on:** T.
- **Composition:**
  - **Clean** for any notion invariant under `Relabel`: `agr_relabel`, `JointWill.Wof_relabel`, `Hohfeld.claimed_relabel`.
  - **Extra hypothesis needed** (a fixed identification) for breach, keeping, departure (`JointWill.departure_needs_identity`) and orphan claims (`Hohfeld.persistence_after_obligor`).

#### N: normative bonds
- **Responsibility:** obligations, their sources (commitment / procedure / independent), direction, Hohfeld's positions, powers as state-changing acts, exit, and networks of conditional covenants.
- **Assumes:**
  - S7 and S10 (with S10a–c);
  - for networks, the bridge principle "act-as-bound" (74.REV13);
  - compliance and priority bridge principles where named (67, 68.ARG1);
  - a fixed act repertoire, for 92.THM1.
- **Guarantees (✓L):**
  - **60:** `Normative.no_knowledge_of_free_choice`, `obligation_unknown`, `all_combinations`.
  - **65:** `ring_all_or_nothing`, `breach_unravels`.
  - **66:** `determinate_iff`, `forced_performers`.
  - **67:** `Obligation.ts_obligations`, `indep_not_determined`, `dilemma`, `indep_settles`, `determinate_standard_forces`.
  - **70:** `Threshold.determinate_iff`, `conj_collapsible`.
  - **72:** `ObligationFamilies.jointly_iff_agreement`.
  - **87:** `Directed.ts_owed_iff`, `ts_direction_padoa`, `tn_direction_padoa`.
  - **90:** `Hohfeld.correlatives`, `laws_iff_frame`, `owed_iff_bduty`, `override_eq_extinguish_iff`, `revive_vs_extinguish`.
  - **92:** `Powers.ts_traced`, `ts_reachable_iff`, `indep_persists`, `immunity_preserved`, `prospective_exit`, `run_local`.
- **Depends on:** W and A. It uses T only through `UnityLink` and `Persistence`, and B not at all: obligations are sets of histories, with no tree.
- **Composition:**
  - **Bridged:**
    - `Bridges.ts_network`: under T_S, 67.THM5 reduces to 66.THM1;
    - `threshold_conj_eq_bindStep` and `threshold_conj_collapsible_eq`: 70 reduces to 66 in the conjunctive case;
    - `Hohfeld.owed_iff_bduty`: 87's Owed is the bond duty;
    - `Directed.DirModel` extends `Obligation.NormModel`.
  - **Not bridged:**
    - `Powers.St`/`Bond` and `Hohfeld.Bond`;
    - `Powers` T_S and `Obligation.TS`;
    - `Hohfeld.Timed` and `Powers.run`.

    See §5.6.
  - **Conservativity.** N is conservative over W only when it has no bridge principles (68.ARG1, 74.REV9). Results that use compliance, priority or recognition add consequences in W's vocabulary, and each must name its principle.

#### J: collective and joint will
- **Responsibility:** a joint will as its own bearer (F-S) or as an overlap (F-I); linking covenants; collective capability, commitment and culpability; binding by procedures; indwelling, regard and love.
- **Assumes:**
  - S4, S6, S7 and S9; S8 for departure;
  - S10 for legitimacy, under T_S or T_N(obl);
  - S12 (a protocol) for individual attribution;
  - S2 (free choice) plus the power to select, for dynamic linking.
- **Guarantees (✓L):**
  - **86:** `UnityLink.diag_not_rect`, `no_role_commitment_to_link`, `copy_rect_links`, `mismatch_symmetric`, `breach_splits`.
  - **88:** `JointWill.rect_iff_product`, `rect_iff_condFree` (12.THM4 ✓L); `emergent_persists`, `hysteresis_padoa`, `collapse_iff`, `four_way`.
  - **89:** `Collective.diag_collective_not_individual`, `only_pair_commits`, `duties_guarantee`, `comm_attributable`, `prior_binds_dissenter`, `unity_iff_all_accepted`.
  - **92:** `Powers.wsel_irreducible`, `wsel_linking`, `wsel_rect`.
  - **73:** `Indwelling.mutualIn_iff_same_partition`, `will_containment_collapse`, `reflexive_never_discerns`.
- **Depends on:** W, T, P and N.
- **Composition:**
  - **Bridged:** `Powers` §9 (`ov_eq_jointWill`, `wof_eq_jointWill`, `isRect_iff_unityLink`).
  - **F-S and F-I embed into each other only at a time with joint-content wills** (`JointWill.fi_to_mixed`, `fs_to_fi`, 88.THM2). Over time they embed iff the overlap changes only at revisions (`collapse_iff`).
  - The emergent W never links under role wills (91.REV1). Linking enters only through free selection (`Powers.wsel_linking`, 92.CEX5), and only when the overlap leaves room for it.

#### R: trust and reputation
- **Responsibility:** expectation of performance from records; restoring trust; reputational deterrence; reconceiving kinds.
- **Assumes:** S3′ (plausibility over kinds); a record (S6); S8 for whose record it is (**argued**, 81); probability and discounting for `Reputation`; S13 for `Reconceive`.
- **Guarantees (✓L):**
  - **63.THM1–3:** `Trust.restore_needs_fallible_kind`, `breach_decisive_as_perfect`, `record_outweighs_breach`.
  - **70:** `Reputation.self_enforcing_iff` (g ≤ δr/(1−δ)), `endgame`, `unobserved`.
  - **85:** `Reconceive.surprise_driven_is_lex`, `restore_needs_aware_fallible`.
  - **60:** `Normative.all_combinations`, `expectation_needs_knowledge`.
- **Depends on:** nothing from `Agree`. `Trust`, `Reputation` and `Reconceive` import nothing.
- **Composition:** **the weakest.** There are three unbridged copies of the record/kind machinery:
  - 60 (`Normative`);
  - 63 (`Trust.Fits`);
  - 85 (`Reconceive.Fits`, which "repeats 63's definition").

  85.THM4 proves 63.THM1 for Reconceive's copy, not for Trust's. The link between 70 and 63 is **argued** (70 summary, 74.REV10).

---

## 3. Classification of modules: universal / conditional / optional / specialised

The classes are U (universal foundation), C (conditional model, holding under a named fork or hypothesis), O (optional extension), S (specialised model), D (derived; no new structure) and X (integration). The last column marks disagreements with `layer_check.py`.

| Module | Layer (script) | Class | Note on disagreement |
|---|---|---|---|
| Chains | 0 | U | — |
| Tree | 0 | U, but a special case of Chains | Derivable given `Live`. It keeps results not yet transported (38, but-for). Defensible in layer 0 only as the discrete instance. |
| Knowledge | 0 | U + D | Only `Knows` is foundational. |
| Profiles | 0 | U + D (A component) | Only `Profile`/`agreementSet` is foundational; the rule results are derived. |
| Primitives | 0 | U | — |
| Kernel | 0 | D (infrastructure) | **Disagrees:** adds no primitive. |
| Gluing | 0 | D | **Disagrees:** derived (P4a/P4ˢ over products). Belongs in layer 1. |
| Common | 1 | D | — |
| Belief | 1 | O (adds plausibility) | **Disagrees:** adds `pl`. By 74.ARG1(e) this belongs in layer 2, or P3 is restated. |
| Roles, Deference, NeutralRules, Boundaries | 1 | D | — |
| Identity | 1 | C (A5: party-neutral outcomes) | Conditional, not universal (24.REV3). |
| Outcome | 1 | S-like (i has `Fin 3` cells; one moment) | Arguably layer 3. |
| Cyclic, Embedding | 1 | D, but C on an imported BFMY | The (⇐) direction of 41.THM0 is a paper sketch (28.COR1). |
| Infinite | 1 | D (dependent choice); re-formalises P1a | **Disagrees** with 74.ARG1(e): part B re-introduces branching. It has no bridge to `Chains`. |
| Limits | 1 | D; duplicate of the `Chains` order | **Disagrees:** a re-formalisation of P1a, not bridged. Partly superseded by `Chains`. |
| Escape | 1 | D (C: no global NoNature) | — |
| Commitment | 2 | O for agreement; U for covenant (T) | Carries S6 and S7, the first appearance of P1b as a clock. |
| Restraint | 2 | O (S7) | Correct since 74.REV1. |
| Persistence | 2 | O (S8; attribution) | — |
| Normative | 2 | C (T_S) + O | Mixes N (networks) and R (trust). |
| Obligation | 2 | C (the T_S/T_N fork) | — |
| Threshold | 2 | O (act-as-bound) | — |
| ObligationFamilies | 2 | D | **Disagrees:** adds nothing; a reinterpretation of W (72.THM1). |
| ReductiveTN | 2 | D (A theorem, T_N label) | **Disagrees:** its content is a corollary of A (17.THM1, 26.THM2). It sits in layer 2 by import. |
| PrimarySense | 2 | D | **Disagrees**, as 91.ARG1 already concedes. It is in layer 2 only because it imports `WillShape`. |
| WillShape | 2 | D + O (priority, reasons, laws) | Mixed. §2 is a W–N bridge. |
| Intervene | 2 | O (S15, mechanisms) | — |
| Persons | 2 | O (S16) | — |
| Indwelling | 2 | D + S (§1 derived from P3/P4a; §2–4 philosophical models) | Mostly derived. |
| Reconceive | 2 | O (S13, S14) | — |
| Trust | 2 | S/O (plausibility over kinds) | — |
| Reputation | 2 | S (repeated game, δ) | **Disagrees:** a specialised model, by the 68.DEF1 criteria. |
| UnityLink | 2 | C (I1; T_S/T_N) | — |
| Directed | 2 | O (S10b, S11) | — |
| Hohfeld | 2 | C (correlative; override/extinction/void) | — |
| Collective | 2 | C (T_S/T_N(obl); acceptance stipulated) | — |
| JointWill | 2 | C (F-S/F-I) | — |
| Powers | 2 | C (R_0 choice; `ac` flag; free choice) | Mixes N and J (§2.2). |
| Messenger, PBelief, Perfections, Levels, Senses, Direction, Source, Witness, Freedoms, Unformed | 3 | S | Consistent with the script. `Unformed` carries 59.THM-type results on ℤ-time: S. |
| Bridges, TreeBridge | 4 | X | — |

**Classification of components:**

| Component | Class |
|---|---|
| B, I, W | U (their primitives), with D-type theorems |
| A | D over W |
| T | O for agreement; U for covenant |
| P | O (attribution only) |
| N | C (every result is relative to T_S/T_N, correlativity, the readings, and bridge principles) |
| J | C (F-S/F-I, T_S/T_N, the acceptance fork) |
| R | S/O |

**Size of the core, critically.**
- **For agreement at a time, the core is smaller than layer 0.** It consists of S1–S5 (plus S3′ if belief counts as an attitude). Kernel and Gluing are derived, and Tree is an instance of Chains.
- **For the targets the log actually pursues, the core is larger than the notes say.**
  - 93's "small core" lists "a branching tree of possibilities, indexed choices, information and wills as sets". This **omits evaluation** (P4b), which is ✓L-independent and needed for restraint, perfections and preference.
  - 93.ARG2's "a small set of primitives, each shown necessary by an independence result" is accurate only for S1–S5. Even there, P1a, P1b and P3 rest on **argued** rows, not ✓L pairs.
  - Beyond S1–S5, 13 further data (S6–S17) each carry a ✓L pair. Most of those pairs are by construction.

---

## 4. Theorems on each side of each kept fork

### 4.1 T_S vs T_N (and T_N(good) vs T_N(obl))

| Branch | Theorems that hold only there, or that characterise it |
|---|---|
| **T_S** | `Obligation.ts_obligations` (67.THM1, immediate), `valid_ts`; `Bridges.ts_network`; `Directed.ts_owed_iff`, `ts_owed_needs_promise`, `ts_direction_padoa`, `no_benefit_rule_ts` (87); `Hohfeld.toBonds_ts` (90.THM9); `Powers.ts_traced`, `ts_reachable_iff`, `traced_not_indep` (92.THM1–2); `Collective.ts_binding_traces`, `existence_recognition_acceptance` (89.THM10–11); `UnityLink.breach_ts` (86.THM5); `JointWill.legitS_iff` (88.THM9). The whole of 60 (`Normative`) is T_S by construction. |
| **T_N(obl)**: independent obligations | `Obligation.indep_not_determined`, `dilemma`, `indep_settles`, `all_indep_settles` (67.THM2–5); `Directed.tn_direction_padoa`, `no_benefit_rule_tn`; `Powers.indep_persists`, `tn_padoa`; `Powers.tn_natural_power` (unconferred powers, a T_N variant); `Collective.tn_binds_without_act`, `classification_splits` (89.CEX5–6); `UnityLink.breach_splits` (86.CEX4); `JointWill.four_way` (the case legitimate under T_S but not under T_N). |
| **T_N(good)**: a standard g | `UnityLink.good_not_from_will`, `regard_conflict`, `regard_agree` (86); `Obligation.determinate_standard_forces`, `indeterminate_standard` (67.THM6, CEX1); `ReductiveTN.*` (75: a reductive g is not neutral, or is trivial). |
| **Both, relating them** | `Collective.ts_le_tn` (T_S binding ⇒ T_N binding); `UnityLink.tn_network_ts_equivalent` (**tautological**, 91.REV9); `Hohfeld` bonds with `Option` direction under either branch (90.PHIL2). |

### 4.2 F-S vs F-I

| Branch | Theorems |
|---|---|
| **F-I** (W = the overlap) | `JointWill.ident_FI`, `FI_choice`, `fi_special` (always revising), `fi_no_departure`; `PrimarySense.shared_is_overlap_of_copies`. Under F-I, P4ˢ is derivable. |
| **F-S** (W is its own bearer) | `JointWill.emergent_start`, `emergent_persists`, `Wof_local`, `hysteresis_padoa`, `not_function_of_current`, `agency_kept`, `departure_needs_identity`, `breach_without_departure`; `UnityLink.diag_not_rect`, `no_role_commitment_to_link`, `padoa_link_breach`; `Collective.*` §A (collective covenant on `diag`); `Powers.wsel_irreducible`, `wsel_linking` (dynamic linking, 92). |
| **Equivalence conditions** | `fi_to_mixed`, `fs_to_fi` (at a time, joint-content wills); `collapse_iff`, `collapse_can_hold_and_fail`; `wsel_univ`, `wsel_own_will` (selection fixed by will gives `Wof`). |

**Caveat (91.REV1).** The emergent F-S never links under role wills. *Static* linking F-S (`JointWill.Mixed` with W free) and *dynamic* linking via `Wsel` are separate constructions. The second needs free choice and room inside the overlap (92.CEX5 caveat).

### 4.3 Correlative vs non-correlative

Taken from the 90 table and checked against the Lean names.

| Branch | Theorems |
|---|---|
| **Correlative** (Frame / Bond) | `Hohfeld.correlatives`, `opposites`, `liberty_compl_iff`, `laws_iff_frame`, `entitlements_without_duty`, `collective_padoa`, `claimed_relabel`, `persistence_after_obligor`, `conditional_entitlement`, `owed_iff_bduty`, `toBonds_coherent`, `void_correlative`, `dilemma_correlative`, `priority_gap_closed` |
| **Half-correlative** (Owed ⊆ ent) | `ent_dissolves`, `dissolve_needs_sub`, `cex4_dissolves`. The dissolution relies on a **placeholder bearer, possibly an orphan** (91.REV3). |
| **Non-correlative** (free ent) | `Hohfeld.laws_can_fail`; `Directed.ent_further_padoa` (87.CEX4); `Directed.priority_gap` (87.CEX5, which mixes the readings) |
| **Independent of the fork** | `inception_invalid`, `extinguish_le_override`, `override_eq_extinguish_iff`, `single_moment_collapse`, `primary_or_secondary` (by construction; its content claim was weakened, 91.REV2), `fields_distinct` |

### 4.4 Override vs extinction vs void (and dilemma, priority)

| Reading | Theorems |
|---|---|
| **Override** (revives when the obstacle clears) | `Hohfeld.revive_vs_extinguish` (override side), `extinguish_le_override` |
| **Extinction** (does not revive; a secondary duty is triggered) | `revive_vs_extinguish` (extinction side, with `SecInform` at 2), `primary_or_secondary` |
| **Coincide** | `override_eq_extinguish_iff` (iff no obstacle, once present after a valid inception, ever clears); `single_moment_collapse` (at t0) |
| **Void / dilemma / priority** (67's readings) | `Obligation.dilemma`; `Hohfeld.void_correlative`, `dilemma_correlative`, `priority_gap_closed`, `abeyance_gap_is_layer_mismatch`; `WillShape.priority_padoa` (prioritised wills: a related but different notion); `UnityLink.breach_splits` (priority) |
| **Invalid at inception** | `inception_invalid` (same under both readings) |

### 4.5 Acceptance-as-commitment

| Branch | Theorems |
|---|---|
| `ac = true` (accepting a **decision** commits) | `Powers.ac_only_duty`, `acceptance_padoa` (after annulment, still bound by one's own act) |
| `ac = false` | `acceptance_padoa` (the other side), `accDec_idle` (immediate) |
| **Accepting a procedure as a T_S source**, which is **stipulated** rather than forked | `Collective.prior_binds_dissenter`, `scope_matters`, `prior_needs_acceptance`, `unity_iff_all_accepted` (immediate), `authority_binds` (89.THM14–15); `Powers.ts_traced` (the bond from `decide` traces to the bearer's `accept`); `immunity_preserved` |

**Problem.** 89.OPEN1 as written asks about accepting a *decision*, and that is the fork 92.CEX4 keeps. 91.REV6, however, made 89.THM14–15 and "unity without T_N" conditional on accepting a *procedure* being a committing act. In both `Collective`'s `Legit` table and `Powers`' `Traced`, procedure acceptance is a T_S source by definition. The Lean therefore does **not** keep that fork; the theorems in the third row hold only on the stipulated branch. 93's table, which reports "89.OPEN1: a fork, kept (92.CEX4)", conflates the two.

---

## 5. Where unification is not forced

### 5.1 Components that must stay independent, and the result that says so

| Must stay separate | Reason (the independence result) |
|---|---|
| will (W) vs evaluation (W) | ✓L `Primitives.will_not_from_evaluation`, `evaluation_not_from_will`, `restraint_not_threshold` |
| will vs knowledge (W vs I) | factivity: 25.THM3(d) (**argued**; `Knowledge.knows_true` ✓L, with any breach model) |
| knowledge vs belief (within I) | partitions are factive and plausibility beliefs are not; `Belief.interdependentB_not_coincide` (35, ✓L): coincidence fails under belief |
| agreement (W) vs selection/aggregation (A) | ✓L `Profiles.no_neutral_resolute` (17.THM1); `Roles.agreementSet_anonymous`/`neutral` (26.THM2): agreement is anonymous and neutral, while any resolute rule must break neutrality |
| choice structure (B) vs tree alone | ✓L `Persistence.plurality_underdetermined`, `guarantee_depends_on_description`, `ia_depends_on_count` |
| agreement (W) vs commitment (T) | ✓L `Commitment.strangers_model`; `Restraint.commitment_not_definable`; `UnityLink.covenant_not_from_acts` |
| commitment (T) vs persistence (P) | ✓L `kept_not_definable_from_slices`, `disclosure_breaks_criteria`; but `agr_relabel` and `covenant_endures_some_identification` show P is idle for W and for endurance |
| act types vs agreement | ✓L `Directed.overlap_invariant`, `fit_invariant` (idle); `identification_padoa` (independent) |
| individual wills (W) vs joint will (J, F-S) | ✓L `PrimarySense.shared_padoa`, `JointWill.hysteresis_padoa`, `Powers.wsel_irreducible` |
| covenant (J) vs act patterns | ✓L `UnityLink.padoa_link_breach`, `mismatch_symmetric` |
| collective covenant vs individual duties | ✓L `Collective.culprit_padoa`, `failure_without_culpability`, `violation_without_failure` |
| T_S vs T_N (N) | ✓L `Powers.tn_padoa`, `tn_natural_power`; `Obligation.indep_not_determined` |
| direction vs benefit (N) | ✓L `Directed.no_benefit_rule_ts`/`_tn`; `Hohfeld.fields_distinct` |
| individual vs collective obligors | ✓L `Hohfeld.collective_padoa` |
| awareness vs plausibility (R) | ✓L `Reconceive.aware_vs_excluded` |
| possibility content vs description content | ✓L `Reconceive.hyper_padoa`; but `overlap_intensional` shows W never needs it |
| admissible set vs mechanism (A) | ✓L `Intervene.padoa_mechanisms` |
| information vs provenance (I) | ✓L `Persons.provenance_not_definable` |
| static vs update-law roles | ✓L `WillShape.law_padoa` |
| rank, authority, leadership, information | `Direction` (48 ✓L, by construction: free data, 56.NOTE1) |
| reputation (R) vs trust (R) | not shown independent. The link is **argued** (70); they are unbridged, not proved separate. |

### 5.2 What does unify (no further component needed)

| Unification | Result |
|---|---|
| sameness, coincidence, fit and co-determination as overlap, under uniform encoding | 84.THM1 ✓L |
| conditional wills as sets over condition × outcome | 82.THM1 ✓L, `graphOf_iInter` |
| 66's network consistency as an agreement set | 82.THM2 ✓L |
| obligation families as agreement | 72.THM1 ✓L |
| Hohfeld's eight positions from one relation | 90.THM2 ✓L |
| 87's `Owed` as a bond duty | `owed_iff_bduty` ✓L |
| Tree in Chains | 77 ✓L, given `Live` |
| T_S and T_N as one state space with two R_0 | 92.THM2 ✓L |
| F-I as the always-revising F-S | `fi_special` ✓L |
| reconceiving | no new material, only a new law (85.PHIL1) |

### 5.3 Substantive problems found

1. **Time is not one structure.** P1b in Lean is either the order inside `Chains`/`Tree`, or one of seven separate ℕ/ℤ clocks for attitudes and states. None of the clocks is bridged to the tree. The "foundational" P1b has no layer-0 carrier (§1.4).
2. **The layer-0 roster is wrong by the log's own criterion** (74.ARG1(e): a module's layer is set by what it adds).
   - `Kernel` and `Gluing` add no primitive.
   - `Tree` is an instance of `Chains`.
   - In layer 1, `Belief` adds plausibility, and `Limits`/`Infinite` re-introduce P1a.
   - In layer 2, `ObligationFamilies`, `ReductiveTN` and `PrimarySense` are derived.
   - `Reputation` is a specialised model.
3. **Three normative representations are unbridged:** `Obligation.NormModel`; `Hohfeld.Bond`/`Frame`; `Powers.St`/`Bond`.
   - `Powers.Bond.owedTo : ι` is **mandatory**, while `Hohfeld.Bond.owedTo` is an `Option`. Vows (87: "a promise can be made to no one") are therefore not expressible in the model where T_S is characterised (92.THM1–2).
   - T_S is defined in three ways:
     - `Obligation.TS`: indep = ∅;
     - `Hohfeld.toBonds_ts`: all bonds commit-sourced;
     - Powers: reachable from `empty`.

     92.CEX2 (`tn_natural_power`) shows the first is strictly weaker than the third in a dynamic setting, yet results proved under `Obligation.TS` (67, 86, 89, `Bridges.ts_network`) are cited as "T_S" without qualification.
4. **The 89.OPEN1 fork is conflated** (§4.5). The kept fork concerns accepting a decision. Procedure acceptance, on which 89.THM14–15 and "unity without T_N" depend (91.REV6), is stipulated in both `Collective` and `Powers`.
5. **The trust component (R) has three unbridged copies** (60, 63, 85). 85.THM4 is proved for `Reconceive`'s copy of `Fits`, not for `Trust`'s.
6. **The P1a, P1b, P3 and P4ˢ (22.THM4) independence claims have no ✓L Padoa pair.** 93.ARG2's "each shown necessary by an independence result" is ✓L only for P2 (indirectly), P4a, P4b, P6, P7, the description layer, act types and direction. Many of those pairs are by construction.
7. **Bridges are thin.** `Bridges.lean` has 7 theorems, all on the normative side.
   - **Not bridged:**
     - `Belief.Cg` and `Common.CK`;
     - `JointWill.ov` and `agreementSet`;
     - `Limits`/`Infinite` and `Chains`;
     - the agreement notions of `Senses`/`Levels`/`Perfections` (68.OPEN1 is still open, 79: E).
   - `TreeBridge` does not carry 38.THM1, but-for source or group agency.
8. **Unused imports**: `Belief→Common`, `Directed→WillShape`, `Persistence→Primitives`. `Powers→JointWill/UnityLink` is bridge-only. These create the apparent component cycles; the genuine cycles are nil.
9. **The module count is 54.** The brief's "55 modules" is wrong; DEPENDENCIES and the layer script both agree on 54.

### 5.4 Recommended core statement, if one is wanted

- **Core for agreement:** S1 (`Chains` tree), S2 (indexed choices), S3 (partitions), S4 (set-wills), S5 (evaluations), on one material. Status:
  - ✓L independence for S2, S4 and S5;
  - **argued** for S1 and S3;
  - plus plausibility S3′ if belief is an attitude of the core.
- **Over time:** add S6 (a clock for attitudes; **not yet unified with S1**) and S7 (commitment).
- **For attribution:** add S8.
- **For obligation:** add S10 with the R_0 fork, plus S10b (direction).
- **For joint will:** add S9 under F-S, or nothing under F-I.
- **Everything else (S11–S18) is optional**, each with a ✓L separating pair that is mostly by construction.
