# Dependency map

*Maintained alongside the stages. Last updated: stage 110 (2026-12-12; verification audit of 109 and release 1.0.0; stage 109: audit of 108 and repairs; earlier stage 107, bounded investigations 104–107 after the user's decisions on release 0.1.0); earlier: stage 102, after the adversarial audit (consolidation/audit-102.md); open questions classified in 79, 93, reopened in 94. This map records the current
state. It does not declare a stable core.*

This map shows what the investigation assumes, what it defines, what it has proved, what it imports from
established mathematics, what is machine-checked, and what remains conjectural or open. It also shows
which results rest on which foundations.

---

## 1. Primitive structures

All the attitudes are carried on **one material**: sets of histories or outcomes, and chains of such
sets (25.THM3). They are distinguished by their **roles**: the laws each obeys.

| ID | Structure | Why needed (separating pair) | Status |
|---|---|---|---|
| P1a | **branching**: a tree of moments and histories (14.DEF1) | modal distinctions, freedom in act, necessity of agreement (25.THM1) | basic; fixed per model. Reconceiving is an awareness-growth law over it, not a new primitive (85) |
| P1b | **time**: the order of moments | commitment, breach, restoration, persistence | basic |
| P2 | **choice**: each agent's partition of histories at a moment (NC), with **act types** (or, equivalently, labelled actions, 25.THM4) | agency, execution, responsibility, difference-making by acts | basic |
| P3 | **information** πᵢ (indistinguishability ~ᵢ) | knowledge, testimony, epistemic possibility, J4 | basic |
| P4a | **will**: the admissibility role. First-order, and reflexive (commitment) | admissibility, restraint (20, 29.THM3) | basic |
| P4b | **evaluation**: the preference role (a chain of sets) | preference, cost of restraint | basic |
| P4ˢ | **shared wills** W_S | the breach/error classification (22.THM4) | **interpretation-dependent**: needed under I3–I6 with T-DW; absent under I1–I2 [102: since 87–88 the fork is named F-S / F-I; 22 calls I6 "F-S proper", but no theorem bridges the I1–I6 vocabulary to F-S/F-I (audit-102 A14)] |
| P5 | **propositions** as sets of histories | agreement-that | basic, with a known limit (coarse; 25.THM6). Sufficient for agreement of wills; agreement-that on necessary matters needs an optional description layer (85.PHIL2) |
| P6 | **persistence and plurality** of agents | identity over time; that there are several parties | **assumed** (01.ASM1, 31.ASM1). Since 81: **primitive for attribution** (breach and keeping ✓L in a toy model; entitlement and records argued); after full disclosure not fixed by memory or causal links (83.REV1; toy model, criterion c′); **idle** for agreement at a time and its endurance; derivable only under a uniquely matching criterion. Plurality belongs with P2 (81.ARG1) [REV 94.REV2: "idle for agreement" holds for whole-group joint consistency in a fixed population only] |
| P7 | **objective good** | obligations no commitment generates | only under T_N; a fork (08.OPEN6, 29.OPEN1). Since 67: represented as an **independent-obligation component** (optional, conservative extension); not definable from acts and promises (by construction, 67.THM2, 74.REV2); a reductive T_N could define it; existence not addressed |
| E (97) | **binding rule** E : ℕ → Set ι (who may bind themselves when), or a conferring power, or a bridge `cv`: the **unconferred element** | obligations arising from acts: all of T_S, the act-generated part of T_N (`runR_inert`, `generative_iff`, `witnesses_need_rule`); not T_N's uncreated obligations (`indep_persists_anyRule`) | **explicit law-parameter** (97.DEF1; added at 102 after audit-102). Not derivable from acts and attitudes only by `rule_padoa`, nearly by construction (definitional). "Every grounding ends in one unconferred element" holds within models where every normative change exercises a held power (A13 below), for the routes modelled (`g_inert`, one grounding model; `no_bootstrap` immediate) |
| Frame (100) | **outcome frame** (X, grain q, reading mode), with admissible readings for comparability | every agreement verdict (`grain_matters`, `push_reflects_iff_injective`) | **explicit parameter** (100.DEF1; added at 102). Evidence definitional: the verdict depends on the grain; no result shows the grain undefinable from other data. "Given, not agreed" only on well-founded time (A14 below). Reading mode a fork (100.Q1 open) |
| Validity (101) | **validity record** of acts (capacity, uncoerced, understood, genuine) | which acts bind in `AttitudeBond` (`defect_blocks`); sinc as ext with sincerity as validity (`sinc_eq_ext_fold`) | **new free data** in component C (101.DEF1; added at 102). Evidence: a reduction (`sinc_eq_ext_fold`) and a definitional pair (`defect_vs_insincerity`); no genuine separation. 101.Q4 asks whether it derives from freedom and knowledge |
| Levels (96) | **power levels** (level 0 imposes duties; level n+1 confers level-n powers) | delegation (`dts_grounded`, `delegation_witness`) | **parameter** (96.DEF1; added at 102). No separation evidence: `natural_delegation_ungrounded` shows that groundedness depends on R₀, not that levels are independent |
| Presence (107) | **presence record** Pres : ℕ → Set ι over a fixed universe of possible parties | joining, leaving, absence (`join_ends_leave_creates`, `covenant_endures_pop`) | **new conditional datum** (107.DEF1), added to CORE's primitive list by a minimal necessary foundational correction (109.REV1); agreement over it is the root on a subtype. Whether it is derivable: 107.OPEN6 |
| Succ (107) | **succession relation** between holders at t and t+1, with an **heir rule** at splits | splitting and merging; breach after a split (`breach_needs_rule`, `split_iff_rule_choice`) | **independent extension** (107.DEF3–4); a bijection recovers 81 (`breachH_recovers_81`); join/leave is the partial-injection case inside the identity (`sub_id_eq_stay`; the relation records only stayers, 109.REV13); among total heir rules a choice arises exactly at splits, with extinction at every succession (109.REV5) |
| Ability, CoGround (106) | **ability** to see to the content; **coercion ground** (baseline + attribution to another agent) | reading `cap` as ability (`cap_ability_bound`); coercion (`coerced_with_all_freedoms`) | **independent extensions**, not adopted as primitives (106.THM5b–c); `und` can be read as knowledge, set by construction (106.THM5d–e; 109.REV2); `gen` stays free data (106.THM5g); ability and coercion re-examined against B in 109 (109.REV4) [110.REV1–2: after 109, both are expressible in B given an outcome map (and, for coercion, an acceptable set, a refusal cell and a baseline): IE + DP over them] |

## 2. Primitive assumptions and standing conditions

| ID | Assumption | Where used | Can it be weakened? |
|---|---|---|---|
| A1 | parties given as a plurality, identified by index (01.ASM1, 31.ASM1) | everywhere | open (P6). [102: the population is fixed in every component (P, J, N, C); fission, fusion, entry, exit and successors are not statable (audit-102 A15)] |
| A2 | NC: no choice between undivided histories (14) | the tree | standard in stit |
| A3 | IA as a **condition**, not an assumption (14.REV1) | 15.THM2, 23.THM6 | — |
| A4 | **finitely many parties**, where "difference-maker" is used | 09–10, 26 | no: fails for infinitely many (24.REV1) |
| A5 | **party-neutral outcomes**, where identity gives alignment | 23.THM1 | no: fails otherwise (24.REV3) |
| A6 | knowledge as partitions (S5) | 16, 27 | belief (KD45) available (35); p-belief (49). S5's introspection not argued for |
| A7 | wills are **sets** (no degrees) | 09 onward | WLOG for conditional wills via the graph enrichment (82, bijective); covenants lossy only in agreement-irrelevant ways; priorities and reasons argued; operative condition is a uniform encoding (83.REV6–7); wills about arbitrary wills need a hierarchy (82.OPEN1); bags change 28; at each level a will is a set, and the second level is in use (95.CEX3); degrees are WLOG via graph enrichment at the cost of a common-scale datum (95.CEX2) and of the material will/evaluation distinction (95.THM2) [REV 99.REV1: the common scale is needed only for interpersonal comparison and is not part of being a will; binary wills need no scale] |
| A8 | **finitely many relations**, where gluing is used | 28.COR1 | **weakened**: infinite paths by dependent choice (50.THM1); join trees argued (50.COR1) |
| A9 | the T_S / T_N fork | 08, 29 | kept open |
| A10 | the three "one will" choices JC, JO, DW | 19, 22 | **kept open by instruction**; six interpretations |
| A11 | "ought implies can" | — | **not adopted** (29.ARG1) |
| A12 | **discrete time, finite histories**, where strategies across time are used (32.ASM1) | 14.THM2, 32.THM1–2 | **weakened**: ω-histories (50.THM2); well-ordered histories without limit splits (62.COR1, paper); fails with limit splits (62.CEX1) or busy choosers (62.CEX2) |
| A13 | **every normative change exercises a held power** (97.PHIL2) | 92, 96, 97, 101 (every N result) | a modelling law; its rival (promises bind intrinsically) is **unmodelled**, so this is a fork with one modelled branch (added at 102 after audit-102) |
| A14 | **a frame is given** for every verdict (100) | 100 onward | forced only on well-founded ℕ-time (100.THM14–16, the well-foundedness of ℕ); on ℤ-time a beginningless tower of agreed frames is consistent and is kept as a variation (100 [REV 102]; added at 102) |

## 3. Derived definitions (no new primitive)

| Notion | Built from | Defined in |
|---|---|---|
| agreement senses Agr₀₉, Agr₂₃, Agr_J, Agr_that, Agr_test, GE, GK | P4a; with P3 and P2 for Agr_J; P5 for Agr_that; P3 for Agr_test | 09, 23, 16, 27, 28; named in 31.REV2 |
| difference-maker; will-determination (leader) | P4a, rules over profiles, A4 | 09.DEF3, 26.REV1 |
| act-determination (selection), facilitation, coordination device | P2, P4a | 26.DEF1 |
| authority (scoped, conditional, temporary) | P4a (commitment), P1b | 10.DEF1, 26.REV2 |
| responsibility (directed) | P4a, P2 (dstit) | 26.DEF1 |
| execution, but-for source | P1a, P2 | 14.DEF7–8; selection (37.DEF1) and facilitation are special cases (37.THM1) |
| commitment, covenant, breach, restoration | P4a, P1b | 05–07, 13, 14.DEF9; built over time in 58 |
| knows, believes, can establish, can attest, distributed knowledge | P3 (and plausibility for belief) | 27.DEF1 |
| sufficient knowledge | P3, P2 | 27.DEF2 |
| capability, permission, obligation (T_S) | P2; P4a (commitments) | 29.DEF1 |
| entitlement, justified reliance, trust, trustworthiness (T_S) | P2 (labelled promise acts), P3 (knowledge, belief), P4a | 60.DEF1–2 |
| derived will (relational restraint) | P4a (reflexive), P4b, P2 | 29.DEF2 |
| five freedoms | P1a, P2, P4a, P4b, P4ˢ | 21.DEF1 |
| distinctness, identity, unity, coexistence on a matter | automorphisms of P2–P4 | 23, 24.REV3, 30.THM1 |
| five senses of possibility; five readings of "meaningful" | P1a, P2, P3, P4b | 30.DEF1–2 |

## 4. Established results of the investigation (informal proofs)

These are the main results, with the foundations they rest on. "✓L" means machine-checked (§6).

| Result | Content | Rests on |
|---|---|---|
| 01.THM2 ✓L | each carries the whole ⇔ co-determination | kernels only |
| 09.THM3 ✓L | anonymity excludes a leader | P4a, rules |
| 10.THM4(a) ✓L | a leader cannot delegate under fitting rules | P4a, A4 |
| 12.THM4 | non-rectangular joint wills are irreducible to role wills | P4a, P4ˢ |
| 14.THM1 ✓L | IA ⇔ product at a moment | P1a, P2 |
| 14.THM2 ✓L | IA everywhere ⇒ every profile realisable | P1a, P2, A12 |
| 14.THM4–6 ✓L | but-for source under IA; no guarantee against a preventer; group agency | P1a, P2 |
| 33.THM1–2 ✓L | transparency ⇔ common knowledge; the largest transparent part is common knowledge | P3 (monotone knowledge suffices for THM1) |
| 37.THM1–2 ✓L | selection, facilitation ⇒ execution; five patterns; execution = selection ∨ facilitation when the outcome fits | P1a, P2 |
| 41.THM0 (⇒) ✓L modulo BFMY (61) | LK ⇒ joint outcome for every family ⇔ acyclic; (⇐) is 28.COR1, a paper sketch; yes/no suffices | P4ˢ; BFMY (a)⇔(b) imported (finite hypergraphs) |
| 101.THM1–7 ✓L | six commitment notions independent but for genuine dependencies; ext/sinc/cont models of binding; sinc = ext with sincerity as a validity condition; under sinc private disposition can prevent but not extinguish a claim (cont can); attitude and bond independent over time under ext; no commitment primitive under ext and sinc (attitude from 95, bond from 97; `bridge_ext`, `bridge_sinc` from a clean start without extinguishing events). cont has no bridge, and `six_realise` excludes it: for cont this is argued (audit-102 A2) | 13, 60, 95, 97 |
| 100.THM0–19, CEX4–7 ✓L | frame (X, grain, reading mode) explicit; outer coarsening preserves and can create agreement, inner can destroy it; disagreement survives coarsening iff nothing merged; about vs within independent; no circularity on well-founded time (frame given, not agreed; on ℤ-time an agreed tower is consistent, 100 [REV 102]); incomparability vs ignorance; origin idle for verdict | 00, 94, 98 |
| 104.THM1–9, CEX1–4 ✓L | strong agreement as three properties: S1 (own reference; no comparison; ordinal with anchors), S2 (minimum on a common scale; common levels), S3 (aggregate; common unit); S3 ⇏ S2; S2 ⇒ S3 at c guaranteed for c ≥ 0 and failing for every c < 0 with ≥ 2 parties (109.REV11); alignment supplied, established or agreed | 95, 99 |
| 105.THM0–3, THM5–11, CEX1–6 ✓L | lenient, strict, grain-respecting readings; respecting defined iff strict = lenient, all coincide iff wills respect the grain (surjective grain, ≥ 1 party); claims name the frame; three notions of incomparability; adequacy to a stated purpose (preservation: surjective grain, ≥ 1 party) | 100 |
| 106.THM1–5, CEX1–6 ✓L | core laws (`CoreLaws`) hold in every mode; understanding, genuineness, sincerity independent (by construction); fact vs assessment; intention vs resolve; capacity as power redundant with E; understanding a reading set by construction; coercion free relative to 34's data by construction (109.REV2–3) | 101, 27, 34 |
| 107.THM1–10, CEX1–9 ✓L | presence record (new datum); join/leave over it; no inheritance without an act; departure keeps personal bonds; succession relation and heir rules (choice at splits among total rules); merger conflict; collective continuity non-unique; roles | 58, 81, 101 |
| 109.THM1–14, CEX1–10 ✓L | capacity as ability expressible in B given an outcome map; coercion definable over B given an outcome map, acceptable set, refusal cell and baseline (110.REV1–2); heir-rule choice at every non-empty succession once extinction is admitted; `stay` records only stayers; the changing-parties matrix (death, authority, knowledge, entitlement, merger) | 14, 27, 101, 106, 107 |
| 99.THM1–6 ✓L | a common scale only for interpersonal comparison (levels: degree, maximin; unit: sum, intensity); act law sees only the order; will vs evaluation derivable from the act law on divergence; binary = two-level case; ordinal graded = re-representation; graded + common scale = extension by one datum | 25, 82, 95 |
| 98.THM0–6 ✓L | root renamed joint consistency (not strengthened); richer agreement = conjunctions of independent components; JC necessary exactly for factive forms; absence of opposition is not agreement; non-coincidence from existing difference-making; no theorem false, terminology corrected | 00, 09, 12, 15, 23, 33, 58, 84, 93 |
| 97.THM0–9, CEX1–10 ✓L | power, exercise, obligation and source kept apart; binding power not derivable from acts and attitudes; T_S excludes uncreated obligations and uncreated powers (self-procedure powers included, since `pow` contains self-pairs), not a self-binding rule; the rule is needed for obligations arising from acts, not for T_N's uncreated ones (`indep_persists_anyRule`); T_S without first moment = well-foundedness per obligation; within models where every normative change exercises a held power (97.PHIL2), and for the routes modelled, every grounding ends in one unconferred element (`g_inert` for one grounding model; `no_bootstrap` immediate) | 67, 69, 92, 94 |
| 96.THM1–9, CEX1–6 ✓L | abiding = a relation stable along time; non-narrowing and love-abiding are instances, indwelling is cross-history; giving is an act; reciprocal purpose = fixed points; delegation by levelled powers, grounded only from an empty start | 58, 59, 73, 81, 92 |
| 95.THM1–6, CEX1–4 ✓L | graded wills = sets over degree × outcome; graded agreement needs a common scale; grading erases the material will/evaluation distinction; commitment as a second-order will (fork with commitment as bond); Cantor bites only self-inclusively | 25, 28, 58, 60, 82 |
| 92.THM1–9, CEX1–5 ✓L | powers as state-changing acts; T_S = reachability from no duties and no powers over others; T_N = richer start; exit prospective, past outputs kept; acceptance-as-commitment a further datum; free choice of joint will is irreducible to wills plus revision record and gives a dynamic linking joint will | 13, 17, 58, 88, 89, 90 |
| 90.THM1–4, THM7–15, CEX1–5 ✓L | Hohfeld's eight positions from one relation; apparent standalone entitlements are liberties, powers, immunities, or re-expressible with a placeholder bearer (which may be an orphan; 91.REV3); one bond structure for direction; override vs extinction differ exactly when obstacles clear | 67, 81, 87 |
| 89.THM1–15, CEX1–6 ✓L | a linking covenant binds the pair; individual duties come from an adopted protocol, not the covenant; others' will never binds (by stipulation, 91.REV5); prior acceptance of a procedure binds dissenters within scope (if accepting a procedure is committing, 89.OPEN1); coercion is theory-relative | 26, 66, 67, 80, 86 |
| 88.THM1–9, CEX1–5 ✓L | F-I is the always-revising case of an emergent joint will; hysteresis makes it irreducible to current overlap; the emergent W never links under role wills (91.REV1); divergence, error, breach and legitimate revision separate | 12, 13, 17, 58, 81 |
| 87.THM1–3, CEX1–5 ✓L | agreement invariant under per-agent relabelling of acts; type-sameness needs a fixed identification; direction (owed to) is an addressee under T_S and a further datum under T_N(obl), not recoverable from beneficiaries | 01, 14, 26, 60, 67 |
| 86.THM1–5, CEX1–5 ✓L | sequential linking covenants reduce to individual strategy commitments; simultaneous ones need a linking will and name no breacher; T_N networks equal T_S networks (tautological, 91.REV9); T_N(obl) only reclassifies breach; love-as-good needs a supplied standard | 08, 12, 22, 58, 66, 67, 73 |
| 85.THM1–6, CEX1–4 ✓L | surprise-driven reconceiving is lexicographic learning; unsurprised reconceiving is learning under no fixed rank; awareness not definable from plausibility; overlap of wills is intensional; agreement-that is not | 25, 60, 63, 70 |
| 84.THM0–1, CEX1–4 ✓L | overlap under a uniform encoding generates sameness, coincidence, fit, covenant consistency; sameness and fit do not generate overlap; role wills do not generate a shared will | 00, 01, 09, 12, 82 |
| 81 disclosure_breaks_criteria ✓L (83.REV1) | after disclosure, memory and causal links admit both identifications; without it, only one | 81 |
| 82.THM1–5, CEX1–4 ✓L | conditional wills are exactly sets over condition × outcome; 66's consistent states are an agreement set; uniqueness notions are never overlap under a uniform encoding; will vs evaluation by act law (argued) | 09, 20, 25, 66 |
| 81.THM1–5, CEX1–2 ✓L | persistence idle for whole-group joint consistency in a fixed population (94.REV2); after disclosure, breach and keeping are not fixed by memory or causal links (83.REV1); plurality not fixed by the choice structure | 25, 58, 60, 08 |
| 80.THM1–5 ✓L | among necessarily linked wills no one alone makes a difference; the whole group (83.REV9) does iff the rule varies on the possible profiles; who makes it is mechanism-relative (same generator, different surgery verdicts) | 12, 09.DEF3, 39, 30 |
| 78.THM3 ✓L | robust realisation ⇔ IA everywhere ∧ escapability (no NoNature needed); a viability family suffices for plain realisation | 71, 62.CEX2 |
| 77.THM1–4 ✓L | finite inductive trees are partial-order trees; histories = maximal chains (no dead ends); NC, IA, realisation agree; 14.THM2 from 71.THM2 | 32, 71, 14.DEF1 |
| 76.THM3 ✓L | on a domain closed under relabelling, a neutral determinate rule exists iff every profile's symmetries fix some outcome | 17.THM1, 10.THM8, 75 |
| 75.THM1–4 ✓L | a determinate standard computed from wills or evaluations is never neutral; a neutral set-valued one is trivial at indifference; so an anchoring reductive T_N builds in an outcome-preference | 17.THM1, 26.THM2, 67.THM6, 08.THM1 |
| 73.THM1–7 ✓L | mutual information-containment = equal partitions; mutual will-containment = one will; mutual provenance symmetric, irreflexive, discerning; reflexive relations never discern; regard for a will is a counterfactual rule; a live ground needs a contingent act; learning vs exercising not separable by behaviour | 59, 69, 10.THM7, 25 |
| 72.THM1–3 ✓L | joint satisfiability of obligations = agreement of the same sets; self-regarding never conflict collectively; relational can (triangle) | 09, 28, 41, 61, 67 |
| 71.THM1–6 ✓L | maximal chains; every profile realised ⇔ IA everywhere ∧ no busy chooser (under NC, global NoNature); 62.THM3 strengthened via Zorn | 62, 14.DEF1–5 |
| 70.THM1–9 ✓L | threshold covenant networks: forced = in no collapsible group, maximal = union of sustaining groups (k-core); reputation with a mechanical, grim j deters iff g ≤ δr/(1−δ), not in the last round, not unobserved. Networks assume act-as-bound; THM7 identity only, link to 63 argued | 66, 63, 60 |
| 69.THM1–8 ✓L | knowing what e is like = knowing all about e = knowing e's dispositions; not knowing who; provenance not definable from information; over ℤ with finite deterministic dynamics nothing is established, selection still needed | 27, 33.THM3–4, 08.THM1 |
| 67.THM1–6 ✓L | T_S as the special case of a T_N model; independent obligations not definable; dilemma vs priority; they settle covenant networks; a determinate shared standard forces agreement | optional extension; bridge principles marked per result |
| 66.THM1–2 ✓L | any network of conditional covenants: determinate iff no self-supporting group; the forced performers are the least fixed point | 65, 08.THM1 |
| 65.THM1–3 ✓L | rings of conditional covenants: all or nothing; one breach unravels; one unconditional member fixes all-perform | 60, 33.THM4 |
| 63.THM1–3 ✓L | restoring expectation after a breach needs a fallible kind; near-perfect standards make one breach decisive; a fallible standard lets a record outweigh it | P3 (plausibility), 60 |
| 60.THM1–9 ✓L | (when j's information does not anticipate i's choice) trust in a free agent is not knowledge; expectation tracks information; obligation can change unknown; status knowable iff measurable; consequences of breach come apart (by construction, 64.REV1) | P2, P3 (belief), P4a; T_S; entitlement a bridge principle |
| 58.THM1–5 ✓L | commitment over time: non-narrowing keeps agreement; its end is a narrowing; endurance without an anchor | 05.DEF5, 13.REV3 |
| 58.THM6–8 ✓L | in the tree: faithfulness composes; all commitments jointly keepable ⇔ every profile realised; robustly ⇔ IA everywhere | 14.DEF9, P1a, P2 |
| 55.THM1 ✓L | partial symmetry allows a leader by deference | 39.DEF1, 40.DEF1 |
| 54.THM0–2 ✓L | levels K1–K5: K2 ⇒ K1, K2 ⇒ intended, K4a ⇒ intended (56), otherwise free | 11.DEF1 (levels as data) |
| 53.THM1–2 ✓L | execution without origin is overdetermination (two agents; jointly for more, 56.CEX1) | 08.DEF2, H13 (IA) |
| 52.THM0–2 ✓L | 06.THM8; perfections and legitimacy tables built | 06.ASM1 (R) |
| 50.THM1–2 ✓L | infinite path gluing; IA ⇔ realisation on ω-histories | dependent choice |
| 49.THM1–2 ✓L | p-conditioned intentions over a lossy channel: possible iff p ≤ (1−ε)/(2−ε) | 33.DEF2, p-belief |
| 48.THM1–2 ✓L | rank, authority, leadership, information: independent; first three are directions | 10.DEF1 |
| 47.THM3 (gadgets ✓L) | binary embedding repaired ("at most one" on other groups) | 41 §3, 42.THM1 |
| 46.THM1 ✓L | messenger channel: no CK, no interdependent intentions, no coordinated attack | 33.DEF2, P3 |
| 45.THM1–2 ✓L | meaningful: M3 ⇒ M5 ⇒ M1 ⇐ M4, M2 free; nothing else | 30.DEF2 |
| 44.THM1–2 ✓L | five senses of possible misalignment: two within-level links, otherwise independent | 23.DEF4, 30.DEF1, 39.DEF2 |
| 43.THM1 ✓L | GJ without CK of fit (non-nested information) | J1, J3′, J4; P3 |
| 42.THM1 ✓L | binary clique gadget: "exactly one of us" | P4ˢ |
| 40.THM1 ✓L | anonymous rule + symmetric dependence ⇒ no leader by deference | P4a, rules |
| 39.THM1 ✓L | deference: direct vs total difference-making | P4a, rules |
| 39.THM2 ✓L | coarsest information: what it knows is common knowledge | P3 |
| 39.THM5 ✓L | under belief a conditioning ring does not give mutual belief | P3 (belief), P4a |
| 36.THM1 ✓L | conditioning graphs: strongly connected ⇒ coincidence and common knowledge | P3, P4a |
| 33.THM3–4 ✓L | interdependent knowledge-conditioned intentions coincide, generate common knowledge, and include the empty solution | P3, P4a |
| 35.THM1–3 ✓L | belief conditioning: common belief wherever all intend (given self-belief); coincidence fails | P3 (belief, KD45), P4a |
| 38.THM1 ✓L | every plan robustly achievable ⇔ IA at every node (with or without nature) | P1a, P2, A12 |
| 32.THM1–2 ✓L | realisable ⇔ viable; viable ⇔ IA everywhere iff no nature | P1a, P2, A12 |
| 15.THM1 ✓L | necessary co-determination under a product (non-empty strategy sets) | P1a, P2, kernels |
| 15.THM2 ✓L (restatement) | under IA, necessary agreement in act = non-interference | P1a, P2, A3 |
| 17.THM1 ✓L (strengthened, 24.REV2) | no neutral resolute rule, any number of parties | P4a |
| 17.THM3 | the dissent dilemma | P4a, P4ˢ |
| 20.THM1 ✓L | threshold wills cannot express restraint | P4a, P4b |
| 21.THM1 ✓L (34.THM1) | the five freedoms: all 24 combinations permitted by F-open ⇒ F-will-alone occur on one matter | P1a, P2, P4a, P4b, P4ˢ; ownership |
| 22.THM1 | each one-will choice idle without its trigger | A10; *proof by inspection* (24.REV7) |
| 23.THM6 | three grounds of necessary agreement | P1a, P2, P4a; G2 with the 24.REV8 boundary |
| 26.THM5 ✓L | discretion confined to residual indeterminacy | P4a |
| 26.THM6 | exits from the tie-breaking impossibility | P4a; Arrow, Fishburn (imported) |
| 27.THM1 ✓L | sufficiency characterised | P3, P2 |
| 27.THM2 ✓L | no least sufficient information | P3, P2 |
| 27.THM6 ✓L | testimony needs knowledge of the witness | P3 |
| 28.THM1 ✓L | the two-relation gluing step, no finiteness | P4ˢ (or any relations) |
| 28.THM5 ✓L | uncoordinated realisation safe ⇔ product | P4a, P2 |
| 29.THM2–3 ✓L | relational restraint; commitment not definable | P4a (reflexive), P4b |
| 30.THM1 (part ✓L) | grounds of distinctness under necessary alignment | automorphisms; A1 |
| 30.THM3 | each reading of "meaningful" needs one kind of possible disagreement | P1a, P2, P3, P4b; independence part sketched |

## 5. Imported theorems (established mathematics, cited)

| Theorem | Source status | Used in |
|---|---|---|
| Aumann 1976 (meet characterisation); public events (Milgrom; Binmore & Brandenburger); Barwise fixed point | REF✓ via SEP "Common Knowledge" | 33 (THM1–2 re-proved) |
| Helly (finite convex families in ℝᵈ) | REF✓; also in Mathlib (`Convex.helly_theorem`) | 11.THM5 |
| BFMY: acyclic ⇔ pairwise consistency gives global consistency | REF✓ via secondary (28.REF1) | 18, 28 |
| Halpern & Moses: coordinated attack | original read | 16.THM3 |
| Rubinstein: the email game | REF✓ | 16 |
| Moulin: anonymity, neutrality, resoluteness | via Ozkes & Sanver; the forms are unreconciled | 10, 17 |
| Arrow; Fishburn (infinite voters); Kirman & Sondermann | Arrow REF?; the others via secondary (28.REF2) | 26.THM6, 28.REV5 |
| Condorcet jury theorem | via SEP (Dietrich & Spiekermann) | 27.ARG2 |
| DeGroot consensus | REF✓ | 09.THM6 |
| Aumann: agreeing to disagree | REF✓ | 09 |
| Aumann 1974: correlation devices | original read | 26, 28 |
| Padoa / Beth | via SEP (28.REF2). Only Padoa's soundness is used (machine-checked) | 25 |
| Blackwell: comparison of experiments | citations ✓; content secondary | 27 |
| Groenendijk & Stokhof: questions as partitions | original read | 27.PHIL1 |
| Broersen, Herzig & Troquard: ATL into stit | original read; one-way (28.REV3) | 25.THM4 |

## 6. Machine-checked results (lean/, 1423 theorems; no unfinished proofs; standard axioms only)

| File | Informal results |
|---|---|
| Kernel | 01.THM1 (needs a non-empty output type), 01.THM2, 01.THM6, 01.CEX2 |
| Profiles | 09.THM3, finite sole-difference-maker step, infinite counterexample (24.REV1), 10.THM2, 10.THM4(a), 17.THM1 (strengthened), 10.THM8, 10.THM9 |
| Identity | 23.THM1 corrected, its counterexample, 30.THM1(b) |
| Primitives | Padoa's method, 20.THM1, 20.THM4, will and evaluation mutually non-definable |
| Roles | 26.THM2(b), 26.THM4, 26.THM5 |
| Knowledge | factivity, 27.THM1 (with the boundary), 27.THM2, 27.THM3–7 |
| Gluing | 28.THM1–5, 11.COR1 |
| Witness | 43.THM1 (J3 non-vacuous since 47) |
| Senses | 44.THM1–2, 45.THM1–2, 47 (but-for M3) |
| Messenger | 46.LEM1–2, 46.THM1–3 |
| Direction | 48.THM1–2 |
| PBelief | 49.THM1–3 |
| Infinite | 50.THM1–2 |
| Perfections | 06.THM8, 52.THM1–2 |
| Source | 53.THM1–2 (two agents), 56.CEX1 |
| Levels | 11.THM1 (both clauses), 54.THM1–2 |
| Normative | 60.THM1–9, 65.THM1–3, 66.THM1–2 |
| Obligation | 67.THM1–6, 67.CEX1 |
| Bridges | 68.THM2 (extension notions = core notions) |
| Persons, Unformed | 69.THM1–8, 69.CEX1–3 |
| Threshold, Reputation | 70.THM1–9, 70.LEM1, 70.CEX1 |
| Chains | 71.THM1–6 (62.LEM1, THM3, THM4, CEX1 now ✓L) |
| ObligationFamilies | 72.THM1–3 |
| Indwelling | 73.THM1–7, 73.CEX1–6 |
| ReductiveTN | 75.THM1–4, 75.COR1 |
| NeutralRules | 76.THM1–3, 76.COR1, 76.EX1 |
| TreeBridge | 77.THM1–4, 77.CEX1, 77.COR1 |
| Escape | 78.THM1–4, 78.COR1, 78.CEX1 |
| Intervene | 80.THM1–5, 80.CEX1–4 |
| Persistence | 81.THM1–5, 81.CEX1–2 |
| WillShape | 82.THM1–5, 82.CEX1–4 |
| PrimarySense | 84.THM0–1, 84.CEX1–4 |
| Reconceive | 85.THM1–6, 85.CEX1–4 |
| UnityLink | 86.THM1–5, 86.CEX1–5 |
| Directed | 87.THM1–3, 87.CEX1–5 |
| JointWill | 88.THM1–9, 88.CEX1–5 |
| Collective | 89.THM1–15, 89.CEX1–6 |
| Hohfeld | 90.THM1–4, 90.THM7–15, 90.CEX1–5 (no THM5–6; 91.REV3) |
| Powers | 92.THM1–9, 92.CEX1–5 |
| Consolidate | 94 Padoa pairs for P1a, P1b, P2, P3, P5 (by construction); bridges Limits/Infinite↔Chains, Reconceive↔Trust, Powers↔Hohfeld |
| Unify | 94 three T_S notions reconciled; vows; accP fork; time transport and gluing; Belief↔Common; ov = agreementSet |
| Challenge | 94 counterexamples to 93 |
| WillOrders | 95.THM1–6, 95.CEX1–4 |
| Abide | 96.THM1–9, 96.CEX1–6 |
| BindingNorm | 97.THM0–9, 97.CEX1–10 |
| AgreementLayers | 98.THM0–6 |
| Scales | 99.THM1–6 |
| OutcomeSpace | 100.THM0–19, 100.CEX4–7; after the 102 audit: `jc_pull_preserves_iff_surjective` (A7), `saturated_needs_surjective` (A8) |
| AttitudeBond | 101.THM1–7 |
| StrongAgreement | 104.THM1–9, 104.CEX1–4 (three strong agreements S1–S3; ordinal vs cardinal; alignment as data) |
| Readings | 105.THM0–3, THM5–11, 105.CEX1–6 (lenient, strict, grain-respecting readings; claims name the frame; relative incomparability; adequacy to purpose) |
| ValidityConditions | 106.THM1–5, 106.CEX1–6 (core neutral among modes; understanding, genuineness, sincerity; fact vs assessment; intention vs resolve; derivation of validity conditions) |
| Membership | 107.THM1–10, 107.CEX1–9 (presence record; join/leave derived given the presence record (109.REV1); succession and heir rules; collective continuity; roles) |
| ValidityAgency | 109 §A: capacity as ability expressible in B given an outcome map (110.REV1) (`canSee_abilityOf`, `ability_representable_iff`, `bound_iff_ableB`); coercion definable over B given an outcome map, acceptable set, refusal cell and baseline (110.REV2) (`coerced_toCoGround`, `coercedB_iff`); the baseline free (`baseline_free`) |
| MembershipMatrix | 109 §B: the 7 × 7 matrix of changing parties (death, authority, knowledge, entitlement, merger, split attitudes) |
| Trust | 63.THM1–3, 63.COR1, 63.CEX1 |
| Embedding | 41 §3, 47.THM3, 61.THM1 |
| Limits | 62.THM1, 62.THM2(a), 62.CEX2 (core) |
| Commitment | 05.THM2, 05.REM1, 06.CEX3, 07.THM3, 13.THM3(b); 58.THM1–8, 58.CEX3; 59.THM1–2 |
| Cyclic | 41.THM1–2 (the gadgets for 28.CONJ1); 42.THM1 (binary) |
| Restraint | 29.THM2–3 |
| Boundaries | 31.THM1 (n = 0, 1), 11.THM6 with both boundaries |
| Freedoms | 21.THM1 in full (34.THM1) |
| Outcome | 37.THM1–2 |
| Deference | 39.THM1, 40.THM1, 40.COR1, 55.THM1 |
| Belief | 33.THM1 for monotone operators (35.THM0), 35.THM1–3, 39.THM5 |
| Common | 33.THM1–5, boundary at n = 0; 36.THM1; 39.THM2, 39.COR1, 39.CEX1 |
| Tree | 14.THM1, NC as factorisation (32.THM0), 14.THM2, 14.THM4–6, 15.THM1–2, 32.THM1–3, 32.CEX1, 38.THM1 |

Run `python -I scripts/axiom_report.py` in `lean/` for the per-theorem axiom list (constructive or
classical; see the caveat in `lean/README.md`).

## 7. Conjectures

| ID | Statement (short) | Status |
|---|---|---|
| 00.CONJ1 | agreement is consistency across entities | open. 31.THM1 shows the one-party case is trivial in the 09 sense |
| 01.CONJ1 | the core of differentiated unity is co-determination, robust compatibility and non-bare distinction | partly addressed by 23 (unity is independent of agreement) and 30.THM1 (grounds of distinctness) |
| 02.CONJ1 | β and γ are told apart by varying possibilities | upheld (12.REV1) |
| 04.CONJ1 | determinate agreement under full deference needs a shared standard or an asymmetry | **refined** by 26.THM6: there are four exits, including lottery and deferral, so the dichotomy is incomplete |
| 07.CONJ1 | forgiveness is covenant concerning the past | **deferred** by instruction |
| 18.CONJ1 | the joint-content choice is one fork | refined into JC, JO and DW (19.THM4) and triggers (22.THM1) |
| 28.CONJ1 | every cyclic pattern admits LK without GE | **proved** (41.THM0): gadgets and embedding ✓L (61), BFMY (a)⇔(b) imported |

## 8. Counterexamples (principal)

| ID | Shows |
|---|---|
| 00.CEX1 / 11.COR1 ✓L | pairwise agreement without collective agreement (the hollow simplex) |
| 01.CEX2 ✓L | co-determined but opposed: unity without agreement |
| 16.CEX1 | picnickers: J1–J5 are not sufficient for joint agreement |
| 16.CEX2 | manipulation |
| 17.CEX1 / 28.THM2 ✓L | the frustrated triangle |
| 24.REV1 ✓L | infinite parties with no difference-maker |
| 24.REV3 ✓L | symmetric but disjoint wills |
| 27.THM2 ✓L | no least sufficient knowledge |
| 27 ✓L | sufficiency without any act |
| 28.THM3 ✓L | acyclic, pairwise compatible, no joint outcome |
| 31.REV1 ✓L | open intervals and closed half-lines |
| 32.CEX1 ✓L | nature rescues every plan though independence fails at a moment |

## 9. Unresolved philosophical questions (kept open by instruction)

- The three "one will" choices JC, JO and DW (19, 22). There are six interpretations; their
  equivalence conditions and differences are stated.
- ~~Whether unity should require alignment (23.OPEN1).~~ Decided by the user (51): both "unity" and "aligned unity" are kept.
- Executive faithfulness: decided by the user (51): a hypothesis, never a core assumption.
- Whether distinctness through relations alone is real distinctness (10.PHIL2, 30.OPEN2).
- Which reading of "meaningful agreement" is intended (30.PHIL1). Each has its own answer.
- T_S vs T_N (08.OPEN6, 29.OPEN1).
- Whether agreement must be transparent (33.PHIL1); whether the motivating relationships run on knowledge or belief (35.PHIL1). This replaces 31.OPEN1, which 33.ARG1 answered.
- Questions raised by rereading the texts (59.OPEN1–7): love beyond its content; mutual indwelling;
  relationships with no first moment; grounds as conditions or explanations; learning a disposition;
  commitment as self-consistency vs covenant; knowledge of persons.
- Forgiveness and the moral side of restoration: **deferred**.

## 10. Is there a small, stable core?

*Since 68: the layers (foundational, derived, optional extension, specialised model, philosophical)
are in 68.DEF1. `lean/scripts/layer_check.py` checks that no module imports from a higher layer.*

**Not declared.** The evidence currently supports the following:
- at least **five irreducible roles** (P1a/b, P2, P3, P4a, P4b), each backed by separating pairs;
- **one material** shared by all the attitudes;
- **two assumptions under strain**: persistence and plurality (P6), and coarse semantics (P5);
- **one interpretation-dependent structure** (P4ˢ).

Since 32, the discrete, finite-history tree (P1a) is machine-checked at the level of choices and
strategies. Time-dependent notions (commitment, breach, restoration, attitudes on moments) and
14.DEF1's order-theoretic trees are still unformalised (32 §5).

*[REV 102: this section is superseded by the candidate core in [CORE.md](CORE.md) and the synthesis in
[SYNTHESIS.md](SYNTHESIS.md). The separating pairs for P1–P5 hold by construction (94.REV3). Time is
now formalised and partly bridged (Chains, Unify). The core also contains data made explicit in 97
(binding rule/unconferred element), 100 (frame), 101 (validity record) and 96 (power levels).]*
