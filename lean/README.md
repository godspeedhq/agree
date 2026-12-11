# Lean 4 prototype

A small formalisation of results from the notes. Its purpose is to **test** the informal definitions,
not to translate the whole investigation. See `notes/24-third-audit-and-lean.md` for what it changed. For what the
library establishes, start with `notes/SYNTHESIS.md` and `notes/CORE.md` (stage 102), which cite the
theorems by name.

## Build

```
elan toolchain: leanprover/lean4:v4.36.0   (lean-toolchain)
Mathlib:        v4.36.0                    (lakefile.toml, pinned in lake-manifest.json)

lake exe cache get   # prebuilt Mathlib
lake build
python -I scripts/axiom_report.py   # regenerates AxiomCheck.lean; reports axioms per theorem
```

## Status

- Run `python -I scripts/axiom_report.py` after every change. It matches results by qualified name, fails on any missing theorem, and scans the sources for `sorry`, `admit` and `axiom` (notes/32, 36). It lists each theorem as *constructive* (no `Classical.choice` in the proof term) or *classical*. **Caveat:** "classical" means the proof term as written uses choice, often only because automation such as `simp` pulls it in. Whether the *result* needs choice is a separate question, recorded in the notes where it matters (e.g. `factorisation` genuinely needs it to pick preimages).

- No `sorry`, no `admit`, no `axiom` declarations.
- Every theorem depends only on Lean's three standard axioms, as `AxiomCheck.lean` shows:
  - `propext`;
  - `Quot.sound`;
  - `Classical.choice`. Some theorems do not use it.
- The Mathlib structures used are:
  - `Set`, with `⋂` and image;
  - `Equiv.Perm` and `Equiv.swap`;
  - `Finset.induction_on`;
  - `Function.comp`.

## Modelling choices

Each choice below is a **definition**, not an axiom. Each could be made differently, and a different
choice might change the results.

| Choice | Where | Informal counterpart | Consequence |
|---|---|---|---|
| A will is a bare `Set X` | `Profiles` | 09.DEF1. Hidden assumption 08 H10 | No ranking, no reasons. Stage 20's two roles are not modelled |
| A profile is `ι → Set X` | `Profiles` | Parties are identified by index (01.ASM1) | Anonymity becomes invariance under `Equiv.Perm ι` |
| A rule is defined on **all** profiles | `Profiles` | "Unrestricted domain" | Restricted domains are expressed as hypotheses |
| The joint response is the function `ω ↦ (sᵢ ω)ᵢ` | `Kernel` | 01.THM2 | — |
| A moment is a map `chᵢ : H → Cᵢ` per agent; a tree is the inductive `DTree` with choices on immediate successors | `Tree` | 14.DEF1–3; NC holds by construction (`nc_iff_factors`) | Only discrete trees with finite histories (notes/32.ASM1). Branching not separated by any agent is nature's |
| Wills may be empty | `Profiles` | 09 assumed non-empty wills | The tie-breaking results do not need non-emptiness. Fitting is vacuous on empty agreement sets |

## Results

The plain-language reading of each result is in the right-hand column.

| Lean name | Informal | Plain language |
|---|---|---|
| `factorisation` | 01.THM1 | One response can be computed from another exactly when it never tells apart two situations that the other treats alike. *Requires `Nonempty T`.* |
| `each_carries_whole_iff` | 01.THM2 | Each party carries the whole joint response exactly when every party's response determines every other's. |
| `kerLe_comp_injective` | 01.THM6 | Renaming outputs one-to-one changes nothing structural. |
| `codetermined_but_opposed` | 01.CEX2 | Two parties can each determine the other completely and still always say opposite things. |
| `anonymous_differenceMaker` | 09.THM3 | Under an even-handed rule, if any one party can make a difference, every party can. So no leader. |
| `depends_only_of_sole` | step in 09–10 | **With finitely many parties**: if only i can make a difference, the result depends only on i's will. |
| `eventuallyTrue_noDifferenceMaker`, `eventuallyTrue_nonconstant` | **new: boundary** | With infinitely many parties, a rule can depend on everyone together while **no single party** can make a difference. |
| `mutual_authority_eq`, `mutual_authority_any` | 10.THM2 | Honoured mutual authority means equal wills, and says nothing about what they are. |
| `leader_cannot_delegate` | 10.THM4(a) | If a fitting rule depends only on the leader, the leader can never leave more than one option open. |
| `no_neutral_resolute` | 17.THM1, **strengthened** | No rule that always picks exactly one outcome can treat outcomes even-handedly, given at least two outcomes. Anonymity and fitting are **not needed**. This holds for any number of parties, **including none**. |
| `no_anonymous_neutral_on_disagreement` | 10.THM8 | Two parties wanting opposite things: no rule can be even-handed about both the parties and the outcomes. Here anonymity **is** needed. |
| `neutral_of_subsingleton` | 10.THM9 boundary | With only one outcome, there is nothing to break. |
| `padoa`, `not_definable_of_pair` | 25 method | If a notion could be defined from some ingredients, two situations alike in those ingredients would be alike in the notion. One separating pair refutes definability. |
| `threshold_upward`, `restraint_not_threshold` | 20.THM1 | A will made by "accept whatever is good enough" can never refuse something better than what it accepts. So costly restraint needs a will that is not built from the ranking. |
| `le_iff_thresholds` | 20.THM4 | A ranking is fully recovered from its nested "good enough" sets: one material, sets of outcomes. |
| `will_not_from_evaluation`, `evaluation_not_from_will` | 25.THM1 | Neither the will nor the evaluation can be computed from the other. |
| `agreementSet_anonymous`, `agreementSet_neutral` | 26.THM2 | "Return everything all parties accept" treats parties and outcomes even-handedly. Only the demand for a single outcome forces any asymmetry. |
| `fitting_forced_on_singleton`, `no_discretion_on_singletons` | 26.THM5 | When the parties leave exactly one acceptable outcome, every fair-minded rule picks it. Any discretion exists only over what they left open. |
| `assignments_swap_closed`, `no_assignment_swap_fixed` | 26.THM4 | Two parties can have equal standing (either could have had either role) while every actual arrangement gives them different roles. The first lemma is close to trivial; the second carries the content. |
| `knows_true`, `not_knows_both` | 27 | What is known is true. So two parties cannot know contradictory things, and contradictory testimony means someone does not know. |
| `sufficient_iff` (+ `sufficient_iff_needs_act`) | 27.THM1 | Knowledge is enough for a choice exactly when, in each situation, some act is acceptable in everything one cannot rule out. **Formalisation found** that this needs at least one act to exist. |
| `sufficient_of_finer` | 27.THM1 | Knowing more never makes acting acceptably harder. |
| `sufficient_is2`, `sufficient_is0`, `insufficient_nothing` | 27.THM2 | Two different partial pictures can each be enough while what they share is not: there is no single "least one must know". |
| `distributed_exceeds` | 27.THM4 | A group pooling its knowledge can know what no member knows. |
| `redundant_report` | 27.THM5 | A report that merely repeats another adds no knowledge. |
| `testimony_needs_trust` | 27.THM6 | A true report from a witness who might be lying gives the hearer no knowledge. Knowing the witness is honest does. |
| `unanimous_but_false` | 27.THM7 | Witnesses repeating one mistaken source agree and are wrong. *Almost trivial; included as a model.* |
| `extends_of_consistent` | 28.THM1 | If one group's options on the shared members are all available to the other group, each of its options can be completed to an outcome both accept. No finiteness needed; only one direction of matching. |
| `triangle_full_projections`, `triangle_no_joint` | 28.THM2 | Three pairwise wills in a loop that match on every overlap and still have no joint outcome. |
| `path_pairwise_compatible`, `path_no_joint` | 28.THM3 | Even with no loop, "any two can be met together" does not give a joint outcome. The precise local condition matters. |
| `pairwise_of_collective`, `hollow_simplex` | 28.THM4 | If everyone agrees on something, every two do; not conversely. |
| `safe_iff_product`, `same_not_safe` | 28.THM5 | Parties choosing separately are guaranteed to fit exactly when the agreeable outcomes are all combinations of individual options. |
| `no_restraint_without_commitment`, `restraint_from_commitment` | 29.THM2 | An agent choosing the best it can among what its commitments allow refuses something better only when a commitment excludes it, and then pays a real cost by its own lights. |
| `commitment_not_definable` | 29.THM3 | Whether an agent is committed cannot be worked out from its preferences, its capabilities and the others' wills. |
| `aligned_of_swap_fixed` | 23.THM1, **corrected** | Parties indistinct on a matter agree on it, **provided the outcomes do not mention the parties**. |
| `necessary_coincidence_not_identity` | 30.THM1(b) | Two parties whose wills coincide in every possible situation, but whose preferences differ somewhere, are necessarily in agreement and still not the same. |
| `agreementSet_no_parties`, `agreementSet_one_party` | 31.THM1 | With no parties, "everything is agreed"; with one, agreement is just its own will. The 09 sense is vacuous here. |
| `closed_intervals_meet`, `open_intervals_fail`, `closed_halflines_fail` | 11.THM6, 31.REV1 | Finitely many closed intervals that overlap two at a time all overlap. Infinitely many open ones, or closed unbounded ones, need not. |
| `ia_iff`, `nc_iff_factors` | 14.THM1, 14.DEF2 | Independence means every combination of choices can happen together. "No choice between histories that have not yet split" means choices depend only on the next moment. |
| `butFor_defined`, `butFor_undefined_without_ia` | 14.THM4 | Under independence, "had she chosen otherwise, with everyone else the same" always describes something possible; without it, it may describe nothing. |
| `no_guarantee_against` (+ `guarantee_vacuous_without_histories`) | 14.THM5 | No one can guarantee what someone else can prevent. *Needs at least one possible history.* |
| `group_ia`, `group_exceeds_members` | 14.THM6, 32.THM3 | A group can guarantee what none of its members can. |
| `necessary_iff_noninterfering` | 15.THM2 | Under independence, agreement in action that cannot fail is agreement that no combination of choices can break. *A restatement.* |
| `necessary_codetermination` (+ `_needs_nonempty`) | 15.THM1 | If every possible pair of plans is bound together, all plans share one pattern. *Needs each party to have a plan.* |
| `allRealisable_of_iaAll` | 14.THM2 | In trees where every history is finite, independence at every moment makes every combination of plans possible. |
| `viable_iff_allRealisable` | 32.THM1 | The exact condition for every combination of plans to be possible. |
| `viable_iff_iaAll_of_noNature`, `natureRescue_viable_not_iaAll` | 32.THM2, 32.CEX1, **corrects 14.CEX1** | Without chance branching, every plan being possible **is** independence at every moment. With it, chance can keep every plan possible even where independence fails. |
| `transparent_iff_ck`, `largest_transparent` (+ `ck_no_agents`) | 33.THM1–2 | If you can never be in an agreement without everyone knowing it, then wherever it exists it is common knowledge. *Standard; re-proved.* |
| `interdependent_coincide`, `interdependent_iff_public`, `interdependent_gives_ck` | 33.THM3 | If each intends only when knowing the others do, they intend at exactly the same times, and then everyone's willingness is common knowledge. |
| `interdependent_extremes` | 33.THM4 | Those conditions are also met by nobody intending: they never force anyone to start. |
| `oneway_without_mutual_knowledge` | 33.THM5 | If only one party waits on the other, both can intend while the first doesn't even know the second does. |
| `fOpen_willAlone`, `all_combinations` | 21.THM1, 34.THM1 | The five freedoms can be present or absent in any combination, apart from the built-in link, for one agent at one moment on one matter. |
| `cg_of_transparent` | 35.THM0 | 33.THM1 for any monotone operator: if it holds of an event whenever the event holds, every level holds. |
| `interdependentB_common` | 35.THM1 | If each intends only when believing the others do, and believes its own willingness, then wherever all intend it is common belief. |
| `interdependentB_not_coincide` | 35.THM2 | Under belief, one can intend while wrongly believing the other does. |
| `interdependentB_needs_self_belief` | 35.THM3 | Without believing one's own willingness, even mutual belief can fail. |
| `graph_edge_subset`, `graph_reach_subset`, `graph_strongly_connected_ck` | 36.THM1 | Parties need not each wait on everyone: if the chain of "I'll come if I know you're coming" links everyone to everyone, it is all-or-none and common knowledge. |
| `sel_exec`, `fac_exec`, `five_combinations`, `exec_iff_of_fits` | 37.THM1–2, **corrects 26.THM1** | Choosing among agreed outcomes, or making the difference to whether the agreement is met, both count as carrying it out. When the outcome fits, those are the only ways of carrying it out. |
| `allRobust_of_iaAll`, `iaAll_of_allRobust`, `allRobust_iff_iaAll`, `natureRescue_not_robust` | 38.THM1 | Every plan can be carried out whatever chance does exactly when, at every moment, any combination of choices is possible. |
| `deferrer_is_differenceMaker`, `nobody_on_deference_domain`, `leader_by_total_effect` | 39.THM1, **corrects 09.CEX1, 10.THM3** | A follower who copies the leader still "makes a difference" if you change the follower's will alone. Leadership by deference shows up only when the follower's will is allowed to follow. |
| `coarsest_knowledge_common`, `equal_information_common`, `nonnested_no_ck` | 39.THM2, **corrects 16.CEX4** | If someone knows no more than anyone else, whatever they know is common knowledge. Lacking common knowledge needs each to know something the other doesn't. |
| `total_differenceMaker_symm`, `no_total_leader_of_symmetric` | 40.THM1 | Under an even-handed rule, leadership by deference needs a lopsided pattern of who follows whom. |
| `clique_locally_consistent`, `clique_no_joint`, `k43_no_joint`, `cycle_locally_consistent`, `cycle_no_joint` | 41.THM1–2 | Whenever the overlap of groups is not tree-like, there are wills that agree group by group and admit no outcome at all. The four-person case needs three values, not two. |
| `oneWill_proj`, `oneWill_locally_consistent`, `oneWill_no_joint`, `k43_binary_no_joint` | 42.THM1 | Yes-or-no is enough: if each group of all-but-one wills "exactly one of us says yes", any two groups agree on their shared members, but no outcome satisfies them all. |
| `act_measurable`, `fit_W₀`, `gj_without_ck`, `j3_nonvacuous` | 43.THM1, **replaces 16.CEX4 N2/N5** | Two people can genuinely agree, each knowing it worked, without its being common knowledge, but only if each knows something the other doesn't. |
| `epistemic_logical`, `agentive_practical`, `all_combinations` (Senses) | 44.THM1–2, **replaces 30.THM2** | "Could they have disagreed?" splits into wills and acts. Each has one internal link; nothing connects the two, and preference is independent of both. |
| `m5_m1`, `m4_m1`, `m3_m5`, `readings_combinations` | 45.THM1–2, **replaces 30.THM3's independence** | Achievement ⇒ contingency ⇒ ruling something out ⇐ cost; evidence stands apart. |
| `transparent_empty`, `no_ck`, `no_interdependent`, `no_attack`, `two_levels`, `E_atLeast`, `eit_exact` | 46.THM1–2 | Messengers that can be lost never produce common knowledge, so "I'll go if I know you'll go" never forms over them, and coordinated attack is impossible. Each finite level of "I know you know" is still reachable. |
| `m3b_m5`, `readings_combinations_butFor` | 47.REV1 | The results of stage 45 also hold with "achievement" read as stage 30 defined it (could have led to failure), not only in the stronger sense (would have guaranteed failure). |
| `lead_oneWay`, `all_combinations` (Direction) | 48.THM1–2, **replaces 09.CEX2** | Rank, authority, leadership and who-informs-whom can each be present or absent independently. Rank, authority and leadership are each a one-way relation. |
| `evident_of_le`, `no_evident_of_gt`, `no_interdependentP`, `interdependentP_of_le`, `no_interdependentP_general` | 49.THM1–2 | If messengers are lost with chance ε, "I'll go if I'm at least p sure you will" can form exactly when p ≤ (1−ε)/(2−ε), a little under one half. |
| `path_glues`, `realised_of_ia`, `ia_of_realised` | 50.THM1–2 | With infinitely many groups in a chain, or games that never end, local agreement and independent choices still add up, using one choice after another (dependent choice). |
| `thm8`, `models`, `m3`, `legitimacy_independent` | 06.THM8, 52.THM1–2, **replaces 06.CEX1–2** | Same values and same knowledge make rational parties act alike. Nothing else follows: rational parties with different values can still always act alike. |
| `exec_not_origin`, `sole_executor_is_origin`, `all_combinations`, `three_agents` (Source) | 53.THM1–2, **corrects 08.CEX1** | You can make sure of something without making the difference only if the others' choices also make sure of it (with two people, the other alone). |
| `embedding`, `cycle_embedding`, `clique_embedding_sum`, `clique_embedding_binary`, `exists_minimalGap`, `embed_locally_consistent`, `embed_noJoint` (Embedding) | 41 §3, 47.THM3, 61.THM1 | In any non-tree-like arrangement of groups, yes/no wills can pass every local check yet admit no common outcome. |
| `nc_inseparable`, `not_undivided_at_max`, `no_limit_split_of_lub`, `busy_chooser` (Limits) | 62.THM1–2, 62.CEX2 | Histories that part with no last common moment cannot be separated by anyone's choice; a busy chooser can have an unrealisable plan. |
| `ts_traced`, `tn_natural_power`, `immunity_preserved`, `prospective_exit`, `acceptance_padoa`, `wsel_irreducible`, `wsel_linking` (Powers) | 92 | Promising and accepting are powers that change who owes what; leaving a procedure frees you from its future decisions only; a free choice can make a joint will that links what members do. |
| `hysteresis_padoa`, `collapse_iff`, `agency_kept`, `four_way` (JointWill) | 88 | A joint will can emerge from separate wills and outlast changes in them; the overlap view is the case where the group re-forms its will at every moment. |
| `only_pair_commits`, `duties_guarantee`, `culprit_padoa`, `prior_binds_dissenter`, `classification_splits` (Collective) | 89 | "We'll match" binds the pair; individual duties come from an agreed procedure; accepting a procedure binds you to its later decisions. |
| `laws_iff_frame`, `ent_dissolves`, `collective_padoa`, `override_eq_extinguish_iff`, `revive_vs_extinguish` (Hohfeld) | 90 | All of Hohfeld's rights and duties come from one relation; a blocked promise either comes back or doesn't, and the two readings differ only when the obstacle goes away. |
| `identification_padoa`, `same_up_to_identification_iff`, `ts_owed_iff`, `ts_direction_padoa`, `tn_direction_padoa`, `priority_gap` (Directed) | 87 | Agreement doesn't need people's acts to be "the same kind"; whom a promise is owed to can't be worked out from who benefits. |
| `no_role_commitment_to_link`, `seqBreach_iff`, `padoa_link_breach`, `mismatch_symmetric`, `tn_network_ts_equivalent`, `breach_splits` (UnityLink) | 86 | "We'll match" can be kept or broken by individual commitments if one sees the other first; if both choose at once, a mismatch names no one as breaker. |
| `surprise_driven_is_lex`, `unsurprised_switch_not_learning`, `aware_vs_excluded`, `overlap_intensional`, `hyper_padoa` (Reconceive) | 85 | Coming to think of a new possibility is ordinary learning only in special cases; finer contents matter for agreeing that, never for agreeing what to do. |
| `overlap_not_from_sameness`, `fit_iff_overlap_restrict`, `coincidence_padoa`, `shared_padoa` (PrimarySense) | 84 | Overlap is the root sense of agreement: sameness and fit are special cases of it, not the other way round. |
| `graphEquiv`, `consistent_iff_mem_agreementSet`, `not_overlap_of_not_hereditary`, `overlap_trivial`, `no_space_records_all_wills`, `law_padoa` (WillShape) | 82 | A will can be a plain set of acceptable outcomes once conditions, priorities and reasons are built into the outcomes, except for wills about wills. |
| `agr_relabel`, `covenant_endures_some_identification`, `criteria_admit_both_breach_differs`, `private_memory_unique`, `public_memory_total`, `twins_not_separated`, `plurality_underdetermined` (Persistence) | 81 | Who is who across time doesn't matter for whether people agree, but does for whether anyone broke their word, and memory, acts and causal links don't settle it. |
| `no_differenceMakerOn_of_linked`, `grand_coalition_iff`, `counterpossible_without_joint`, `joint_implies_member`, `padoa_mechanisms`, `source_total_iff` (Intervene) | 80 | When wills cannot differ, only the group makes a difference, unless a mechanism of linkage is added, and two mechanisms with the same possibilities can disagree about who does. |
| `robust_iff`, `esc_of_robust`, `robust_of_esc`, `noBusy_of_esc`, `realised_of_viable`, `Bz.witness` (Escape) | 78 | Every partly-carried-out plan can be completed exactly when choices are independent and every run can escape crowded choices, even when some branching is nature's. |
| `Pos.isTree`, `path_bijective`, `dead_end`, `ia_iff`, `realises_iff`, `allRealisable_of_iaAll_via_chains` (TreeBridge) | 77 | The step-by-step finite trees are a special case of the general branching structure: same histories (given no dead ends), same choices, same results. |
| `neutral_exists_iff`, `neutral_exists_of_fixed`, `indifference_no_fixed`, `decided_neutral_exists` (NeutralRules) | 76 | An even-handed rule naming one outcome exists exactly where every situation leaves some outcome unmoved by its own symmetries. |
| `determinate_standard_not_neutral`, `neutral_standard_trivial`, `determinate_eval_not_neutral`, `standard_forces` (ReductiveTN) | 75 | A rule that computes a single required outcome from people's attitudes must favour some outcome nobody favours. An even-handed rule permits everything or nothing when all are indifferent. |
| `mutualIn_iff_same_partition`, `will_containment_collapse`, `mutual_provenance_twins`, `reflexive_never_discerns`, `love_not_from_acts`, `regard_not_from_actual`, `dependence_needs_contingent_act`, `learning_vs_exercise` (Indwelling) | 73 | Readings of "in each other", "love beyond content", "because", and "learning obedience", made precise. Only mutual knowing-through-the-other keeps two identical parties distinct. |
| `threshold_conj_eq_bindStep`, `threshold_conj_collapsible_eq` (Bridges) | 74 | The all-must-keep threshold network is exactly stage 66's network. |
| `jointly_iff_agreement`, `self_regarding_jointly`, `relational_triangle` (ObligationFamilies) | 72.THM1–3 | Whether many obligations can all be met is the same question as whether many wills agree. Obligations about one's own act never clash collectively; obligations relating people's acts can. |
| `history_down`, `lem1`, `realised_robust`, `thm3`, `noBusy_iff`, `noBusy_of_realised`, `ia_of_realised`, `characterisation`, `Mom.*` (Chains) | 71.THM1–6 | Histories as maximal chains. Every plan is carried out exactly when choices are independent at each moment and no infinite run of choices crowds down with no first one. |
| `univ_consistent_iff`, `mem_lfp_iff`, `mem_gfp_iff`, `unique_iff`, `determinate_iff`, `disj_lfp`, `lfp_eq_iUnion`, `Ex.*` (Threshold); `self_enforcing_iff`, `window_gain`, `endgame`, `unobserved`, `public_scales` (Reputation) | 70.THM1–9 | "Bound if at least k keep" networks: who is forced, who can keep, when it is settled. Reputation makes keeping pay iff the gain is no more than the value of continued reliance. |
| `knowsAll_iff`, `knows_dispositions_iff`, `what_who_independent`, `twins`, `provenance_not_definable`, `one_twin` (Persons); `recur_past`, `no_first_moment`, `persistent_fundamental`, `backward_unique`, `andCopy_two`, `cross_alternate`, `clock_establishes`, `event_establishes` (Unformed) | 69.THM1–8 | Knowing a person is more than knowing facts about them: it needs whose act the knowledge came through. With no first moment and a fixed rule, nothing begins, but something must still fix which history is actual. |
| `normative_knows_eq`, `commitment_agr_eq`, `no_knowledge_of_free_choice_core`, `covenant_endures_core` (Bridges; `ts_network` is an immediate restatement, F7) | 68.THM2 | Where an extension restates a core notion, the two are proved equal, so its results are about the core notion. Layering is checked by `scripts/layer_check.py`. |
| `ts_obligations`, `indep_not_determined`, `dilemma`, `valid_ts`, `promise_without_entitlement`, `indep_settles`, `all_indep_settles`, `determinate_standard_forces`, `indeterminate_standard` (Obligation) | 67.THM1–6 | T_S is T_N with no independent obligations. Independent obligations, if any, can't be defined from the rest. A conflicting promise either forces a violation or is void. Only a precise shared standard forces agreement. |
| `bindStep`, `all_consistent`, `determinate_iff`, `forced_performers` (Normative) | 66.THM1–2 | In any network of conditional promises, "everyone keeps" is the only consistent outcome iff no group of conditional members depends only on each other. |
| `ring_const`, `ring_all_or_nothing`, `breach_unravels`, `ring_unconditional` (Normative) | 65.THM1–3 | In a ring of conditional promises, either all keep or none do; one failure releases everyone after it; one unconditional member makes everyone keep. |
| `restore_needs_fallible_kind`, `no_restoration_without_fallible`, `model_restoration`, `breach_decisive_as_perfect`, `record_outweighs_breach` (Trust) | 63.THM1–3 | You can regain confidence after a breach only if you allowed for a reliable-but-fallible party; the more perfect your standard, the more one breach weighs. |
| `no_knowledge_of_free_choice`, `bel_constant_on_cells`, `obligation_unknown`, `always_knows_status_iff`, `never_knows_performance`, `justified_entitled`, `all_combinations`, `belief_consistent`, `breach_changes_relationship`, `expectation_needs_knowledge`, `breach_consequences`, `beliefAfter_nonempty` (Normative) | 60.THM1–9 | You cannot know a free person will keep their word; trust rests on knowing the promise and believing the future. A breach can release you without your knowing; it changes expectations only through what you learn. |
| `covenant_endures`, `end_needs_narrowing`, `deference_safe_iff`, `tailored_safe`, `strangers_model`, `covenant_without_act`, `endures_without_nonNarrowing`, `record_stays_broken`, `restored_but_record_broken`, `cross_no_anchor`, `endures_without_anchor`, `realises_iff_faithful`, `keepable_iff_allRealisable`, `robustlyKeepable_iff_iaAll`, `conflict_through_world`, `covenant_endures_order`, `agreement_without_beginning` (Commitment) | 58.THM1–8, 59.THM1–2, 05.THM2, **builds 06.CEX3** | If no one withdraws what they accepted, agreement lasts; if it ends, someone withdrew. Agreement can last with no fixed anchor, but an act relied on in advance needs one. Commitments can never clash through the world iff every combination of plans can be carried out. |
| `k2_k1`, `k4a_intended`, `k2_intended`, `one_sided_regard`, `all_combinations` (Levels) | 11.THM1, 54.THM1–2, **replaces 11.CEX1** | Acting together includes agreeing on the outcome. Acting together and supporting each other's parts presuppose an intended joint activity. Otherwise the levels of joint agreement are independent. |
| `quota3_anonymous`, `quota3_gen`, `leader_in_singleton_orbit` | 55.THM1 | An even-handed vote (an option passes with three of five) can still have a leader: the one person with two followers. |
| `ring_not_enough_under_belief` | 39.THM5 | Under belief, a ring of "I'll come if I think the next one is coming" does not even give "each thinks all are coming". |
| `symmetric_but_disjoint` | **counterexample to 23.THM1 as written** | "Each wants the cake for themselves" is perfectly symmetric, yet the two have no will in common. |

## Discrepancies between the notes and the formalisation

Items 1–4 are revisions in notes/24; items 5–6 in notes/32.

1. **Finiteness was hidden** (09, 10.THM4). The step from "i is the only difference-maker" to "the
   result depends only on Lᵢ" needs finitely many parties (`depends_only_of_sole`). It fails for
   infinitely many (`eventuallyTrue_*`).
2. **17.THM1 had surplus hypotheses.** Neutrality and resoluteness alone give the impossibility on the
   unrestricted domain. Anonymity matters only when profiles of complete indifference are excluded
   (`no_anonymous_neutral_on_disagreement`). This **strengthens** stage 17's conclusion that
   tie-breaking has nothing to do with there being many parties.
3. **23.THM1 is false as stated** when outcomes mention the parties (`symmetric_but_disjoint`). The
   corrected version requires the swap to fix every outcome. The counterexample was found in the
   audit and confirmed by Lean.
4. **Factorisation needs a non-empty output type**, or an empty scenario space. The informal proof
   used this silently.
5. **14.CEX1's model did not support its claim** (notes/32.REV1). The converse of 14.THM2 holds
   without nature and fails with it.
6. **14.THM5 and 15.THM1 need non-empty cases** (32.REV2): representation artefacts.
7. **26.THM1's selection row was impossible** (notes/37.REV1): selection, as defined, is execution.
8. **09.CEX1, 10.THM3 (leadership by deference) and 16.CEX4 (N2, N5)** contradicted their definitions
   (notes/39.REV2–5).

## Not formalised yet

- **14.DEF1's order-theoretic trees** (histories as maximal chains) and their equivalence with
  `DTree`; infinite histories (14.OPEN1); act types, attitudes on moments, commitment, restoration
  (32 §5). `DTree` covers discrete trees with finite histories.
- Join trees and the general acyclic case (28.COR1; 28.OPEN1). Mathlib has no hypergraph acyclicity,
  so a definition would have to be added and documented.
- Connecting 11.THM5 to Mathlib's `Convex.helly_theorem` (`Mathlib/Analysis/Convex/Radon.lean`).
- The embedding of 41's gadgets into an arbitrary cyclic hypergraph, and BFMY's equivalence (41.OPEN2).
