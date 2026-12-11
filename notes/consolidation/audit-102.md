*Adversarial audit of SYNTHESIS.md and CORE.md (stage 102), written by an independent agent and kept verbatim as evidence; repairs applied in stage 103.*

# Adversarial audit of SYNTHESIS.md and CORE.md (stage 102 draft)

*Read-only audit. No repo file was modified. Scratch Lean checks: `Audit.lean`, `Audit2.lean` (both
compile with `lake env lean` against the current library, no errors).*

**Baseline checks.**
- `lake build` completes (18380 jobs). 64 modules. 1198 `theorem`/`lemma` declarations (counting
  attribute-prefixed ones). No unfinished proofs and no `axiom` declarations found by grep. The axiom
  report itself was not re-run.
- All 550 backticked names in SYNTHESIS/CORE were grepped against `lean/Agree`. Every theorem or def
  name exists. The only non-matches are module names, structure fields (`owedTo`, `pl`, `rv`, `pre`,
  `ac`, `accP`), hypothesis names and Mathlib/script names. **No phantom citations.**
- Fidelity sample: 90+ cited Lean statements opened and compared with the prose. The ones not listed
  below match: `jc_iff_one_party`, `jc_comp_surj`, `jc_mono`, `not_jc_of_empty`, `jc_iff_sInter_range`,
  `seven_combinations`, `meaningful_of_concord`, `shared_iff_agreeThat`, `agreeThat_vs_jc`,
  `jc_not_realised`, `not_jc_iff`, `snapshot_padoa`, `necessary_alignment_noncoincident`,
  `necessary_jc_restricted_noncoincident`, `trichotomy`, `concord_not_monotone`,
  `committed_breaks_concord`, `committed_not_jc`, `tsR_iff_clean`, `rule_padoa`, `runR_univ`,
  `runR_inert`, `generative_iff`, `tsorig_iff`, `beginningless_not_orig`, `g_inert`, `bridge_padoa`,
  `no_bootstrap`, `push_reflects_iff_injective`, `jc_pull_iff`, `robust_agree_iff_finest`,
  `robust_disagree_iff_coarsest`, `about_within_independent`, `comparable_unit`, `origin_idle`,
  `grain_matters`, `role_from_law`, `role_underdetermined_without_divergence`,
  `role_not_from_material`, `guidesG_rescale`, `thrAgree_rescale`, `agreeDeg_common_scale_iff`,
  `common_graded_not_ordinal`, `sumBest_affine`, `sumBest_not_scale`, `moreIntense_not_scale`,
  `agreeDeg_iff_overlap`, `agreeDeg_iff_maximin`, `graded_restraint_not_monotone`,
  `no_space_records_all_wills`, `no_universal_profile_space`, `nonNarrowing_iff_abides`,
  `covenant_abides`, `closed_le_iff_abides`, `end_needs_narrowing`, `sinc_eq_ext_fold`,
  `no_private_extinction`, `cont_private_extinction`, `sinc_private_padoa`, `ext_attitude_invariant`,
  `ext_claim_of_record`, `bridge_ext`, `bridge_sinc`, `claim_iff_bound`, `traj_iff`, `scenarios`,
  `defect_vs_insincerity`, `collapse_iff`, `fi_special`, `hysteresis_padoa`, `tn_padoa`,
  `ts_reachable_iff`, `override_eq_extinguish_iff`, `inception_invalid`, `laws_iff_frame`,
  `neutral_exists_iff`, `self_enforcing_iff`, `agreementSet_neutral`,
  `disagreement_is_uniform_overlap`, `overlap_not_from_sameness`, `agr_relabel`,
  `pair_endures_not_persistence_free`, `famK_not_principal`, `lift_not_overlap`, `give_vs_take`,
  `p1a_padoa`, `p3_padoa`, `p5_padoa`, `will_not_from_evaluation`.

---

## Findings

### A1. Appendix A and §8.5 describe the repo as unrepaired, but the same commit repaired it. **Blocking**
*Location:* SYNTHESIS Appendix A (preface and items 1–5, 7–10); §8.5 (F5(a) "checked: still present",
F7 "checked: unchanged"); §5.3, row 25.THM1 ("still present").
*Evidence:* commit bf07b09 (stage 102) changed DEPENDENCIES (header now "stage 101"; Hohfeld row "no
THM5–6"; A7 carries 99.REV1; P6 and 81 rows carry 94.REV2; §10 has a REV 102 superseding it). It
added REV 102 markers at 93, 96, 100 and 101. 101's REV 102 is exactly the reconciliation that
Appendix item 8 says "no note states". It also edited the `will_not_from_evaluation` docstring, which
now reads "upward closure is not imposed here", and the `ts_network` docstring in Bridges.lean.
Appendix A says "reported, not repaired (no repo file was changed)". That is false. Only items 6
(DEPENDENCIES §1 still lacks rows for E, frame, validity record, power levels) and 11 remain open.
*Repair:* Rewrite Appendix A as "found and repaired in 102.REV1" (items 1–5, 7–10) vs "still open"
(6, 11). Delete "still present" from §5.3 and §8.5 F5(a). Change F7 to "theorem unchanged; docstring
now marks it immediate".

### A2. "No commitment primitive" and the six-notion independence are stated for all modes but proved only for ext and sinc. **Blocking (fork integrity)**
*Location:* SYNTHESIS §1 ("no commitment primitive is needed (101.THM7)"), §5.9 rows 101.THM1 and
101.THM7; CORE C ("Class C… No commitment primitive… the bond is N's power used validly"); CORE §4.3
row "commitment bond".
*Evidence:* only `bridge_ext` and `bridge_sinc` exist. There is no `bridge_cont`. Both carry
`hpre : ¬ N.pre` and `hn : ∀ u, ¬ Ext N w x y φ u`. Under cont the bond lapses when the intention
lapses, and 92/97's run cannot express that (it has no release). `six_realise` has
`(hm : m ≠ .cont)`, and so do `no_private_extinction` and `promiser_cannot_exit`. Read mode-generally,
the claims silently adopt the non-cont branches.
*Repair:* State 101.THM7 as "no commitment primitive under ext and sinc, from a clean start
(¬pre), without extinguishing events. Under cont the bond is the run plus an intention-tracking
lapse, which no bridge covers." Add "(ext, sinc)" to the 101.THM1 row. Add a CORE §6 item: cont has
no bridge to N.

### A3. The binding norm is presented as something both T_S and T_N rely on, and as unconditional. **Blocking (fork integrity; PHIL presented as proved)**
*Location:* SYNTHESIS §1, normative bullet ("Stage 97 made explicit what both rely on: a binding
rule… The power is not derivable… Every grounding route ends in one explicit unconferred element");
§8.1 row 94.F2; GLOSSARY "Binding norm" ("Nothing binds without it").
*Evidence:*
- Under T_N(obl) an obligation binds with no self-binding rule at all. Scratch theorem
  `audit_tn_binds_without_rule` (Audit2.lean, compiles) gives, for every `ac` and every t,
  `⟨false, true, true, .indep⟩ ∈ (runR ac (fun _ => ∅) tnDuty (fun _ => .noop) t).duty`. So
  "both rely on" holds only for **created** obligations, and the GLOSSARY entry is false on the T_N
  branch.
- "Every grounding route ends in one unconferred element" is in Lean only as `g_inert`, for the one
  grounding model built (grant, adopt, bridge `cv`), and as `no_bootstrap`. `no_bootstrap` is
  immediate: its hypothesis `hlaw : ∀ s a, stp s a ≠ s → (held s).Nonempty` *is* 97.PHIL2's modelling
  law. 97 itself says this is "a mathematical necessity within the model, not a philosophical
  necessity". The overview and §8.1 drop that qualification. ("not derivable from acts and
  attitudes" rests on `rule_padoa`, which is nearly by construction.)

*Repair:* In §1: "T_S and T_N both need a binding rule for **new** obligations; T_N(obl) also has
uncreated ones that need none." Add "within models where every normative change exercises a held
power (97.PHIL2), and for the conferral and convention routes modelled" to §1 and §8.1. GLOSSARY:
"No obligation is *created* without it."

### A4. The primitive table's evidence column overstates independence, and the "seventeen independent data" count is not well-defined. **Blocking (core definition)**
*Location:* CORE §4.1, §7 ("about seventeen independent data… three stipulated laws"); CORE §2 L
("one of the three places", while §5 lists five and §4.2 seven); SYNTHESIS §4.1, §7.
*Evidence, primitive by primitive (task 2):*

| Primitive | Cited evidence | Verdict |
|---|---|---|
| P1a, P1b, P2 (choice, types), P3 | `Consolidate.*_padoa` over the free product `Prim` (fields `poss, actual, course, ch, ty, info, will, eval, val`, no coherence laws) | **definitional only** (acknowledged) |
| P1b clock | `Commitment.strangers_model` | not a Padoa pair (agreement now, not later). No evidence for the clock |
| P4a / P4b | `will_not_from_evaluation`, `evaluation_not_from_will`: models are `(Bool → ℕ) × Set Bool` | **definitional only**. Real content is only `restraint_not_threshold` (a hypothesis-relative non-monotonicity) |
| graded will | `graded_will_not_from_evaluation`: models `(Bool → ℕ) × GradedWill` | **definitional**, but tagged "general" (see A6) |
| P5 | `p5_padoa` varies `val`, the sentence-to-set map | **definitional, and mis-targeted.** It shows a *naming* map is free, not that propositions-as-sets are a primitive (they are just `Set H`) |
| plausibility | none | no evidence; counted anyway |
| frame | `grain_matters`, `push_reflects_iff_injective` | shows that the verdict *depends on* the grain, not that the grain is not definable from other data. **Definitional** (it is a parameter by fiat) |
| P6 | `kept_not_definable_from_slices` (by construction), `disclosure_breaks_criteria`, `pair_endures_not_persistence_free` | **real**: the only primitive with a substantive non-definability result (relative to criterion c′ in a toy model) |
| P4ˢ | `shared_padoa` (by construction), `hysteresis_padoa`, `wsel_irreducible` (near by construction) | partly real: hysteresis shows history-dependence. Exists only under F-S |
| R₀ / P7 | `tn_padoa`, `indep_not_determined`, `natural_power_any_rule` | **definitional**: `eff` never produces `.indep`, so unreachability of an `indep` bond is by construction (`reachability_is_tag`). `natural_power_any_rule` is not a Padoa pair |
| direction (T_N) | `tn_direction_padoa` | definitional |
| validity record | `defect_vs_insincerity`, `sinc_eq_ext_fold` | `defect_vs_insincerity` separates two free fields (definitional). `sinc_eq_ext_fold` is a **reduction**, i.e. evidence of folding, not of independence |
| acceptance flags | `acceptance_padoa`, `procedure_padoa` | definitional (the flags are parameters of `eff`) |
| power levels | `natural_delegation_ungrounded` | not independence evidence: it shows groundedness depends on R₀ |
| common scale | `common_graded_not_ordinal`, `degree_needs_common_scale` | real but elementary: orderings do not fix the common graded set. The scale is extra data by definition |

The count of 17 mixes branch-conditional items (P4ˢ, direction, R₀) with unevidenced ones
(plausibility) and a hypothesis (common scale). It also omits data that SYNTHESIS §4.2 lists as free:
response map (J3′), reciprocal rules, rivalry and actor, binding mode, `rv`, `pre`, update law,
revision record, choice record, protocol. The law count is three in §7, five in §5 and seven in §4.2.
*Repair:* Add a column "evidence kind" to CORE §4.1: definitional / substantive / none / not a
Padoa pair. Drop "independent" from §7, or say "about N free data, of which only P6 (and partly P4ˢ
and the common scale) have non-definitional separation results". Reconcile the data list with
SYNTHESIS §4.2. Fix the law count in L, §5 and §7 to one number with a list.

### A5. 80.THM1–2 is re-tagged "substantive". The note and the Lean say immediate, and the linkage does not occur in the statement. **Major (check (g))**
*Location:* SYNTHESIS §5.4, row 80.
*Evidence:* `grand_coalition_iff (R) (f) : CoalitionDMOn R f Set.univ ↔ ∃ P ∈ R, ∃ Q ∈ R, f P ≠ f Q`.
Its docstring reads "Immediate, and linkage plays no role". Note 80 tags THM1–2 "[general;
immediate]". In the same table, 75.THM1 `determinate_standard_not_neutral … := no_neutral_resolute
std` is a one-line restatement tagged "substantive".
*Repair:* Tag both rows [immediate]. Say that "among necessarily linked wills" is carried by
`no_differenceMakerOn_of_linked`, not by `grand_coalition_iff`.

### A6. Free-product Padoa pairs tagged "general". **Major (check (d))**
*Location:* SYNTHESIS §5.3, row 95.THM2; §7, row "graded will".
*Evidence:* `graded_will_not_from_evaluation : ¬ ∃ F : (Bool → ℕ) → GradedWill Bool ℕ, ∀ m : (Bool → ℕ)
× GradedWill Bool ℕ, m.2 = F m.1`. This is the same construction as `will_not_from_evaluation`, which
the same documents tag "by construction".
*Repair:* Tag it [by construction].

### A7. "iff" where the Lean has one direction plus a single counterexample. **Minor**
*Location:* SYNTHESIS §5.10, 100.THM2 ("preserves it iff q is surjective").
*Evidence:* `jc_pull_iff (hq : Surjective q)` gives ⇐. `jc_pull_not_surj` is a single instance
(`Unit → Bool`). The general converse is true but absent. It is proved in scratch as
`audit_pull_preserves_imp_surj` (Audit.lean).
*Repair:* Add the converse lemma, or reword as "preserves it when q is surjective; can fail
otherwise".

### A8. Dropped hypotheses. **Minor**
*Location and evidence:*
- §5.10, §6 (reading-mode row), CORE F ("for saturated wills the readings coincide"):
  `inner_eq_push_of_saturated` requires `hq : Function.Surjective q`. Without it the claim is false.
  `audit_saturated_needs_surj` gives the saturated `∅` under `Unit → Bool` with inner ≠ push.
- §2, R2 `jc_univ` needs `[Nonempty X]` (`audit_jc_univ_needs_nonempty`).
- §3.2, `knownFit_realised` needs `[Nonempty ι]`.
- §5.4, 17.THM1 and 75.THM1 need `[Nontrivial X]`.
- §5.10, 100.THM8: "for almost any profile". `grain_manufactures_concord` needs `[Nonempty ι]`,
  coherent wills **and** `SharedStance P`.
- §5.2, row 49: stated as if general under "p-belief". `PBelief` is the specific ε-lossy messenger
  model (Rubinstein-type cells), and `no_interdependentP_general` assumes intentions formed after the
  first message (`hX : ∀ i, X i ⊆ {n | 1 ≤ n}`).
- §5.5, 58.THM1 "set-wills": `Commitment.covenant_endures` is over `Finset`. The set version is
  `AgreementLayers.covenant_endures`, an unqualified duplicate name.

*Repair:* Restore each hypothesis. Qualify the duplicate name.

### A9. A citation used as evidence where its statement does not contain the distinction. **Minor (check (g))**
*Location:* CORE §4.2, row "frame given, not agreed"; SYNTHESIS §5.10, 100.THM14–16 tagged "general".
*Evidence:* `no_infinite_descent (t : ℕ → ℕ) : ¬ ∀ n, t (n+1) < t n` is the well-foundedness of ℕ.
No frame occurs in it. `grounded_of_prior` is the same fact over an abstract `est : ℕ → Bool`.
*Repair:* Tag both [immediate: well-foundedness of ℕ]. Say that the frame content is in the reading
of `est`.

### A10. Other untagged definitional items. **Minor**
- §3.3 tags the block "[models; general]". `abstention_is_neutrality` holds because `withAbstention
  Q := fun i => (Q i).getD univ` *defines* abstention as `univ`. Tag it [by definition].
- §6, T_S/T_N "where they agree": `Collective.ts_le_tn` follows from the `Legit` table ("This table
  is a definition"), since T_N's table is T_S's plus `.indep`. Tag it [by definition]. This also
  records that T_N is modelled as an extension of T_S.
- §5.7, `fi_no_departure` "general": it is one unfolding plus `fi_special`. Tag [immediate].
- §5.10, `pull_subset_iff_inner` "substantive": a three-line Galois half. Tag [immediate].
- §5.2, 27.THM2 ("no least sufficient information") cites only `sufficient_iff`. The witnesses are
  `sufficient_is0`, `sufficient_is2`, `insufficient_nothing` (a model).

### A11. CORE restates 97's T_S line more cleanly than the Lean supports. **Minor**
*Location:* CORE §5.2 ("T_S excludes uncreated obligations and uncreated powers **over others**").
*Evidence:* `tsR_iff_clean : (∀ h, TSR ac E R0 h) ↔ R0.duty = ∅ ∧ R0.pow = ∅`. `pow : Set (ι × ι)`
includes pairs (p, p), so T_S also excludes uncreated self-procedure powers. 97's doubt records this,
and SYNTHESIS §8.3 carries it. CORE does not.
*Repair:* Add the 97 doubt in CORE §5.2.

### A12. "Frame given" is adopted as a law, although it is forced only on well-founded time. **Major (fork integrity)**
*Location:* CORE §4.2, row "frame given, not agreed"; CORE F assumptions; SYNTHESIS §4.3 last row.
*Evidence:* the no-regress result is ℕ-only. 100's own REV 102 says "on ℤ-time (59, 97.THM5) an
ungrounded tower of frames is consistent". ℤ-time is a supported variation elsewhere (59.THM2, T_S on
ℤ in 97.THM5). So "requiring agreed frames regresses" holds on one time branch only. The law column
treats it as settled.
*Repair:* Mark it conditional on well-founded time, and record the ℤ alternative (a beginningless
tower of agreed frames) as a kept variation in SYNTHESIS §6.

### A13. The power-exercise law is an unmodelled branch, not a kept fork. **Major (fork integrity, acknowledged)**
*Location:* CORE N assumptions, §4.2, §5.4; SYNTHESIS §4.3.
*Evidence:* 97.PHIL2 says "a theory of intrinsically binding promises rejects it". All N results,
and A3's grounding claim, sit on the power-exercise branch only. No model of intrinsic binding
exists. The text acknowledges this, so it is not silent. But under the user's rule it should appear
as a fork with one branch unmodelled, not as an assumption of N.
*Repair:* Add a row to SYNTHESIS §6: "power-exercise law vs intrinsic binding: only the first
modelled; every N result conditional". In CORE N, class C should name it.

### A14. Smaller silent branch choices. **Minor**
- **Infinitely many parties.** `JointConsistent` is full intersection for any ι. The challenge
  recorded three candidate definitions (full intersection, every finite subgroup, ultrafilter-many)
  and asked that A4/A8 "say the choice is unmade". SYNTHESIS A4 says only "fails for infinitely
  many". *Repair:* record it as a definitional fork (24.OPEN1) in §6 or A4.
- **Reading mode.** §6 labels outer "(current default)", and `trichotomy` is tagged [general]
  although `AgreeOn` uses the outer reading. Since 100.Q1 is open, say "outer (used by 98's
  `AgreeOn`)" and tag `trichotomy` "outer reading".
- **Fork vocabularies.** DEPENDENCIES P4ˢ uses I1–I6 / T-DW ("needed under I3–I6 with T-DW").
  SYNTHESIS/CORE use F-S/F-I. No bridge is stated.

### A15. Completeness: what the core cannot state (task 3). **Major, non-blocking**
| Question | Statable? | Results | Threat |
|---|---|---|---|
| Uncertainty about others' wills vs about outcomes | Yes: profiles and outcomes indexed by Ω; `EachKnowsJC`, `CommonKnowsJC`, `KnowsWill`, `KnownFit` | 33, 35, 43, 46, 49, `p3_padoa` | none |
| Infinitely many parties | Yes, as full intersection only | boundaries (24.REV1, 31.REV1, 50, 28.REV5) | definitional fork unrecorded (A14) |
| Self-referential ("we agree that we agree") | Yes at depth 1: φ = {h ∣ JC at h} is a set of histories; CK of JC exists | `CommonKnowsJC`; Cantor (82.THM4, 95.THM6); fixed points 96.THM7–8 | frontier already recorded (§9) |
| **Changing parties (fission, fusion, entry, exit, successors)** | **No.** Persistence is `Equiv.Perm ι` per time, ι is fixed in every component (T, P, J, N, C), and absent members can only be faked as neutral wills (`abstention_is_neutrality`). Inheritance of bonds by successors, or a covenant with later generations, cannot be written | none (81.OPEN1, class E) | **Real expressive limit.** SYNTHESIS §9 says it threatens P only, but J (`Wof` over fixed ι) and N (bearer : ι) are equally fixed. CORE §6 does not list it |
| "Agree with" (endorsement) | Partly: a will conditioned on another's will (`conditioned_on_other_is_graph`) | none | recorded open (98); no new deficiency |
| **Agreement on facts (doxastic) vs on wills/norms** | Partly. JC is attitude-blind (`jc_iff_jointlySatisfiable`), so JC of belief sets is statable, and will-equality gives Aumann-style "same posterior". But R's components and Agr_that are defined on **wills**. 09.REM2 (Aumann) is a remark only. Agreement *about* a norm (each party's view of what E or R₀ is) has no formal object; N models norms, not attitudes toward them | none in Lean | **Scope gap, unstated.** The documents never say that "agreement" means practical (will) agreement. Stage 00 asked about "a stance" |
| Grounds or reasons ("agree for different reasons", spurious unanimity) | No. Wills are primitive, not derived from belief + evaluation, so "same outcome, opposite reasons" has no object. J6 sources and J3′ cover *why the wills match* only in the difference-making sense | none | minor; related to the open J6 item |
| Partial / approximate (metric outcome spaces) | Partly. JC of ε-enlargements is expressible over W. But the frame's grain is a **map** q, so a non-transitive tolerance ("close enough") is not a grain. No degree of distance between wills | none | minor; an E item |
| Process vs state | Partly. Trajectories (T), `end_needs_narrowing`, restoration; 05.OPEN1 (communication) open | 58, 07.THM3 | none foundational |

*Verdict on task 3:* no deficiency forces new exploration under the plan's rule. Two scope
statements are missing and must be written down: (i) fixed populations as an explicit expressive
boundary of P, J, N and C (not only P); (ii) "agreement" means practical agreement of wills, with
doxastic and normative-attitude agreement out of scope or reached only through the attitude-blind
root. *Repair:* add both to CORE §6 and SYNTHESIS §9. Consider reclassifying 81.OPEN1 from E to F,
since it limits four components.

### A16. Scripture claim stated universally; the source restricts it to fetched passages. **Blocking (cheap fix)**
*Location:* SYNTHESIS §10, Wording, first bullet ("No passage says 'one will'. The passages that
name a will name **two**").
*Evidence:* consolidation/scripture.md §3.1 says "No **fetched** passage says 'one will'". Read
universally, the second sentence is false even within the Father–Son passages. John 4:34 (KJV "to do
the will of him that sent me"; τὸ θέλημα τοῦ πέμψαντός με) and John 6:39–40 name one will. Also, the
edition is not named for John 5:22 δέδωκεν, nor for 17:11 and 21–22 (only 10:30 says "both
editions").
*Repair:* "No passage fetched for the log says 'one will'. Of the fetched passages, those that name a
will contrast two (John 5:30, Luke 22:42)." Name the editions for 5:22 and 17:11, 21–22.
*Otherwise sound:* the disclaimer, the KJV edition caveat, the TR/Nestle distinctions at 5:30, 14:16
and 1 John 5:7, and the treatment of the number three (nothing forced; n ≥ 3 is merely where
pairwise and joint overlap come apart).

### A17. Index inconsistencies. **Minor**
- GLOSSARY "Persistence (P6)": "Not needed to tell whether people agree" lacks 94.REV2's restriction
  to the whole group in a fixed population.
- DEPENDENCIES §1 still has no rows for E, the frame, the validity record or power levels (Appendix A
  item 6, still true).
- README.md and notes/README still send readers to `57-synthesis.md` ("start here"), not to
  SYNTHESIS.md/CORE.md.
- CORE N lists the validity record as an N assumption, but it lives only in `AttitudeBond`
  (component C), while C → N. The "acyclic" claim holds only because this edge is not drawn (CORE
  §6.2 concedes the record does not sit in one component).
- SYNTHESIS title "after stage 101" in a stage-102 document. Harmless, but say "stage 102 (covers
  00–101)".

### A18. Overview PHIL lines checked and found adequately hedged. **No finding**
The will/evaluation split ("given the stipulated act law"), the frame ("explicit, deferred
assumption"), the forks paragraph, the commitment fork ("the user's stated inclination is ext; all
three are kept") and §9's "argued, not proved" are worded correctly. A3 is the exception.

---

## Verdict

**The theory survives as a candidate for a provisional, versioned foundational release, conditional
on five blocking repairs.** No cited theorem is missing. No Lean statement is contradicted by the
prose in a way that changes a mathematical conclusion: every overstatement found is a dropped
hypothesis, a one-directional "iff" whose converse is true (proved in scratch), or a strength tag.
The forks are kept almost everywhere. The two leaks (cont in A2; T_N in A3) are wording-level and
repairable without new mathematics.

**Blocking (fix before release):**
- A1: stale "unrepaired" claims in Appendix A and §8.5.
- A2: "no commitment primitive" and six-notion independence restricted to ext/sinc.
- A3: the binding norm is not relied on by T_N's uncreated obligations; restore 97.PHIL2's
  within-model qualification in the overview, §8.1 and the GLOSSARY.
- A4: the primitive table's evidence kinds and the counts of data and laws.
- A16: the Scripture "no passage" scope.

**Non-blocking (record and release):**
- major: A5, A6 (tags), A12, A13 (fork records), A15 (two scope statements; fixed population as a
  limit of P, J, N, C);
- minor: A7–A11, A14, A17.

**Summary.** The library is clean and fully consistent with the citations by name. The synthesis's
mathematics is faithful in substance, but its strength tags drift upward in a few rows. The core's
claim of "irreducible primitives" is honest about P1–P5 and less so elsewhere. Apart from
persistence (P6), and partly the joint will and the common scale, every primitive's irreducibility
is definitional (a free parameter) or rests on evidence that is not a Padoa pair. That is acceptable
for a release only if the table says so row by row. No foundational deficiency requiring new
exploration was found. The fixed-population assumption and the will-only scope of "agreement" must
be stated as boundaries of the release.
