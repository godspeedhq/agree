# 109 — Audit of 108, repairs, ability and coercion from agency, the changing-parties matrix

*Stage 109. Date: 2026-12-12. Consolidation. The adversarial audit of stages 104–108
([consolidation/audit-108.md](consolidation/audit-108.md)) found 9 blocking and 24 non-blocking
problems. This stage records the repairs as labelled revisions (109.REV1–13), carries out the two
pieces of missing work the audit identified (capacity and coercion tested against B, audit B4; the
full 7 × 7 matrix for changing parties, audit B8), and classifies every recorded open question
(audit B7; [consolidation/open-classification.md](consolidation/open-classification.md)). *[REV 110.REV9: 213 genuine labels (the table's 214 includes the pseudo-label 06.OPEN-note); 109.OPEN1–5 are classified in 110.]* Lean: new
`ValidityAgency.lean` and `MembershipMatrix.lean`; theorems added to `ValidityConditions.lean` and
`Membership.lean` (one conjunct of `inheritance_needs_assumption` replaced, name kept). 70 modules,
1423 theorems, standard axioms only. The two new studies are by independent agents, scrutinised at
integration.*

## Plain-language summary

The audit checked about 150 theorem statements against the prose. The Lean was sound. The problems
were in what the prose made of it, and in two pieces of work that were asked for and not done.

**What changed in the verdict.**
- **Changing parties did need a correction to the foundation, a small one.** Stage 108 said no
  foundational correction was needed. But the record of who is present at each time is a new datum:
  nothing in the wills or acts carries it. The user made changing parties a target, so the datum is
  needed, and adding it to the list of primitives is, by 108's own test, a necessary foundational
  correction. It is minimal: one datum, used only when membership changes; no law changes; nothing
  proved before becomes false (a fixed membership is "everyone is always present").
- **Understanding is a reading, not a derivation.** "Ade understood his promise" *can* be read as "Ade
  knew what it committed him to". The model sets the understanding field to that reading; it does
  not show the field must equal it. Whether to adopt that reading stays an open choice.
- **Capacity, read as ability, is derived from agency.** *[REV 110.REV1: overstated: it is expressible in agency given a map from histories to outcomes, which CORE lacks; an extension, with derived results over it.]* Stage 106 built a small new structure for
  "able to bring it about". It is the existing notion of agency in another form: some option the
  promiser can actually choose guarantees the content. So capacity as ability is derived, not an
  extension.
- **Coercion is mostly derived, except for one thing.** *[REV 110.REV2: overstated: it is definable over agency given an outcome map, an acceptable set (not formally tied to the will), a refusal cell and a baseline; an extension, with derived results over it.]* "Refusing was unacceptable", and "another
  party's choice made it so", both follow from agency and the will. What does not follow is the
  **baseline**: what the other party *would otherwise* have done. A gunman who could have held back
  and a passer-by who could have given a gift look the same in the structure. Only a baseline tells
  restraint (owed) from a gift (not owed). That baseline is free, and choosing it is a normative
  question.
- **The heir-rule claim was too strong.** "A choice of succession rule arises only at splits" holds
  only for rules that always pass obligations on. If extinction is allowed, whether to carry or
  extinguish is a choice at every succession, mergers included.

**What was completed.**
- The full matrix of seven cases (join, leave, absence, ceasing to exist, split, merge, role change)
  against seven consequences (identity, agreement, authority, knowledge, entitlement, obligation,
  commitment): 49 cells, of which 28 are proved in Lean, 16 hold by construction, 1 is argued and 4
  are open. *[REV 110.REV6: recount: 27 cite a Lean theorem with case-specific content, 17 hold by construction (7/obligation moves to [bc]); of the 27, four (2/obligation, 1/entitlement, 5/commitment, 6/entitlement) are by construction in their case-specific part.]*
- Every recorded open label (214) and every item of SYNTHESIS §8 is classified with the five codes.

**Examples.** A dead promisee's claim persists for ever, because nobody can release it (109.THM9 below).
A dead promiser's debt can still be discharged by an outcome, because in the model fulfilment is an
outcome, not the promiser's act (109.CEX4). Joining a group can destroy its common knowledge
(`ck_join_fails`). When a partnership owed by two holders merges, the merged holder holds both claims
while its duties may conflict.

## Revisions (109.REV1–13)

- **109.REV1 (audit B1).** The presence record is a new datum (CORE §4.1 row 19). Joining, leaving and
  absence are derived **given** it. Adding it is a **minimal necessary foundational correction** for
  the changing-parties target (108.DEF1's test). 108's headline, 108.ARG1 and its "assumptions do not
  grow" are withdrawn in that respect; 107's "no new primitive" is restricted to agreement at a
  time. Role assignment and membership duty are data too: IE, with results over them by construction.
  Markers in 81, 107, 108; CORE, SYNTHESIS and DEPENDENCIES updated.
- **109.REV2 (B2).** Understanding admits a reading as knowledge of the content, set by construction
  (`und_derived`); its consequences are DP; its adoption is UPC (106.OPEN1). Markers in 106, 108, 101;
  CORE §2 C, §4.1 row 15, §4.3, §6.
- **109.REV3 (B3).** `coercion_not_from_freedoms` and `coerced_with_all_freedoms` hold by construction
  (`Coerced` does not read 34's data). CORE no longer counts the validity record among genuine
  separations. 106's "two further data" reads three; the needy borrower fails two conditions.
- **109.REV4 (B4).** Capacity and coercion tested against B: §A below.
- **109.REV5 (B5).** The heir-rule choice arises exactly at splits **among total rules**; with
  extinction admitted, at every non-empty succession (109.THM5, CEX3).
- **109.REV6 (B6, N6).** `adequate_preserves_verdict` and the coincidence results need a surjective
  grain and at least one party; restored in 105, CORE, SYNTHESIS and the glossary.
- **109.REV7 (B7).** 108's claim to classify "every question" is restricted; the full table is in
  consolidation/open-classification.md.
- **109.REV8 (B8).** The 7 × 7 matrix: §B below.
- **109.REV9 (B9).** The 101 REV marker's summary of 101.Q4 was inverted; corrected by a further marker.
- **109.REV10 (N1, N5, N13, N15, N16).** Label errors: 104.THM8 → THM9 in 104's summary; 105.THM4 does
  not exist (read THM1–3); 99.THM5 → 99.THM4 in 108; the labels "104.REV1"–"107.REV1" used in markers
  in 81, 95, 99, 100 and 101 were never defined and now read "REV at 104" etc.; 81's marker cites
  107.CEX5′; "THM8′" in 107 is not a label.
- **109.REV11 (N2).** "S2 ⇒ S3 only for c ≥ 0" is sufficient, not necessary: it fails for every c < 0
  with at least two parties, and with one party S2 and S3 coincide.
- **109.REV12 (N3, N4, N9, N19, N20).** Tags: CEX1–2 of 104 are ✓L; `anchorStrong_ordinal` and
  `cap_power_idle` are near-immediate or immediate; `inheritance_needs_assumption`'s tautological
  conjunct is replaced (now: party 1 absent at 0 and present at 1); the death clause of `orphan_bond`
  is by construction.
- **109.REV13 (N7, N8, N10–N12, N14, N17, N18, N21–N24).** 105.THM7 with one admissible reading does not
  separate (a) from (b); "every law of the core" in 106 means `CoreLaws`; `cap_power_vs_ability` now
  carries the power-vs-ability contrast; the `und_private` docstring says promiser; 108's standing
  check misattributed `m ≠ .cont`; misclassifications in 105, 107, 108 split or corrected; 107.THM8's
  hypothesis `hR` restored; `stay` records only stayers (109.THM4); SYNTHESIS §6 rows on continuity and
  assessment corrected; DEPENDENCIES gains §4 rows for 104–107; CORE notes that successor inheritance
  is not formalised; decidability in the computability sense is not addressed.

## A. Capacity and coercion from agency (audit B4)

Lean: `lean/Agree/ValidityAgency.lean` (new, integration layer); docstring repairs and one added
theorem in `lean/Agree/ValidityConditions.lean`. Repairs audit findings B3, B4, N9, N10, N11, N24
and the B2 docstring.

### Plain summary

106 gave capacity read as ability its own small structure (`Ability`: options and the outcomes
each leaves open). That structure is already in component B. A promiser's options at the moment
of the act are the cells of its choice partition. "Able to see to φ" is B's guarantee: some cell
the promiser can actually choose contains only histories whose outcome is in φ. The two notions
agree exactly *[REV 110.REV11: for abilities whose options all have results, `ability_representable_iff`]*. One thing is needed to connect them: a map from histories to outcomes, because the
promise's content is a set of outcomes and B speaks of histories. That map is not a validity
datum. Any check of fulfilment on B's histories needs it. So capacity as ability is derived from B. *[REV 110.REV1: by 108.DEF1, DP needs no new datum of any layer; the map, and a B moment for the act, are not in CORE. Class: IE + DP over it.]*

Coercion goes most of the way. Take the promiser's cells (accept or refuse), another agent's
cells, the outcome of each history, and the outcomes the promiser finds acceptable (read from its
will). From these, "refusing is acceptable given what the other chose" is computed *[REV 110.REV2: the acceptable set `ok` is a free argument, not tied to W in Lean; the refusal cell and the outcome map are free too; attribution is defined in `toCoGround` and read back (by construction)]*. Then:
- 106's datum "refusing is unacceptable as things are" is computed;
- 106's "refusing would have been acceptable" is computed, once we say what the other agent
  would otherwise have done;
- 106's attribution datum ("the change was due to another") is not needed at all. It follows
  from the other two.

One datum remains: which of the other agent's options counts as the baseline. A gunman and a
passer-by who could have given a gift but did not have the same shape in B and W. In each case,
had the other chosen differently, refusing would have been acceptable. They differ only in
whether that other choice is the baseline (the gunman's restraint) or a favour (the gift).
Taking "any alternative" as the baseline counts the non-donor as a coercer. So the baseline is a
further datum, and plausibly a normative one. The intervention structure of 80 (`Mech`,
`SurgDM`) does not supply it: its difference-making is existential, like the reading that
over-generates.

### Results

**109.DEF1.** ✓L
- `AbleB ch i out φ`: some real cell of `i` guarantees (14.THM5's `Guarantees`) that the
  history's outcome `out h` lies in φ. Same shape as `Consolidate.CanEnsure`.
- `abilityOf ch i out`: options = the real cells of `i`; results of a cell = the outcomes of its
  histories.
- `RefuseOk ch out ok p Kr j Kj`: some history has `p` refusing (cell `Kr`) with `j` in `Kj`, and
  all such histories have outcomes in `ok`. `ok` is read from the will W (for instance the
  first-order will `w.L p t`).
- `CoercedB … Kb h₁`: `j`'s actual cell is not the baseline `Kb`; refusing is acceptable at
  `Kb`; refusing is not acceptable at `j`'s actual cell. `CoercedE`: the same with "some cell" for
  the baseline. `toCoGround` computes 106's three coercion data from these.

**109.THM1a (`canSee_abilityOf`) [general; immediate].** ✓L From any choice structure, the
induced `Ability` sees to exactly what B's agent can ensure. *Derived mathematical property.*

**109.THM1b (`not_ableB_empty`, `canSee_of_empty_option`, `canSee_iff_ableB`,
`ability_representable_iff`) [general; small].** ✓L An `Ability` is a one-agent choice
structure with the same verdicts exactly when every available option has some result. An option
with no result sees to every content, even the empty one, which no real cell can guarantee. Such
an option is an artefact of 106's structure (an option that leads nowhere), not a real ability.
Induced abilities never have one (`abilityOf_nonempty`). *Derived mathematical property.*

**109.THM1c (`bound_iff_ableB`) [general; by construction of the capacity field].** ✓L With
capacity read as B's ability, the bond in 106's one-act model follows B's guarantee exactly.

**109.THM1d (`unable_of_preventable`) [general; inherited from 14.THM5].** ✓L Under independence
of agents, a promiser lacks capacity for any content another agent can prevent. This comes free
from B. 106's `Ability` could not state it, since it has no other agents. *Derived mathematical
property.*

**109.THM2a (`coerced_toCoGround`) [general; immediate].** ✓L 106's `Coerced`, on the ground
computed from B, W and a baseline, is `CoercedB`.

**109.THM2b (`coercedB_iff`) [general; immediate].** ✓L On B, the attribution conjunct is
redundant: if refusing is acceptable at the baseline and not as things are, the other agent's
actual cell already differs from the baseline. *Derived mathematical property.*

**109.THM2c (`coercedB_dm`, `not_coercedB_of_no_dm`) [general; immediate].** ✓L Coercion implies
that the other agent's choice makes a difference to whether refusing is acceptable. Where no
choice of the other does so (a flood, the needy borrower's need), no baseline yields coercion.
This is the content of 106's attribution datum, now derived. *Derived mathematical property.*

**109.THM2d (`coercedE_iff`) [general; immediate].** ✓L The existential reading is coercion under
some baseline.

**109.CEX1 (`baseline_free`) [model; substantive (small)]** *[REV 110.REV5: [by construction]: the baseline is an unconstrained argument; that the two cases are the gunman and the non-donor is argued]*. ✓L A Padoa pair for the baseline.
One moment, one outcome map, one set of acceptable outcomes and one actual history (the promiser
accepts; the other chose `false`), with the freedom field fixed. With baseline `true` (the other's
`false` is a threat), the promiser is coerced and not bound. With baseline `false` (the other's
`true` is a gift it need not give), the promiser is not coerced and is bound. The existential
reading counts both as coercion. So the baseline is not definable from B, W and the outcome map.
*Independent extension* (one datum: a baseline cell for the other agent).

**109.ARG1 (the baseline is normative).** The gunman and the non-donor differ only in which of
the other's options is the baseline. The natural account is that the baseline is what the other
was entitled, or expected, to do. That reads it from the normative layer (the other's rights and
duties), not from agency. Whether to read it that way, or to keep it as a free datum, is an
*unresolved philosophical choice*. 80's `SurgDM` quantifies over all surgeries, so it gives the
existential reading, not a baseline.

**109.ARG2 (coercion and 34's freedoms) [repair of 106.THM5c, CEX6].** `coercion_not_from_freedoms`
and `coerced_with_all_freedoms` hold *by construction*: `Coerced` never reads the freedom field.
Relative to 34's data, coercion is a free field. The non-derivability is definitional, not a
separation result, and "the gunman's victim has every freedom" is argued. 109 replaces the
argument with a better account: coercion is not about the promiser's freedoms but about another
agent's choice and a baseline. *Necessary foundational correction* (of a classification).

**109.THM3 (`cap_power_vs_ability`) [model; immediate] (repairs N10).** ✓L One holder of the
self-binding power that cannot see to the content: bound when capacity is read as power, not
bound when it is read as ability. `cap_ability_reading`'s third conjunct shows only the
power-reading verdict. Its docstring now says so and points here.

### Docstring repairs (no statements changed)

- `cap_power_idle` (N9): [immediate]. `Creates` already requires `x ∈ N.E t`.
- `und_private` (N11): "private to the promiser", not the promisee.
- `und_derived` (B2): `Wund` sets the field to `decide (UndK …)`. The theorem reads it back. It is
  a definable reading *by construction*, and adopting it is an unresolved choice (106.OPEN1).
- `coercion_not_from_freedoms`, `coerced_with_all_freedoms` (B3): [by construction]. `CoGround`
  adds three data, not two. The needy borrower fails two conjuncts.

### Decidability (N24)

The user's decision asked that validity be "not always decidable or observable". Observability is
treated (`validity_unobservable`: no party's information settles validity, while the bond is
fixed state by state). In the sense "settled by some party's information", decidability is the
same as observability, and that result covers it. In the computability sense, decidability is not
addressed. All models are finite and Boolean, so there is nothing to show there. This stays open
if the user meant the computability sense.

### Verdicts

| condition | verdict | class |
|---|---|---|
| capacity as power | redundant with E (`cap_power_idle`, immediate) | derived mathematical property |
| capacity as ability | derived from B's choice partitions; the content link `out : H → X` is needed (not a validity datum) | derived mathematical property (corrects 106's IE) *[REV 110.REV1: IE (outcome map) + DP]* |
| coercion: "refusing unacceptable now" | derived from B, W and the outcome map | derived mathematical property *[REV 110.REV2: IE (outcome map, acceptable set, refusal cell) + DP]* |
| coercion: attribution to another | derived; redundant given a baseline cell | derived mathematical property *[REV 110.REV2: by construction of `toCoGround`]* |
| coercion: counterfactual baseline | one free datum (which of the other's cells is the baseline); existential reading over-generates | independent extension; normative reading is an unresolved philosophical choice |
| understanding | a definable reading in knowledge, by construction | unresolved philosophical choice (106.OPEN1) |
| genuineness | unchanged: free data | unresolved philosophical choice |

### Standing check

- Immediate or by construction: THM1a, THM1c, THM2a–d, THM3. These are bridges and unfoldings;
  their value is that 106's new structures coincide with B's.
- Substantive (small): THM1b (exact range of the representation), CEX1.
- Inherited: THM1d (14.THM5, needs IA and at least one history).
- Doubts: `ok` is a set of acceptable outcomes, read from W only as a reading; refusal is one
  cell; the moment is a single choice point.

## B. The changing-parties matrix (audit B8)

### What is data and what is derived

The presence record `Pres`, the role assignment `Org.role`, the succession relation `R` and the
heir rules are data. They are not derived from the wills, the act record or anything else in CORE.
`MemberDuty` (presence) and `RoleAuth` (presence plus role) are defined from those data, so every
result about them holds by construction. Every result below is derived *given* those data. In
particular, "joining and leaving need no new primitive" is true only of agreement at a single time
(`jcon_iff_fill`). Over time, the presence record carries information that the wills do not, and it
enters as a new datum (audit B1). By 108.DEF1's own test, adding it to CORE's primitive list for
variable-population targets meets the definition of a necessary foundational correction. This
section records that the record is data; the classification is settled in 109.REV1 (a minimal necessary foundational correction).

Ceasing to exist is not represented as such. Stage 109 defines `Dead Pres w i t`: i is absent from
t on and performs no act from t on. So anything proved about the dead holds for any party that is
permanently absent and permanently silent. That a dead party cannot release, revoke or fulfil by
its own act holds by construction of `Dead` (audit N20).

### The matrix

Status codes: **✓L** proved in Lean (theorem cited); **[bc]** by construction (definitional; Lean
name given where one exists); **arg** argued; **OPEN** open, with label.

| Case | Dimension | Result | Status |
|---|---|---|---|
| 1 join | identity | Joiner keeps its name. The step's succession relation does not record that anyone joined; joiners are read from `Pres`. "Who joined" is an attribution (107.PHIL1). | ✓L `stay_forgets_movers`, `stay_movers_not_recoverable` |
| 1 join | agreement | A joiner can end agreement. Agreement endures if each joiner accepts the agreed witness. An ending is diagnosed by narrowing or joining. | ✓L `join_ends_leave_creates`, `covenant_endures_pop`, `end_needs_narrowing_or_joining` |
| 1 join | authority | Joining into a role confers its authority on arrival. | [bc] `roleAuth_presence` |
| 1 join | knowledge | Common knowledge of the present group is not monotone under joining. A joiner whose partition does not distinguish the states destroys it. | ✓L `ck_join_fails` |
| 1 join | entitlement | Joining confers no claim. From a clean start, y has a claim against x only if x promised y. | ✓L `no_claim_without_act` |
| 1 join | obligation | No bond is inherited without an act. Membership duty begins at once (that half is by construction). | ✓L `no_inheritance_without_act`, `inheritance_needs_assumption` |
| 1 join | commitment | The joiner's attitudes are its own: `Intends` has no presence argument. Joining neither confers nor removes an intention. | [bc] |
| 2 leave | identity | Leaver stays in the universe. The succession relation cannot tell a leaver from a never-member. | ✓L `stay_forgets_movers` |
| 2 leave | agreement | Leaving never destroys agreement among those who remain. It can create agreement. | ✓L `jcon_anti`, `join_ends_leave_creates` |
| 2 leave | authority | Leaving ends role authority at once. | [bc] `roleAuth_presence` |
| 2 leave | knowledge | Common knowledge among those who remain survives. | ✓L `ck_subgroup` |
| 2 leave | entitlement | Claims against and by the leaver persist. A party who is absent can still release. | ✓L `departure_two_ways`, `dead_vs_left` |
| 2 leave | obligation | Bond persists. Membership duty ends (by construction). | ✓L `departure_two_ways` |
| 2 leave | commitment | Attitudes unaffected. The bond is unaffected in every mode: `Bound` has no presence argument. | [bc] `bond_role_invariant` |
| 3 absence | identity | Same record as leaving so far. "Will return" is not a function of the record. | ✓L `absence_vs_leaving_padoa` |
| 3 absence | agreement | At a time, absence is neutral presence. On return, the returner counts as a joiner in THM2c. | ✓L `jcon_iff_fill`, `end_needs_narrowing_or_joining` |
| 3 absence | authority | Role authority is suspended and the role is vacant during absence. It is restored on return. | [bc] `absence_suspends_authority` |
| 3 absence | knowledge | During absence, common knowledge among those present survives (`ck_subgroup`). On return it can fail as for a joiner (`ck_join_fails`). Learning during absence is not representable: `Common` is static. | OPEN 109.OPEN1 |
| 3 absence | entitlement | Unaffected. The absent party can still release. | ✓L `dead_vs_left` |
| 3 absence | obligation | Bonds unaffected (by construction). Membership duty lapses during absence by definition. Whether it should is 107.OPEN3. | OPEN 107.OPEN3 |
| 3 absence | commitment | Attitudes unaffected. | [bc] |
| 4 ceasing | identity | Not represented as such. `Dead` is permanent absence plus permanent silence, and cannot be told apart from a silent permanent leaver. | [bc] `Dead` |
| 4 ceasing | agreement | For agreement at a time, ceasing to exist is the same as leaving. | [bc] `jconAt_congr` |
| 4 ceasing | authority | No role authority from death on. | [bc] `dead_no_roleAuth` |
| 4 ceasing | knowledge | The dead party drops out of the group. Common knowledge among survivors persists. | ✓L `ck_subgroup` |
| 4 ceasing | entitlement | A dead promisee's claim persists for ever (ext/sinc, no permitted revocation, content not realised). Nobody can release it (by construction). This differs from leaving: a leaver can release. | ✓L `dead_claim_persists`, `dead_vs_left` |
| 4 ceasing | obligation | A dead promiser's bond persists until the promisee releases it or the content is realised. No hypothesis on revocation is needed. The bond is never fulfilled by its bearer, but it is discharged if anyone realises the content. | ✓L `dead_promiser_bond`, `dead_promiser_discharged`, `dead_never_fulfils_present` |
| 4 ceasing | commitment | The model still assigns attitudes to the dead, and nothing makes them lapse. Under cont, the dead promiser's bond survives only while that unconstrained attitude intends (`cont_needs_intent`). | OPEN 109.OPEN2 |
| 5 split | identity | Needs a succession relation (extension). Continuity is not identity. | ✓L `pInj_iff`, `collective_fission` |
| 5 split | agreement | Joint consistency carries over if each successor does not narrow some predecessor. | ✓L `covenant_step_succ` |
| 5 split | authority | `R` does not determine which successor holds the predecessor's role. The role assignment is free data. | [bc] |
| 5 split | knowledge | Successors' partitions are free data. Knowledge is not inherited, and common knowledge of a pre-split group can fail among the successors. | arg 109.ARG3 |
| 5 split | entitlement | Promisee fission. The claim needs its own heir rule. Under duplication, release by one successor versus release by all is a further choice. | ✓L `promisee_fission`, `relAny_iff_relAll_of_unique` |
| 5 split | obligation | Among total rules, a choice of heir rule arises exactly at splits. Breach is relative to the rule. | ✓L `split_rules`, `split_iff_rule_choice`, `breach_needs_rule` |
| 5 split | commitment | Successors' second-order wills need not match. The attitude has no heir rule. | ✓L `split_attitudes_diverge` |
| 6 merge | identity | Extension. The total heir rule is unique, but carry versus extinguish is still a choice. | ✓L `heir_unique`, `choice_without_split` |
| 6 merge | agreement | A conflict between two parties becomes one party's incoherence. Agreement carries over if the merged holder does not narrow one predecessor. | ✓L `agr_two_iff_merged` (81), `covenant_step_succ` |
| 6 merge | authority | One role per party per time. A merged holder cannot hold two distinct predecessor roles without sets of roles. | [bc] `roleAuth_unique` |
| 6 merge | knowledge | The merged holder's partition is unconstrained. Pooled (distributed) knowledge is a candidate (`distributed_exceeds`), not forced. | OPEN 109.OPEN3 |
| 6 merge | entitlement | Claims accumulate without conflict, while the same holder's carried duties conflict. | ✓L `merge_claims_accumulate` |
| 6 merge | obligation | Duties merge into incoherence. There is no choice among total rules. Extinction is still a choice. | ✓L `merge_conflict`, `choice_without_split` |
| 6 merge | commitment | Intending both of two disjoint duties allows only the empty first-order will. | ✓L `merged_intends_conflict` |
| 7 role | identity | Unchanged. Bonds are invariant under role assignment. | [bc] `bond_role_invariant` |
| 7 role | agreement | `JCon` has no role argument, so agreement is unchanged. | [bc] |
| 7 role | authority | Role authority moves with the role. | ✓L `role_change` |
| 7 role | knowledge | No change. Partitions belong to parties, not roles. | [bc] |
| 7 role | entitlement | Claims follow the party. | [bc] `claim_role_invariant` |
| 7 role | obligation | Bonds follow the party. Of role-attached facts, only `RoleAuth` is formalised. | ✓L `role_change`, `bond_role_invariant` |
| 7 role | commitment | Attitudes belong to the party, so they are unchanged. | [bc] |

**Overview (status by cell).**

| | identity | agreement | authority | knowledge | entitlement | obligation | commitment |
|---|---|---|---|---|---|---|---|
| 1 join | ✓L | ✓L | [bc] | ✓L | ✓L | ✓L | [bc] |
| 2 leave | ✓L | ✓L | [bc] | ✓L | ✓L | ✓L | [bc] |
| 3 absence | ✓L | ✓L | [bc] | OPEN | ✓L | OPEN | [bc] |
| 4 ceasing | [bc] | [bc] | [bc] | ✓L | ✓L | ✓L | OPEN |
| 5 split | ✓L | ✓L | [bc] | arg | ✓L | ✓L | ✓L |
| 6 merge | ✓L | ✓L | [bc] | OPEN | ✓L | ✓L | ✓L |
| 7 role | [bc] | [bc] | ✓L | [bc] | [bc] | ✓L | [bc] |

**Counts:** ✓L 28, [bc] 16, argued 1, open 4 (49 cells). Several ✓L cells rest partly on
definitions: the membership-duty halves of rows 1 and 2, and `merge_claims_accumulate`, which uses
the definition `HoldsClaimH`. Two OPEN cells have proved parts: 3/knowledge (`ck_subgroup`,
`ck_join_fails`) and 3/obligation (the bond half).

### New results

**109.THM4 (`stay_forgets_movers`) [immediate].** ✓L `stay S T = stay (S ∩ T) (S ∩ T)`.
- The succession relation of a join/leave step is the identity on the stayers.
- It does not record who joined or left. Joiners and leavers are read from `Pres`.
- This corrects the reading of `stay_pInj` and `sub_id_eq_stay` (audit N18).

*Class:* derived mathematical property.

**109.CEX2 (`stay_movers_not_recoverable`) [model].** ✓L On two parties, "0 stays and 1 joins"
and "0 stays and nobody joins" have the same succession relation and different joiners.

*Class:* derived mathematical property.

**109.THM5 (`heir_choice_iff_nonempty`, `extinct_total_iff`) [elementary].** ✓L
- Among all heir rules, total or not, two different rules lie within R iff R is nonempty. The two
  rules are "carry" (R itself) and "extinguish" (`extinct`).
- Extinction is total only when R is empty.
- Among total heir rules, a choice exists iff R has a split (`split_iff_rule_choice`, unchanged).

So "the rule choice arises exactly at splits" is true only among total rules. Once extinction is
admissible, carry versus extinguish is a choice at every succession, including merges and 81's
bijections (audit B5).

*Class:* derived mathematical property. Whether extinction is admissible is a supported model
variation.

**109.CEX3 (`choice_without_split`) [model].** ✓L
- On any permutation graph over a nonempty universe, there is no split, yet carrying and
  extinction are different heir rules.
- The same holds for the merger `mergeR`.

*Class:* derived mathematical property.

**109.THM6 (`jconAt_congr`) [immediate; by construction].** ✓L Present-group agreement at t
depends only on `Pres t` and the present parties' wills at t. For agreement at a time, leaving,
absence and ceasing to exist are the same event.

*Class:* derived mathematical property.

**109.THM7 (`dead_promiser_bond`) [general; from 101.THM9]** *[REV 110.REV8: the "no revocation hypothesis" clause is by construction of `Dead`]*. ✓L Assume:
- the mode is not cont;
- the promiser is dead from t;
- there is no release by the promisee and no realisation of the content.

Then the bond persists for ever. Unlike `orphan_bond`, no "revocation not permitted" hypothesis is
needed: revocation is the promiser's act, and the dead perform none.

*Class:* derived mathematical property.

**109.THM8 (`dead_never_fulfils_present`) [by construction].** ✓L A dead promiser never fulfils
as a present party.

*Class:* derived mathematical property.

**109.CEX4 (`dead_promiser_discharged`) [model].** ✓L Promiser 0 promises at time 0 and is dead
from time 1. The content is realised at time 2.
- The bond persists to time 2.
- It is fulfilled at time 2, while the promiser is absent.
- It is gone at time 3.

In 101's model, fulfilment is an outcome, not an act of the promiser. So a bond whose bearer has
ceased to exist can still be fulfilled by anyone who brings the content about, though never by the
bearer.

*Class:* derived mathematical property of 101's model. Whether fulfilment should be attributed to
the promiser is an unresolved philosophical choice (109.OPEN5).

**109.THM9 (`dead_claim_persists`) [general; from 107.THM3].** ✓L Assume:
- the mode is ext or sinc;
- revocation is not permitted;
- the promisee is dead;
- the content is not realised.

Then the promisee's Hohfeld claim persists for ever. That nobody can release it holds by
construction of `Dead`.

*Class:* derived mathematical property.

**109.CEX5 (`dead_vs_left`) [model].** ✓L A party that is never present still releases a bond, and
the bond ends. Acts are not gated by presence. Such a party is therefore not `Dead`.

So ceasing to exist and leaving coincide for agreement (THM3 *[REV 110.REV7: read THM6]*) and differ for entitlement. The
difference lies entirely in the act record.

*Class:* derived mathematical property.

**109.THM10 (`roleAuth_presence`, `dead_no_roleAuth`, `roleAuth_unique`) [immediate; by
construction].** ✓L
- Leaving, absence or death ends role authority at once.
- A present party has a role's authority exactly when assigned that role, so joining into a role
  confers its authority.
- A party holds one role at a time.

*Class:* derived mathematical property, given `Org.role`. The one-role limit means that merging two
role-holders needs sets of roles. That is an independent extension.

**109.CEX6 (`absence_suspends_authority`) [model; by construction].** ✓L The chair is absent at
time 1.
- At time 1 nobody holds the chair's authority.
- At time 2 the chair holds it again.

That absence suspends authority, rather than leaving it with the absent holder or passing it to a
deputy, is fixed by `RoleAuth`'s presence clause.

*Class:* derived given the definition. Whether role authority should require presence is an
unresolved philosophical choice.

**109.THM11 (`ck_subgroup`) [elementary].** ✓L Common knowledge in a group implies common knowledge
in every subgroup. Leaving, absence and death cannot destroy common knowledge among those who
remain.

*Class:* derived mathematical property. This answers the leaving half of 107.ARG2 and 107.OPEN5.

**109.CEX7 (`ck_join_fails`) [model].** ✓L Party 0 sees the state and party 1 sees nothing.
- With 0 alone, `true` is common knowledge at state `true`.
- Once 1 joins, it is not even mutual knowledge.

Common knowledge of the present group is not monotone under joining.

*Class:* derived mathematical property. This answers the joining half of 107.ARG2 and 107.OPEN5 in
the static partition model.

**109.THM12 (`no_claim_without_act`, `claim_role_invariant`) [general; by construction for the
second].** ✓L
- Joining confers no claim: from a clean start, y holds a claim against x only if x promised y.
- Claims follow the party, not the role.

*Class:* derived mathematical property.

**109.THM13 (`relAny_iff_relAll_of_unique`) [elementary].** ✓L With exactly one carrier of a
claim, "released by any carrier" and "released by every carrier" agree.

*Class:* derived mathematical property.

**109.CEX8 (`promisee_fission`) [model].** ✓L The promisee splits into two successors, and only
one releases.
- Under duplication of the claim, release by any carrier holds and release by every carrier fails.
- Under designation of either successor, the two readings agree.
- Under extinction, "any" fails and "every" holds vacuously.

107.OPEN2 is therefore partly answered. Promisee fission needs a claim heir rule and, under
duplication, a release rule. Which rule to use is not settled.

*Class:* supported model variation.

**109.CEX9 (`merge_claims_accumulate`) [model; by construction of `HoldsClaimH`].** ✓L Under every
total heir rule within the merger:
- the merged holder holds both claims, to `true` and to `false`, which are owed by different
  debtors and so do not conflict;
- its carried duties are jointly unsatisfiable (107.CEX6).

Under a merger, claims accumulate and duties conflict.

*Class:* independent extension (part of the succession extension).

**109.CEX10 (`split_attitudes_diverge`) [model].** ✓L
- The predecessor intends `true`.
- One successor intends it and the other does not.
- Neither "the intention passes to every successor" nor "it passes to none" holds.

The attitude half of 107.ARG3 is now proved. The bond half was already covered by CEX5.

*Class:* derived mathematical property.

**109.THM14 (`intends_both_iff`, `merged_intends_conflict`) [elementary].** ✓L
- Intending two contents is intending their intersection.
- A merged holder that intends both of two disjoint duties allows only the empty first-order will.

*Class:* derived mathematical property.

**109.ARG3 (knowledge under split) [argued].** Partitions are given for each holder. A successor's
partition is a free datum, not inherited from its predecessor. Common knowledge in a pre-split
group can therefore fail among the successors by the same mechanism as CEX6. No separate Lean model
was built, because it would repeat CEX6 under another name. *[REV 110.REV7: read CEX7 for CEX6 in this paragraph.]*

*Class:* derived (argued).

**Repair of 107.CEX4 (`inheritance_needs_assumption`, audit N19).** The tautological first conjunct
`presNew 1 = presNew 1` was replaced, under the same name, by the joining statement:
`(1 : Fin 3) ∉ presNew 0 ∧ (1 : Fin 3) ∈ presNew 1`. "Same population" was never a statement,
because `Pres` is not part of `World`. One presence record serves both worlds. The
membership-duty conjunct is now tagged [by construction] in the docstring.

**Restatement of 107.THM8 (audit N17).** `covenant_step_succ (S T : Set ι) (R : ι → ι → Prop)
(L0 L1 : ι → Set X) (hR : ∀ i j, R i j → i ∈ S) (hcov : ∀ j ∈ T, ∃ i, R i j ∧ L0 i ⊆ L1 j)
(ha : JCon S L0) : JCon T L1`. The omitted hypothesis is `hR`: every predecessor named by R was
present at the earlier time.

### OPEN

- **109.OPEN1.** Knowledge over time. `Common` is static, so learning during absence, between
  joining and being informed, or after a split cannot be stated. This needs time-indexed
  partitions.
- **109.OPEN2.** The attitudes of a party that has ceased to exist. The model assigns them and
  nothing makes them lapse. Under cont, the dead promiser's bond depends on them. If death is taken
  to end intention, `cont_needs_intent` makes the bond lapse at the next step. Unresolved
  philosophical choice.
- **109.OPEN3.** The merged holder's knowledge: pooled (distributed) knowledge, either
  predecessor's, or free.
- **109.OPEN4.** A merger of promiser and promisee (a bond to oneself, "confusio"): does the merged
  holder's self-bond persist, and can it release itself? Not formalised.
- **109.OPEN5.** Whether fulfilment should be attributed to the promiser. In 101 it is an outcome
  (CEX3).
- 107.OPEN2 is partly answered by CEX7. 107.OPEN3 is unchanged. 107.OPEN5 is answered for the
  static model by THM8 and CEX6.
- *[REV 110.REV7: read CEX4 for CEX3, CEX8 for CEX7, and THM11 and CEX7 for THM8 and CEX6, in the three items above.]*

## C. Classification (audit B7)

[consolidation/open-classification.md](consolidation/open-classification.md) classifies all 214
distinct `NN.OPENk` labels and the unnumbered items of SYNTHESIS §8 (270 rows). Counts over the 214
labels: DP 91, OPEN-M (expected DP) 34, IE 34, UPC 20, SV 14, NTQ 9, NFC (historical) 6, NTQ (deferred) 5,
NFC 1 (81.OPEN1, 109.REV1). Two codes beyond 108.DEF1 are used: "NFC (historical)" for closed items
whose answer introduced a primitive now in CORE, and "NFC?" for open items whose resolution could force
a change to CORE. The NFC? items are all older than 104: challenge item 8 (acts without an actor in N),
breach semantics with its unbridged notions, and release in N. They were open at release 0.1.0 and are
recorded there as limits.

## Standing check

- (a) Free vs derived: the presence record, role assignment, succession relation, heir rules and
  coercion's baseline are free data; capacity as ability and coercion given a baseline are derived from
  B and W *[REV 110.REV1–2: given further free data: outcome map; acceptable set, refusal cell, baseline]*; understanding is a reading set by construction; genuineness is free.
- (b) Hypotheses restored: surjectivity and at least one party (105), `hR` (107.THM8), n ≥ 2 for c < 0
  (104), IA and a history for `unable_of_preventable`.
- (c) No Greek or Hebrew.
- (d) Immediate or by construction: 109.THM4, THM6; `roleAuth_*`; `merge_claims_accumulate`; the ability
  bridges; 16 matrix cells.
- (e) New modules at the integration layer.
- (f) `baseline_free` holds every listed datum fixed (moment, outcome map, acceptable set, history,
  freedoms); each of them can vary in other models, so the pair is not vacuous.
- (g) The ability bridge is an unfolding; the distinction it claims (106's `Ability` vs B's
  `Guarantees`) occurs in its statement.

## Is a release justified?

After these repairs, no blocking finding stands unrepaired, but the repairs were made in response
to an audit and have not themselves been audited. A short verification audit of 109's repairs
precedes any release (110).
