# 107 — Changing parties: joining, leaving, absence, ending, splitting, merging, role change

*Stage 107. Date: 2026-12-12. This stage carries out the user's bounded instruction on 81.OPEN1 and
the "fixed populations" scope boundary (CORE §6, A15), treated as a possible foundational question.
Seven cases are kept apart: (1) joining; (2) leaving; (3) temporary absence; (4) ceasing to exist;
(5) splitting; (6) merging; (7) role change without identity change. Lean: `Membership.lean`
(integration layer; imports `AgreementLayers`, `Persistence`, `AttitudeBond`). Work by an
independent research agent; scrutinised at integration and in the stage-108 audit.*

## Plain-language summary

**Joining and leaving need no new primitive.** *[REV 109.REV1: this overstates. The presence record is a new datum (conditional: variable populations only), counted as CORE §4.1 row 19. What needs no new structure is the agreement notion over it (the root on the present parties). See 109.]* Take a fixed universe of possible parties and record,
at each time, who is present. Agreement at a time is then ordinary joint consistency of the
present parties. That is exactly 98's root applied to a smaller index set, or to the whole universe
with absent parties given the neutral will (107.THM1). What changes is behaviour over time:
- A **club** of two whose members want opposite things agrees as soon as one leaves, and stops
  agreeing as soon as that member rejoins, though nobody's will ever changes (107.CEX1).
- So 58's results need a joining clause. If agreement ends, someone present afterwards either
  narrowed their will or has just joined (107.THM2c). Leaving never ends agreement.
- An agreement survives complete replacement of the members, provided each newcomer accepts the
  agreed outcome on arrival (107.THM2b, 107.THM9).

**Leaving does not end what a party owes as a person; it ends what it owed as a member.** A member
who promised an outsider is still bound after resigning, and the outsider's claim stands, though
the outsider was never a member. Dues owed "as a member" stop at once (107.CEX3).

**Nothing is inherited automatically.** From a clean start a newcomer is bound only by its own act
(107.THM4). "Joining with assumption" is joining plus a promise. Duties attached to membership
itself (dues, house rules) do pass to the newcomer at once (107.CEX4).

**Absence and leaving look the same at the time.** A **marriage** partner who is away for a year and
one who has left have the same presence record until one of them returns. Whether a party "will
return" is not fixed by the record so far (107.CEX2). To settle it at the time needs an act (a
resignation, a leave of absence) or a status.

**Ceasing to exist is, for bonds, permanent silence.** If the person owed something can no longer
act, nobody can release the debt. Without a rule of succession (an estate, an executor) the bond
is orphaned for ever (107.THM3).

**Splitting and merging need new identity structure, and it is an extension.** We need a relation
saying which later holders continue which earlier ones. 81's re-identifications are the special
case where this relation is a one-to-one renaming. Joining and leaving are the special case where
it lies inside "same name" (107.THM5).
- When a **business partnership splits** into two firms, who owes the old firm's debts? Both firms
  (duplication), one of them (designation) or neither (extinction) are all consistent (107.CEX5).
  Each is a rule of succession, and the rule is a further choice.
- So "breach after a split" is not defined until such a rule is chosen (107.CEX5′). This answers
  81.OPEN1: breach is replaced by **breach relative to a succession rule**.
- That choice arises **exactly** at splits (107.THM6b). When two **companies merge**, no choice
  arises: the merged company carries both sets of duties. Two duties that conflicted between two
  companies become one company's incoherent duties (107.CEX6).
  *[REV 110.REV3: "exactly at splits" and "no choice at merges" hold only among total heir rules; with extinction admitted, carry vs extinguish is a choice at every succession, merges included (109.THM5, CEX3).]*

**What makes a collective the same collective is not unique.** Under gradual replacement, sameness
of membership fails at every step while overlapping membership holds throughout (107.THM9). Overlap
and "same constitution" are two continuity criteria. Each holds where the other fails (107.CEX7).
Neither is identity, because a club that divides has two successors, each continuous with it
(107.CEX8).

**Role change.** Bonds follow the person and authority held through a role follows the role. When
the chair passes from one member to another, the first keeps its personal promises and loses the
chair's authority (107.CEX9).

**Does any of this force a correction to CORE?** No result in CORE becomes false. CORE's scope text is
corrected in one respect: entry and exit **are** statable, as derived notions over a present-set
filter. Splitting and merging remain outside the fixed-universe core and enter by a stated extension
(succession relation plus heir rule), of which the existing structure is the bijective case.

---

## Definitions

**107.DEF1 (variable population).**
- `Pres : ℕ → Set ι` is the present set over a fixed universe ι.
- `JCon S P := ∃ x, ∀ i ∈ S, x ∈ P i` is joint consistency of the parties in S.
- `JConAt Pres L t` is `JCon (Pres t)` applied to the wills at t.
- `fill S P` gives absent parties the neutral will.

*Free:* Pres, wills. *Derived:* JCon.

**107.DEF2 (membership duty).** `MemberDuty Pres i t := i ∈ Pres t` is a duty held exactly while
present ("members pay dues"). Bonds are 101's `Bound`, which has no population argument.

**107.DEF3 (succession).**
- `R : ι → ι → Prop` is a one-step succession relation: holder j at t+1 continues holder i at t.
- `SplitsAt R i` means i has two successors. `MergesAt R j` means j has two predecessors.
- `PInj R` means R is a partial injection.
- `stay S T` is join/leave without renaming. `permGraph σ` is 81's re-identification.

**107.DEF4 (heir rule).**
- An heir rule `H ⊆ R` says which successors carry an earlier holder's obligations.
- H is **total** if every holder with a successor has a carrier.
- `BreachH H will0 act1` holds if some carrier acts outside the earlier holder's commitment.
- `Carried H duty j` is what carrier j must see to.

**107.DEF5 (collective continuity).**
- Chain: `Chain Pres s t` means membership overlaps at each step.
- Constitution: `SameConst ρ Pres s t` means the same set of roles is filled.
- Fixed set: `Pres s = Pres t`.

**107.DEF6 (organisation).** `Org` = (presence, role assignment, act record). `RoleAuth O r i t`:
i is present and holds role r.

## Results

### A. Joining and leaving (cases 1, 2)

**107.THM1 (`jcon_univ_iff`, `jcon_iff_subtype`, `jcon_iff_fill`, `jcon_relabel`) [immediate /
elementary].** ✓L
- With everyone present, JCon is 98's `JointConsistent`.
- JCon of S is `JointConsistent` on the subtype S.
- It is also `JointConsistent` on the whole universe with absent parties neutral. So at a time,
  absence and neutral presence cannot be told apart (cf. `abstention_is_neutrality`).
- Present-set agreement is persistence-free if the re-identification carries presence with it.

*Status:* derived; **no new primitive** for agreement at a time.
*[REV 109.REV1: derived **given the presence record**, which is a new datum.]*

**107.THM2a (`jcon_anti`) [elementary].** Leaving never destroys agreement among those who remain. ✓L

**107.CEX1 (`join_ends_leave_creates`) [model].** ✓L Two constant opposed wills.
- A joiner ends agreement.
- A leaver creates it.
- Neither involves any will changing.

JC of the present group is not monotone in membership.

**107.THM2b (`covenant_endures_pop`) [general].** 58.THM1 for a variable population. Suppose stayers
do not narrow and every joiner accepts the agreed x on arrival. Then x stays agreed by whoever is
present. Leavers need no condition. ✓L

**107.THM2c (`end_needs_narrowing_or_joining`) [general].** 58.THM2 for a variable population. If
present-group agreement ends, someone present afterwards either narrowed or has just joined. ✓L

**107.PHIL1 (joining is an attribution).** "i has just joined" (`i ∉ Pres t`, `i ∈ Pres (t+1)`)
uses the same name at two times. So THM2c's diagnosis is an attribution in 81's sense. The verdict
(agreement held, then failed) is persistence-free. Whether a failure is due to a joiner or to a
narrower depends on who is identified with whom. This extends 81.PHIL1 and 94.REV2.

### B. Absence and ceasing to exist (cases 3, 4)

**107.CEX2 (`absence_leaving_same_record`, `absence_vs_leaving_padoa`) [model; Padoa].** ✓L
- Temporary absence and leaving have the same presence record up to the time of absence.
- "Will return" is not a function of that record.

To settle absence vs leaving at the time needs a further datum: an act (resignation, leave of
absence) or a status. Compare `branching_not_glued` (future-dependent notions).

**107.THM3 (`orphan_bond`) [general; from 101.THM14].** ✓L Assume:
- mode ext or sinc;
- revocation not permitted;
- the promisee performs no act from t on;
- the content is not realised.

Then the bond persists for ever. Ceasing to exist is not an extinguishing event.
*[REV 109.REV12: [by construction] for this clause: the model has no representation of death, so it cannot be an extinguishing event.]* In the bond
calculus it cannot be told apart from **permanent silence**. Ending a dead party's claims needs a
succession rule (an heir who may release). *Caveat:* under cont, a promiser's lapse of intention
still ends its own bond; that is unaffected.

**107.ARG1 (absence keeps standing).** An absent party is still in ι. Its bonds and claims are
untouched (THM3 needs no presence hypothesis), and it can still act (release, promise). So absence
changes participation in present-group agreement (THM1) and nothing in N. A party that has ceased
to exist differs only by performing no further acts.

### C. Departure and inheritance (obligation, entitlement)

**107.CEX3 (`departure_two_ways`, `wDep_bound`) [model].** ✓L Member 1 promises outsider 2, then leaves.
- Its membership duty ends.
- Its bond to 2 persists.
- 2's claim (Hohfeld correlative) persists, though 2 is never present.

Departure extinguishes what was held **through membership**, not what was held **as a party**. A
bond ends only by release, permitted revocation or fulfilment (101.THM8, 14). Leaving is none of
these.

**107.THM4 (`no_inheritance_without_act`) [general; from 101.THM4].** ✓L From a clean start, a
party is never bound to y to see to φ unless it itself performs that promise. Presence is not an
input.

**107.CEX4 (`inheritance_needs_assumption`) [model].** ✓L
- Same population, same wills, same existing commitment of member 0 to outsider 2.
- The newcomer is bound only where it joins with assumption (promises at time 1).
- A membership duty passes to it automatically.

*Status:* derived. **Inheritance by joining needs an explicit act** for bonds, and no act for
membership-attached duties. Under T_N, a pre-existing bond of the newcomer is not inheritance: it
was held before joining.

### D. Splitting and merging (cases 5, 6)

**107.THM5 (`pInj_iff`, `stay_pInj`, `sub_id_eq_stay`, `permGraph_pInj`) [immediate / elementary].** ✓L
- A partial injection is exactly a succession relation with no split and no merge.
- `stay S T` is a partial injection. Its leavers are S \ T and its joiners T \ S.
  *[REV 109.REV13: overread. `stay S T` equals `stay (S ∩ T) (S ∩ T)`, so the relation records only the stayers; joiners and leavers are read from the presence record, not from R (109).]*
- Every succession relation inside the identity is a `stay` relation (**decomposition**: join/leave
  = succession inside "same name").
- A permutation graph is a total, surjective partial injection (81's case).

**107.THM6a (`heir_unique`) [elementary].** Without splits, every total heir rule within R is R. ✓L

**107.THM6b (`split_iff_rule_choice`) [elementary].** R has a split iff two different total heir
rules lie within it. ✓L The choice of succession rule arises **exactly** at splits, never at
merges, joins or leaves.
*[REV 109.REV5: among **total** heir rules only. Extinction (CEX5) is not total; once non-total rules are admitted, a choice between carrying and extinguishing exists at every non-empty succession relation, merges and bijections included (109).]*

**107.CEX5 (`split_rules`, `toOne_no_breach`) [model].** ✓L Holder 0 splits into 1 and 2.
- Four heir rules: duplication, designation of 1, designation of 2, extinction.
- The first three are total.
- Duplication is neither forced (designation is total) nor excluded (it is a total heir rule).
- Breach holds under duplication and under designation of 2.
- Breach fails under designation of 1 and under extinction. Under extinction the commitment has no
  carrier, so it is neither kept nor broken.

**107.CEX5′ (`breach_needs_rule`) [model; Padoa].** ✓L Breach after a split is not a function of
the succession relation, the earlier commitments and the later acts. Two total heir rules within
the same relation disagree on it. **Answer to 81.OPEN1:** breach is replaced by `BreachH`, breach
relative to an heir rule. Without a rule it is undefined.

**107.THM7 (`breachH_permGraph`, `breachH_recovers_81`) [elementary; recovery].** ✓L
- On a permutation graph, `BreachH` is 81's `SomeBreach`.
- 81.CEX2 is recovered: breach under the identity, none under the swap.
- On a permutation graph the only total heir rule is the graph itself, so no rule choice arises.

**107.CEX6 (`merge_conflict`) [model].** ✓L Holders 0 (owing `true`) and 1 (owing `false`) merge
into 2.
- Every total heir rule is the merger relation.
- Each duty was satisfiable by its own holder.
- The merged holder's duties are jointly unsatisfiable.

A conflict between two becomes the incoherence of one (cf. 81.THM5 `agr_two_iff_merged`).

**107.THM8 (`covenant_step_succ`, `covenant_step_permGraph`) [general; recovery].** ✓L 58.THM1 along
a succession relation. Suppose every later holder has some predecessor whose will it does not
narrow. Then joint consistency carries over.
- Splits and merges are allowed.
- A joiner (no predecessor) is exactly what the hypothesis excludes.
- The permutation case is 81.THM-B's step.
*[REV 109.REV13: the Lean statement also assumes every predecessor was present earlier (`hR : ∀ i j, R i j → i ∈ S`).]*

### E. Collective identity

**107.THM9 (`ship_identity`) [model + general].** ✓L Members at t are {t, t+1}.
- Identity by membership set fails at every step.
- No original member remains from time 2.
- Chain continuity holds throughout.
- An agreement persists with no original member, given non-narrowing and that each newcomer accepts
  the agreed outcome.

**107.CEX7 (`continuity_criteria_differ`) [model].** ✓L
- Total turnover under a constant constitution: same by constitution, different by chain.
- Refounding with the same member: same by chain, different by constitution.

Each criterion holds where the other fails. Continuity criteria are non-unique, echoing 81's result
for parties.

**107.CEX8 (`collective_fission`) [model; immediate].** ✓L Two collectives share their time-0
membership, each is chain-continuous with it, and at time 1 they are disjoint. Chain continuity is
not identity: the collective-level fission problem.

**107.PHIL2.** A collective can keep its identity through complete membership change under a
continuity criterion (chain or constitution), but not under fixed-set identity. Which criterion is
used is a choice, like 81's choice for parties. It is not settled by the data.

### F. Role change (case 7)

**107.THM10 (`bond_role_invariant`) [immediate; by construction].** ✓L Two organisations with the
same act record have the same bonds, whatever their role assignments and populations. `Bound` has
no role argument.

**107.CEX9 (`role_change`) [model].** ✓L
- Same people, same record.
- Member 1's bond to the outsider is the same in both organisations.
- The chair's authority moves from 0 to 1 in one organisation and stays with 0 in the other.

Role-attached facts track the role; identity-attached facts track the party.

### G. Knowledge and commitment over time

**107.ARG2 (knowledge).** Common knowledge (`Common`) is relative to a group. A joiner is outside
any earlier common knowledge of the agreement, so the present group's CK of the agreement fails on
joining until the newcomer is informed. Leaving cannot destroy CK among the remaining group in the
partition model: CK for a subgroup follows from CK for the larger group. *Argued, not ✓L.*

**107.ARG3 (commitment).** As attitude (101), commitment belongs to the holder and moves with it
through absence and departure. As bond, it is governed by THM3, CEX3 and THM4. Under a split, the
attitude has no successor rule at all: each successor has its own attitudes. Only the bond needs an
heir rule. *Argued.*

---

## Standing check

- **Immediate:** `jcon_univ_iff`, `jcon_iff_fill`, `pInj_iff`, `bond_role_invariant` (by
  construction: `Bound` has no role or presence argument, so "bonds are invariant under role change
  and departure" holds because the model was built that way), `collective_fission`.
- **By construction / small models:** CEX1–CEX9 are two- or three-party toys. In each, the
  criteria claimed to differ were checked to fail somewhere:
  - membership duty fails after leaving; the bond fails in `wPlain`;
  - breach fails under `toOne` and `noHeir` and holds under `splitR` and `toTwo`;
  - chain fails for `turnPres`; constitution fails for `refound`;
  - role authority holds and fails in each organisation.
- **Elementary:** THM2a, THM5–THM8, `jcon_iff_subtype`, `jcon_relabel`.
- **General, small:** `covenant_endures_pop`, `end_needs_narrowing_or_joining`, `orphan_bond`,
  `no_inheritance_without_act` (the last two are corollaries of 101.THM14 and 101.THM4).
- **Full hypotheses.**
  - `orphan_bond` needs mode ≠ cont, no permitted revocation, no act by the promisee and no
    realisation of the content.
  - `covenant_endures_pop` needs stayers non-narrowing and joiners accepting the specific witness x.
    Accepting *some* agreed outcome is not enough.
- **Scope.**
  - Succession is one step, and `BreachH` is a one-step toy in 81's style.
  - Heir rules are not yet wired into 101's `Bound`: a successor's bond would be `∃ i, H i j ∧
    Bound … i …`, which was not formalised.
  - The presence record is a free datum.
  - No `DTree` integration.
- **Axioms:** standard only (propext, Classical.choice, Quot.sound); `covenant_step_succ`,
  `jcon_anti`, `stay_pInj` and `bond_role_invariant` use none.

## Classification

| Case | Dimension | Result | Class |
|---|---|---|---|
| 1 join | agreement | CEX1, THM2b, THM2c | derived mathematical property (present-set filter; no new primitive) |
| 1 join | obligation / commitment | THM4, CEX4 | derived (inheritance needs an act; membership duties automatic) |
| 1 join | knowledge | ARG2 | unresolved (argued) *[REV 110.REV10: open mathematics (107.OPEN5), not UPC; superseded by 109's matrix: `ck_join_fails` (1/knowledge)]* |
| 1 join | identity | PHIL1 | derived; "who joined" is an attribution needing P6 |
| 2 leave | agreement | THM2a, CEX1 | derived |
| 2 leave | obligation, entitlement | CEX3 | derived (bond and claim persist; membership duty ends) |
| 3 absence | agreement | THM1 (`jcon_iff_fill`) | derived (absence = neutrality at a time) |
| 3 absence vs 2 leave | status | CEX2 | unresolved philosophical choice: needs an act or status datum (independent extension if added) |
| 4 ceasing | obligation, entitlement | THM3 | derived; ending orphaned bonds needs a succession rule (independent extension) |
| 5 split | identity, obligation | THM6b, CEX5, CEX5′ | independent extension (succession relation) + supported model variation (heir rule: duplicate / designate / extinguish) |
| 5 split | agreement | THM8 | derived over the extension |
| 6 merge | obligation | THM6a, CEX6 | independent extension (no rule choice) *[REV 110.REV3: no choice among total rules only]* |
| 5/6 | recovery of 81 | THM5, THM7, THM8′ | bijective case recovers P exactly |
| collective | identity | THM9, CEX7, CEX8 | unresolved philosophical choice (non-unique continuity criteria) |
| 7 role | authority vs bond | THM10, CEX9 | derived (by construction); roles a separate time-indexed datum |
| all | CORE | — | **no necessary foundational correction**; CORE's scope text needs revising (entry/exit statable) |
| *[REV 109.REV1: superseded. Adding the presence record to CORE's primitive list is a minimal necessary foundational correction (conditional datum; no law changed; no earlier result false). Role assignment and membership duty are data too. "THM8′" (row above) is not a label here: read the Lean docstring of `covenant_step_permGraph` (109.REV10). Full 7 × 7 matrix in 109.]* | | | |

**Verdict on the foundational question.**
- Joining, leaving and absence: derived. They need a presence record over the fixed universe, which
  is a datum of the same kind as the wills, not new structure.
  *[REV 109.REV1: "derived" only given that new datum; see the row above.]* Agreement over it is the existing root.
- Splitting and merging: an extension. It needs a succession relation (new identity structure) and,
  only where splits occur, an heir rule. Both restrict to the existing structure in the bijective
  case.
- Nothing in CORE is invalidated. 58.THM1 and 58.THM2 hold as stated for fixed populations and
  generalise with a joining clause.

## OPEN

- **107.OPEN1.** Wire heir rules into 101's `Bound` over many steps. Composition of succession
  relations and of heir rules, and whether duplication then extinction commute with fulfilment.
- **107.OPEN2.** Fission of the **promisee**: does a claim duplicate, and can one successor release
  alone? Under duplication of claims, release by one successor vs both is a further choice.
  *[REV 110.REV11: partly answered by 109.CEX8 (`promisee_fission`).]*
- **107.OPEN3.** Absence vs leaving as an act: add resignation and leave of absence to `PAct`. Do
  membership duties during absence follow?
- **107.OPEN4.** Covenants with later generations (CORE A15) need a succession rule across ceasing
  to exist. Is it the same heir-rule choice?
- **107.OPEN5.** Knowledge on joining (ARG2) in `Common`.
  *[REV 110.REV11: answered for the static partition model by 109.THM11 and 109.CEX7 (`ck_subgroup`, `ck_join_fails`); learning over time is 109.OPEN1.]*
- **107.OPEN6.** Whether the presence record is itself derivable (from available acts, or from
  holding a stake). It is taken here as a free datum.
