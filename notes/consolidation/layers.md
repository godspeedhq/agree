*Consolidation report (stage 98), written by an independent agent and kept verbatim as evidence; see notes/98-joint-consistency-and-layers.md.*

# Rename and layer: joint consistency as the root, agreement as derived structure

*Consolidation work after 94 (the root item, "in progress" there). Lean:
(scratch),
namespace `Agree.AgreementLayers`. Checked with `lake env lean` from `lean/`: no errors, no warnings.
It has 73 theorems, and `#print axioms` shows only propext, Classical.choice and Quot.sound (12 use none).
It imports Profiles, Boundaries, Roles, WillShape, Common, Intervene, Commitment, Bridges,
ObligationFamilies and Levels. No repo file was modified.*

## Plain-language summary

The core's "agreement" (09.DEF1: some outcome lies in everyone's will) is really **joint
consistency**: the parties' wills can all be satisfied together. It is the log's own word
"compatibility" from 00.DEF2. Formally it looks only at the *set* of wills, and not at who holds
them, how many there are, whether they take any stance, or why they match. It applies word for word to
obligations, which are not stances of anyone (72.THM1). So the rename is accurate, and nothing about it
needs strengthening.

Richer forms of agreement are **conjunctions of separately identifiable components** placed on top:

| component | formal property | Lean |
|---|---|---|
| comparability | every party's stance has a reading on a common matter | `Comparable`, three-valued `AgreeOn`/`DisagreeOn` |
| joint consistency | ⋂ Lᵢ ≠ ∅ | `JointConsistent` |
| meaningful stance | each Lᵢ ≠ ∅ and Lᵢ ≠ X | `AllMeaningful` |
| shared stance (alignment) | some outcome everyone excludes, i.e. ⋃ Lᵢ ≠ X | `SharedStance` |
| distinctness | the parties' records differ | `Agr23` |
| knowledge / recognition | E, CK of consistency or of fit; knowing the other's will | `EachKnowsJC`, `CommonKnowsJC`, `KnownFit`, `Recognises` |
| non-coincidence | another party's will makes a difference to one's contribution (J3′) | `CrossResponsive`, `CrossResponsiveOn` |
| commitment | the will does not narrow over time (58) | `Committed`, `Covenant` |
| joint realisation | the actual outcome lies in every will (J1, K1) | `Realised` |

Main findings:
- **Joint consistency is necessary for a form exactly when the form contains a *factive* fit or
  consistency clause.** These forms are realisation, known fit, known consistency, Agr₂₃, concord and
  covenant. It is not necessary for agreement-that, shared stance, commitment or responsiveness. It is
  sufficient for none of the richer forms.
- **No absence of opposition amounts to agreement.** Neutral parties are jointly consistent. Pairwise
  consistency does not give joint consistency. Identical acts can hide disjoint wills. A fitting
  outcome can be pure coincidence.
- **Non-coincidence needs no new primitive.** The log's own difference-making (09.DEF3, and 80's
  restricted form) yields it as 16's J3′. A snapshot cannot detect it, which machine-checks 00.ARG1.
  It does not require that disagreement be possible: under necessary alignment it survives in the
  counterpossible reading. In the restricted reading it needs wills that can vary, not wills that can
  conflict.

---

## 1. The root

### 1.1 What the formal definition establishes

`JointConsistent P := (agreementSet P).Nonempty` is 09.DEF1/DEF2's "agree", Agr₀₉, 23.DEF2's
"aligned", 58's `Commitment.Agr`, 72's `JointlySatisfiable`, 82's `OverlapAgr id`, 44's
`Senses.Aligned` and `JointWill.ov t ≠ ∅` (Unify `ov_eq_agreementSet`). The bridges are
`jc_iff_commitment_agr`, `jc_iff_jointlySatisfiable` and `jc_iff_overlapAgr_id`. All are immediate
(definitional, check (g)).

Structure theorems (R1–R9):

| | statement | Lean | status |
|---|---|---|---|
| R1 | upward closed in every will | `jc_mono` | general |
| R2 | parties with no stance (Lᵢ = X) are consistent | `jc_univ` | general |
| R3 | one empty will kills it, whatever the others will | `not_jc_of_empty` | general |
| R4 | invariant under reindexing along a surjection: cannot count or see duplicates | `agreementSet_comp_surj`, `jc_comp_surj` | general |
| R5 | hereditary: subfamilies stay consistent | `jc_comp` | general |
| R6 | depends only on the set of wills present | `jc_iff_sInter_range` | immediate |
| R7 | **00.CONJ1 exactly**: the family is consistent iff the single will A(P) is | `jc_iff_one_party` | immediate |
| R8 | one party: self-consistency | `jc_one_party` | boundary |
| R9 | no parties: holds iff X ≠ ∅ (vacuous) | `jc_no_parties` | boundary |

**Verdict on the rename.** By R6 and R7, the definition is the satisfiability of a family of
constraints. By 72.THM1, the same notion is joint satisfiability of obligations. "Joint consistency"
describes it accurately, and "agreement" does not: R2, R3 and R4 show that it is blind to stance,
incoherence and number. The log already had the right word, 00.DEF2's **compatibility**.

### 1.2 Necessary but insufficient: exactly when

**JC is necessary for a form** iff the form has a factive fit or consistency conjunct. Each of the
following is checked:

| form ⇒ JC | Lean |
|---|---|
| realisation (J1, K1) | `realised_jc` |
| known fit (J4, S5) | `knownFit_realised` then `realised_jc` |
| everyone knows JC | `each_jc` (factivity; needs ι ≠ ∅) |
| CK of JC | `ck_each`, `each_jc` |
| Agr₂₃ | `agr23_jc` |
| concord | by definition |
| covenant at s ⇒ JC at every t ≥ s | `covenant_endures` |
| K1 of 11/54 | `k1_jc` |

All of these are immediate except `covenant_endures`.

**JC is not necessary** for the following:
- agreement-that on a proposition that excludes something (`agreeThat_vs_jc`);
- shared stance (`aligned_not_jc`);
- commitment (`committed_not_jc`);
- cross-responsiveness (`cross_not_jc`);
- distinctness (`distinct_not_agr23`);
- K3–K5 (`levels_without_fit`).

Under *belief* (KD45, 35), "everyone believes JC" does not give JC either. That case is argued, not
built here.

**JC is sufficient for none of the richer forms.** Each component above has a JC model in which it
fails:

| component | JC model where it fails |
|---|---|
| meaningful stance | `jc_univ`, `seven_combinations` (T,F,F) |
| shared stance | `compatible_not_aligned` |
| distinctness | `agr23_padoa` |
| knowledge | `jc_not_known` |
| CK | `each_not_common` |
| recognition | `known_without_recognition` |
| non-coincidence | `snapshot_padoa` |
| realisation | `jc_not_realised` |
| endurance | `snapshot_breaks` |

---

## 2. Richer agreement as derived structure: forms and their exact components

"N&S" means that the form is the conjunction and that **every conjunct is independent of the rest**,
shown by a model where the rest hold and it fails. The conjunction itself is definitional (check d).
The content is the non-redundancy and the dependencies.

| form (log name) | N&S components | non-redundancy witnesses | dependencies found |
|---|---|---|---|
| **Joint consistency** (09.DEF1, Agr₀₉, 23.DEF2 "aligned", 72, 82, 84 thin root) | JC | — | — |
| **Agr₂₃** (23.DEF5) | JC ∧ distinct | `agr23_padoa` (JC, not distinct); `distinct_not_agr23` | distinctness is **not a function of the will profile** (`agr23_padoa`: same profile, different verdict); with records, 30.THM1 |
| **Stance-bearing agreement** (challenge D1) | JC ∧ AllMeaningful | `seven_combinations` (T,F,F) and (F,T,·) | — |
| **Concord** (JC with a shared stance) | JC ∧ SharedStance | `compatible_not_aligned`, `aligned_not_jc` | **JC ∧ SharedStance ⇒ AllMeaningful** (`meaningful_of_concord`); equal meaningful wills ⇒ concord (`concord_of_equal`) |
| **Agr_that φ**, applied to wills (P5, Consolidate `AgreeThat`) | ∀ i, Lᵢ ⊆ φ | — | for some φ ≠ X it is exactly SharedStance (`shared_iff_agreeThat`); independent of JC both ways (`agreeThat_vs_jc`) |
| **Fit / realisation** (J1, K1, 37, Consolidate `ActualAgr`) | x ∈ ⋂ Lᵢ | `jc_not_realised` | ⇒ JC |
| **Necessary fit** (15.THM2, 23.THM6 G2/G3, Consolidate `NecessaryAgr`) | fit on every possible history | (15, 23) | under IA with non-interference it is **separable**, i.e. coincidence-type (16.THM1, `gSep`) |
| **K2** (11) | K1 ∧ cross-responsiveness ∧ intended | `picnic_full_information` (K1 without J3′) | K2 ⇒ K1 (54) |
| **GJ** (16: J1, J2, J3′, J4, J5) | **J2 ∧ J3′ ∧ J4 ∧ J5**. J1 is redundant | `picnic_full_information` (J4 without J3′); `responsive_not_known` (J3′ and J1 without J4) | **J4 ⇒ J1 under S5** (`knownFit_realised`, immediate). J2 (agency, P2) and J5 (sanctions) are not modelled here; they remain separate data |
| **GJ with CK** (16.THM3, 43) | GJ ∧ CK of fit | 43.THM1 `gj_without_ck`; `each_not_common` | CK ⇒ E (`ck_each`) |
| **Covenant over time** (05.DEF5, 58) | Committed (all) ∧ JC at s | `snapshot_breaks` (JC without commitment, breaks); `committed_not_jc` | ⇒ JC at every t ≥ s (`covenant_endures`); **does not preserve concord** (`committed_breaks_concord`) |
| **K3–K5** (11, 54) | commitment, help, regard, relationship: free data | 54.THM2 `all_combinations`; `levels_without_fit` | none with JC |
| **Covenant networks** (65, 66, 70) | consistency = fixed point = an agreement set (82.THM2) | — | a JC statement about the network's constraints |
| **Linking covenants** (86, 89) | a joint will W (P4ˢ) ∧ commitment | 86.THM2, 89.THM1 | **not** a conjunction of individual components: a joint will is needed (12.THM4). Not formalised here |
| **84's thin senses** (sameness, coincidence-as-equality, fit, settled) | JC under a uniform encoding | 84.CEX1–2 | conditional on 84.OPEN1 (challenge C1: disagreement is also a uniform overlap) |
| **Degree d** (95 `AgreeDeg`) | JC of the d-cuts | — | a JC statement, one per degree |

**Do all forms need all properties?** No. The table shows that:
- agreement-that and shared stance need no consistency;
- covenants need commitment, and GJ does not;
- GJ needs J3′, and Agr₂₃ does not;
- only the S5 forms make JC automatic.

### 2.1 Independence of the will-level components (THM-L1)

`seven_combinations`: for two parties and three outcomes, every assignment of truth values to
(JC, AllMeaningful, SharedStance) occurs **except** (T, F, T). That one is excluded by
`meaningful_of_concord`. So the single dependency is the complete one. Each case is decided on
explicit finite wills (check (f): each property holds in some case and fails in another).

---

## 3. Absence of opposition vs agreement

| notion | formal property | how it relates to JC | Lean |
|---|---|---|---|
| **neutrality** | Lᵢ = X (no stance) | invisible: adding a neutral party leaves A(P) unchanged | `neutral_party_invisible`, `jc_univ` |
| **abstention** | no stance submitted (`Option`, none) | the root reads it as neutrality. Abstention differs from neutrality only by the *act* of not submitting (P2), never by the profile | `withAbstention`, `abstention_is_neutrality` |
| **indifference** | flat evaluation (P4b) | a property of evaluation, not of will; independent of neutrality both ways (25.THM1's P4 rows) | `neutral_indifferent_independent` (immediate) |
| **ignorance** | ¬Knows of JC, or of the other's will | independent of JC; one can know JC without recognising the other's will | `jc_not_known`, `known_without_recognition` |
| **compatibility** | JC | the root itself | `JointConsistent` |
| **incoherence vs conflict** | some Lᵢ = ∅, vs all coherent and ¬JC | ¬JC is exactly their disjunction; the root conflates them | `not_jc_iff`, `incoherent_not_conflict` |
| **no pairwise opposition** | every pair consistent | does not give JC (00.CEX1); with neutral parties it holds with no stance at all | `pairwise_not_joint`, `no_opposition_no_stance` |
| **coincidence** (00.ARG1 sense) | fit or JC with *separable* responses (¬J3′) | compatible with JC, fit, concord, meaningful stances and full knowledge | `picnic_full_information`, `snapshot_padoa` |
| **identical acts** | the joint act has equal components | compatible with disjoint wills | `identical_acts_not_jc` |
| **identical outcome** | the actual outcome is in every will | compatible with no stance, or with coincidence | `realised_no_stance`, `picnic_full_information` |
| **genuine agreement** | no single definition; the forms of §2 | the most demanding modelled conjunction is AllMeaningful (or Concord) ∧ J3′ ∧ J4 (+ J2, J5 as data). Each conjunct is independent | §2 |

**Terminology hazard found.** In the log, "coincide" (09.DEF2, 10.THM2, 12.THM3, 33.THM3,
`coincidence_iff_overlap`) means **equal wills**. In 00.ARG1 "coincidence" means an **accidental
match**. These are different, and nearly opposite: 12.THM3's "necessary coincidence" is equality that
is *not* accidental. The challenge's D1 ("84.THM1 makes coincidence a case of overlap") reads the
first sense as the second. Recommendation: rename the first sense "will-equality", and keep
"coincidence" for failure of J3′.

### 3.1 Non-coincidence from existing structure

**The structure used.** These are already in the log:
- the response map g : Profile → (ι → A). This is J3's "had i's will been different…" (09.DEF6), 16's
  J3′ and 80's mechanisms;
- 09.DEF3 `DifferenceMaker` (counterpossible reading);
- 39/80 `DifferenceMakerOn R` (restricted to the possible profiles R).

`CrossResponsive g` is J3′: every party's contribution responds to some other party's will.

**Results.**
- **THM-L2 `snapshot_padoa` (00.ARG1 machine-checked).** There are two response maps with:
  - the same contributions at the actual profile;
  - the same actual profile, which is jointly consistent, meaningful and realised.

  One is cross-responsive and the other is separable. So non-coincidence is not a function of the
  snapshot (profile, acts, outcome). It needs counterfactual structure. It is a Padoa pair, as in
  25.THM1.
- **Separable responses never give J3′** (`not_cross_of_separable`). This is 16.CEX1 (picnickers) and
  16.THM1 (rectangles) in general form.
- **THM-L3 `necessary_alignment_noncoincident`.** On the one-will domain (all wills equal and
  non-empty), JC is **necessary**, and:
  - the counterpossible J3′ **holds**;
  - the restricted J3′ **fails** (`not_crossOn_of_linked`, from 80.THM1).
- **THM-L4 `necessary_jc_restricted_noncoincident`.** On the domain of all jointly consistent
  profiles, JC is necessary (by construction, check d), and even the *restricted* J3′ holds. What the
  restricted reading needs is that wills **can vary**, not that they **can conflict**.
- **`cross_not_jc`.** Non-coincidence does not give consistency: responsive parties can be opposed.

**Verdict.** Non-coincidence comes from existing structures with no new primitive. Two readings stay
available, and both should be kept (a fork, not a defect):
- **counterpossible**: always compatible with necessary alignment;
- **restricted to possibility**: compatible with necessary alignment iff the wills are not
  necessarily *linked* (12/80's one will).

The user's instruction holds: **the possibility of disagreement is required by neither reading**. 23.THM5
(necessary agreement) and 25.THM1's necessary-vs-contingent pair are preserved, and so is non-coincidence.

**The epistemic route** (Knows, CK) is a *different* non-coincidence: it excludes a lucky match from the
parties' point of view, not a causal accident. The two are independent:
- `picnic_full_information`: full knowledge, and coincidence;
- `responsive_not_known`: responsiveness, and no knowledge.

33.THM3 (interdependent knowledge-conditioned intentions are equal and generate CK) is the existing
structure in which the epistemic route also forces equality. It still does not give J3′ responsiveness
to *will*. That last point is argued, not built.

**Honest limit.** The response map formalises P4a's act law (wills → acts). 82's standing check records
that this law is stipulated and absent from the core Lean outside 80's `Mech`. So non-coincidence is
derived from existing *notions*, but it depends on that stipulated law. Neither P (the profile) nor the
tree's partitions alone determine it (`snapshot_padoa`; 80.CEX4 `padoa_mechanisms` gives the same for
surgery).

---

## 4. Decomposition: dependencies and composition

**Dependency graph** (every arrow is proved; every missing arrow has a counterexample above):

```
KnownFit ──► Realised ──► JC ◄── EachKnowsJC ◄── CommonKnowsJC
                          ▲  ▲
              Agr23 ──────┘  └────── Concord ──► AllMeaningful
                                       │
                                       └──► SharedStance ──► every party TakesStance
Covenant(s) ──► JC(t) for all t ≥ s
equal wills ∧ AllMeaningful ──► Concord
```

There are four groups of components, and they are independent of one another. Each pair has a model
with one and not the other (§1.2, §2, §3):
- **will level**: JC, stance, shared stance, distinctness, comparability;
- **epistemic**: E, CK, recognition;
- **relational / counterfactual**: J3′;
- **normative / temporal**: commitment, K3–K5.

The only cross-group arrows are the factive ones (knowledge ⇒ truth, realisation ⇒ JC).

**Composition.**

| | Lean |
|---|---|
| JC: upward closed, hereditary, reindex-invariant; not glued (pairwise ⇏ joint; exact condition = α-acyclicity, 41.THM0 / BFMY) | `jc_mono`, `jc_comp`, `jc_comp_surj`, `pairwise_not_joint` |
| SharedStance: downward closed; it is JC of the complements | `shared_anti`, `shared_iff_jc_compl` |
| **Concord: neither upward nor downward closed**, so not monotone in the wills | `concord_not_monotone` |
| Commitment composes with JC (endurance) but **not** with shared stance: widening without breach dissolves concord | `covenant_endures`, `committed_breaks_concord` (THM-L6) |
| J3′ is a property of the response map, not of the profile, so it composes freely with any profile property | `snapshot_padoa`, `cross_not_jc` |
| Comparability is prior to all the others: it decides whether a verdict exists (§5) | `trichotomy` |

So the components are **relatively independent**. A single strengthened definition would lose:
- the seven combinations;
- the two non-coincidence readings;
- the non-monotonicity of concord.

---

## 5. Comparability (00.DEF1) without fixing the matter

`HProfile` gives each party its own outcome type, its will there, and an *optional* reading into a
common matter M.
- `trichotomy` (THM-L5): exactly one of `AgreeOn`, `DisagreeOn`, ¬`Comparable`.
- `agreeOn_ofProfile`: the homogeneous profile, read by the identity, is the root.
- `incomparable_coherent`: two coherent stances, one with no reading, are neither agreeing nor
  disagreeing.

This restores 00.DEF1's third value. It does **not** answer who fixes M or its grain (challenge F1 /
94.F1). The user skipped that question, so it stays open and is not investigated here. Every result of
§§1–4 is relative to a given common X, that is, to the comparable case.

---

## 6. Audit of every result described as about "agreement"

Key to the "establishes" column:
- **JC**: joint consistency only;
- **R:x**: the richer form x;
- **C**: a conditional link between JC and a richer form;
- **N**: not about agreement of wills (selection, rules, knowledge).

The last column gives the suggested wording. "Keep" means the existing wording is already accurate.

| result | establishes | suggested terminology / correction |
|---|---|---|
| 00.CEX1 / `pairwise_not_joint`, Gluing `triangle_no_joint` | JC | "pairwise consistency does not give joint consistency" |
| 00 §2, "2 participants cannot separate sameness from compatibility" | — | **incorrect as worded**: 84.CEX1 separates them with two parties. What fails below 3 is pairwise vs joint failure |
| 01.THM2 (co-determination) | N (unity) | keep; not agreement |
| 05.THM4 | C (fit under uncertainty ⇔ JC of the leader's possible wills) | "a deferrer can guarantee fit iff the leader's indistinguishable wills are jointly consistent" |
| 05.CEX1 | R:fit without J4 | "fit (agreement in act) without equal knowledge" |
| 06.THM6 | N (convergence of choice; no wills in the model) | "the three rules select the same outcome" |
| 07.CEX1–2 | R:fit vs commitment independent | "fit breaks, commitment holds" / "commitment breaks, fit holds" |
| 09.DEF1–2 "agree" / Agr₀₉ | JC | **"jointly consistent"**; "coincide" → "will-equality" |
| 09.CEX1 | JC | "joint consistency without a leader" |
| 09.THM2, THM3, 10.THM4, 17.THM1, 26.THM5, `no_anonymous_neutral_on_disagreement`, Roles `agreementSet_anonymous/neutral` | N (rules over profiles; fitting is vacuous when ¬JC) | keep; "rule" results, conditional on JC where fitting is used |
| 09.THM4 (following is degenerate joint agreement) | R:J1–J5 in the one-will case | "following is the one-will case; its J1 is the leader's self-consistency (R7)" |
| 09.THM5 (mutual covenant) | R:commitment | "mutual commitment" |
| 09.THM6 (DeGroot) | N (opinion convergence = sameness) | "convergence of views" |
| 10.THM2 | will-equality | "mutual authority forces will-equality without content" |
| 10.THM11 | ¬JC with full knowledge | "joint inconsistency can be stable under full knowledge" |
| 11.THM1 / `k2_k1` | C (K2 ⇒ K1 ⇒ JC, `k1_jc`) | keep, adding "K1 is fit" |
| 11.THM3, 11.CEX1, 54.THM2 `all_combinations` | R:levels independent | keep; K3–K5 are normative data independent of JC (`levels_without_fit`) |
| 11.THM4, 11.COR1 | JC (subgroup pattern) | "joint-consistency pattern" |
| 11.THM5–6 (Helly), Boundaries `closed_intervals_meet` | JC | "pairwise ⇒ joint consistency for convex wills" |
| 11.THM9 (veto) | JC | "every party can destroy joint consistency", including by self-inconsistency (R3) |
| Boundaries `open_intervals_fail`, `closed_halflines_fail` | JC (infinite) | keep |
| 12.THM3 | necessary will-equality | "three structures of necessary will-equality" (not 00.ARG1's coincidence) |
| 12.THM4–7, 88.THM1–9, 89.THM1–15, 86.THM2 | R:joint will (P4ˢ) / linking covenant | keep; not JC |
| 13.THM1 | R:J1–J5 with the pre-16 J3 | "J1–J5 (pre-J3′)"; recheck under J3′ |
| 14.THM4–6, 37.THM1–2 `exec_iff_of_fits` | N / C (conditional on fit) | keep |
| 15.THM2 | R:necessary fit, under IA | "necessary fit in act ⇔ non-interference"; note it is separable (coincidence-type) by 16.THM1 |
| 16.CEX1–4, 16.THM1–4 | R:GJ | keep; add **J1 redundant given S5 J4** (`knownFit_realised`) |
| 17.THM4, 18.THM1, 28.THM1, 28.COR1, 41.THM0, 42.COR1, 47.THM3, Cyclic `*_locally_consistent`, `embed_locally_consistent` | JC (gluing of shared wills) | "local vs joint consistency" |
| 23.DEF2 "aligned" | JC | **"jointly consistent"** (frees "aligned" for shared stance) |
| 23.DEF5 Agr₂₃ | R:JC ∧ distinct | "distinct joint consistency"; distinctness is not a function of wills (`agr23_padoa`) |
| 23.THM1, Identity `aligned_of_swap_fixed`, `symmetric_but_disjoint` | C (identity + non-empty ⇒ JC) | "identity gives joint consistency" |
| 23.THM2 | Agr₂₃ vs wholeness | keep |
| 23.THM4, CEX1–2; 44.THM1–2 (Senses) | modal status of JC / fit | "senses of possible inconsistency" |
| 23.THM5 | JC ∧ distinct can be necessary | keep. Strengthened: non-coincidence also survives (THM-L3/L4) |
| 23.THM6 | necessary JC (G1), necessary fit (G2, G3) | "three grounds of necessary consistency / fit". G2 is coincidence-type |
| 25.THM1 (branching row) | modal JC | "necessary vs contingent joint consistency" |
| 25.THM6, 85.THM5 `agrThat_intensional` | R:Agr_that | keep |
| 27.THM7–8 | Agr_test vs JC | keep; "equality of reports is not consistency of wills" |
| 28.THM5 `safe_iff_product` | C (separable realisation ⇔ product) | "uncoordinated realisation"; it is exactly the coincidence case |
| 30.THM1, `necessary_coincidence_not_identity` | Agr₂₃ under necessary JC | "necessary will-equality without identity" |
| 30.THM3, 45.THM1–2, 47.THM1–2 | R:the five "meaningful" readings | M1 = "some party takes a stance" (`informative_iff`), not "each party" |
| 33.THM3–4, 36.THM1, 35.THM2 | R:epistemic (interdependent intentions) | "interdependent intentions are **equal**", not "coincide" |
| 39.COR1/CEX1, 43.THM1 `gj_without_ck`, 46.THM1 | R:epistemic | keep |
| 58.THM1 `covenant_endures`, 81.THM1 `covenant_endures_some_identification` | C (commitment ∘ JC) | "under non-narrowing commitment joint consistency endures"; it does **not** preserve concord (THM-L6) |
| 58.THM2 `end_needs_narrowing`, 58.THM5, 59.THM2 `agreement_without_beginning` | JC over time | "joint consistency ends only by narrowing"; "consistency without a first moment" |
| 58.THM6–8 | N (keepability in the tree) | keep |
| 65.THM1–3, 66.THM1–2, 70.THM1–3, 82.THM2 | JC of covenant networks | "consistent states" (already correct) |
| 72.THM1 `jointly_iff_agreement` | JC (immediate) | "joint satisfiability is joint consistency" |
| 72.THM2–3 | JC of obligations | keep |
| 80.THM1–5 | counterfactual structure (used for J3′) | keep |
| 81.THM1 `agr_relabel` | JC, whole group, fixed population | "whole-group joint consistency at a time is persistence-free" (challenge 6) |
| Persistence `agr_two_iff_merged` | JC = one merged will's coherence (= R7) | keep; it already notes the lost classification (`not_jc_iff`) |
| 82.THM1 `agreeAt_iff_graph`, 82.THM3 `overlap_hereditary`, `overlap_of_downClosed`, 82.CEX3, 82.THM5 `keep_agreement_stable`, `cond_agreement` | JC | "consistency" |
| 84.THM0–1, CEX1–4 | JC under encodings | "joint consistency under a uniform encoding generates the thin senses", conditional on 84.OPEN1 (challenge C1) |
| 85 `overlap_intensional` | JC | keep |
| 86.THM5 `regard_agree` | N (regard tracks a will) | "regard and will coincide" → "regard tracks the will" |
| 87.THM2 `overlap_invariant`, `fit_invariant` | JC / fit | keep |
| 88.CEX5 `overlap_departure` | JC over time vs joint will | keep |
| 89.THM13 `per_decision_is_unanimity` | R:procedural acceptance | keep |
| 93 "agreement is overlap; overlap is the root sense" | JC | "**joint consistency** is the root of the thin senses; the thick forms are conjunctions (this report)" |
| 95.THM1 `agreeDeg_iff_overlap` | JC of cuts | "joint consistency at degree d" |
| Consolidate `ActualAgr` / `NecessaryAgr` | R:fit / necessary fit | "ActualFit" / "NecessaryFit" |
| Unify `ov_eq_agreementSet` | JC | keep |
| DEPENDENCIES §3, "agreement senses Agr₀₉ … GK" | mixed | list them as forms with components (§2 table) |

**Count.** Most rows establish JC only. The richer-form rows are the GJ, K-level, epistemic, joint-will and covenant results. The conditional rows are 05.THM4, 11.THM1, 23.THM1, 28.THM5, 37 and 58.THM1. The remainder are rule, selection or knowledge results. **No theorem becomes false under the rename.** Every
mathematical result keeps its proof. What changes is the reading of 93's headline and 84.PHIL1's
"agreement", and the two word collisions ("coincide", "aligned").

---

## 7. Stage 00 revisited

| 00 item | status now |
|---|---|
| Starting question, "what must hold for distinct entities to share a stance toward a common matter?" | **Answered as a layering.** Each clause is a separate component: "share" = JC (or a shared stance); "stance" = AllMeaningful; "distinct" = Agr₂₃; "common matter" = comparability. No one of them gives the others (§2, §4) |
| 00.PHIL1, four usages | *that* = Agr_that (P5); *to* = commitment and covenant; *on* = sameness, JC under the singleton encoding (84.THM1). *with* (endorsement) is **unresolved**: argued only (84) |
| 00.THM1, identity collapse | **answered**: 23.THM1, 30.THM1, `agr23_padoa` (distinctness rests on more than wills) |
| 00.DEF1, comparability | **partly answered**: the three-valued verdict is formalised (`trichotomy`). Who fixes the matter and its grain stays **open** (94.F1, skipped) |
| 00.DEF2, sameness vs compatibility | **answered**: compatibility = JC = the root; sameness = will-equality; they separate with two parties (84.CEX1) |
| 00.CEX1 | **machine-checked** (`pairwise_not_joint`) |
| 00.ARG1, coincidence | **answered** in its formal core: a snapshot cannot tell (`snapshot_padoa`); J3′ tells, from existing counterfactual structure; there are two readings, both kept; it is compatible with necessary alignment (THM-L3/L4). **Open**: J3′ depends on the stipulated will→act law (82) |
| 00.ARG2, source (conformity, obedience, coercion) | **partly answered**: J6 variants (16), origin (53), surgery (80), coercion theory-relative (89). The root never sees it (R6) |
| 0 participants | **answered**: vacuous (`jc_no_parties`); Agr₂₃ excludes it |
| 1 participant | **answered**: the root is self-consistency (`jc_one_party`) |
| 3+ participants | **answered** (00.CEX1; acyclicity is the exact gluing condition, 41.THM0) |
| 00.CONJ1, agreement = consistency across entities | **true of the root exactly** (R7, `jc_iff_one_party`). **False of every richer form**: stance, distinctness, non-coincidence, knowledge and commitment are not consistency |
| 00.OPEN1, which reading is primary | **answered, conditionally and with a change of claim**. JC is the root of the *thin* senses under G_enc, conditional on 84.OPEN1 (challenge C1). There is **no single primary sense of agreement**: the thick forms are conjunctions with independent components, and JC is necessary only for the factive ones |
| 00.OPEN2, ground of identity | **open in part**: matter-relative (23.THM3); persistence (81); A1/P6 remain assumptions |
| 00.OPEN3, "own disposition" | **open** (16.OPEN2; J6 variants unresolved) |
| §4 instruction 2, distinct functions in intrinsic unity | **supported**: necessary JC with distinctness and non-coincidence (23.THM6, 30.THM1, THM-L3) |

---

## 8. Standing checks

- **(a) Free vs derived.** Each Lean section opens with its free parameters:
  - profiles;
  - records σ;
  - states and information;
  - the response map g and the domain R;
  - trajectories;
  - per-party types and readings.

  Derived: agreement sets, events, E/CK, difference-making.
- **(b) Hypotheses in summaries.** These are stated: S5 for J4 ⇒ J1; ι ≠ ∅ for `each_jc` and
  `not_cross_of_separable`; two parties and three outcomes for THM-L1; a given common X outside §5.
- **(c) Greek and Hebrew.** None used.
- **(d) Immediate or by construction.** Immediate:
  - all bridges;
  - R6, R7, R8;
  - `ck_each`, `each_jc`, `knownFit_realised`, `realised_jc`, `agr23_jc`;
  - `abstention_is_neutrality`, `neutral_indifferent_independent`.

  By construction: THM-L4's necessity (the domain is defined as the JC profiles), and the form
  conjunctions themselves.
- **(e) Layer.** The file adds no primitive. Its content is derived (layer 2): stances, shared stance,
  distinctness on records, J3′ over 09.DEF3/80, commitment over 58. The response map is P4a's act law,
  already a stipulated layer-2 datum (82).
- **(f) Every criterion can fail.** Each component holds in some model and fails in another:
  - JC, stance, shared: `seven_combinations`;
  - J3′: `gResp` vs `gSep`;
  - J4: `picnic_full_information` vs `responsive_not_known`;
  - E/CK: `each_not_common`;
  - commitment: `committed_not_jc` vs `snapshot_breaks`;
  - comparability: `trichotomy` cases.
- **(g) Proofs by `rfl` / `Iff.rfl`.** `jc_iff_overlapAgr_id`, `jc_iff_jointlySatisfiable` and
  `shared_iff_jc_compl` are definitional. The distinction they bear (JC vs agreement) is in their
  *statements*: the same notion appears for obligations. That is the point of the rename, not a
  hidden result.

## 9. Open items left by this work

1. 94.F1 (who fixes X, its grain) is untouched, by instruction.
2. J3′ rests on the stipulated will→act law (82). Deriving that law would make non-coincidence fully
   core.
3. "Agree with" (endorsement) has no formal component.
4. The J6 variants (source, 00.ARG2/OPEN3) are not layered here.
5. Linking covenants (86/89) need a joint will. Whether they fit the component scheme at all, or are
   a separate form, should be recorded as a kept fork, not forced.
