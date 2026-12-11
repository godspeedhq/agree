*Consolidation report (stage 100), written by an independent agent and kept verbatim as evidence; see notes/100-the-outcome-space.md.*

# The outcome space and its grain as explicit parameters (94.F1)

*Bounded investigation before consolidation. Lean: scratchpad `OutcomeSpace.lean`, namespace
`Agree.OutcomeSpace`. It imports `Agree.AgreementLayers` (stage 98). It was checked with
`lake env lean` from `lean/`: no errors and no warnings. It has 68 theorems. Axioms: 26 use
propext, Classical.choice and Quot.sound; 30 use propext and Quot.sound; 4 use propext only; 8 use
none. No repo file was modified.*

## Plain-language summary

- **Every agreement claim is relative to a frame.** The frame is:
  - the fine outcome set X;
  - a grain q : X → Y (a partition of X);
  - for wills not formulated at that grain, a **reading mode**: *outer* (a coarse outcome is
    acceptable if some refinement is) or *inner* (if every refinement is).

  With these fixed, the verdict agree / disagree / incomparable is a function. Homogeneous frames
  are always comparable. "Incomparable" arises only when some party has no reading into the common
  matter.
- **The grain changes the verdict.** The same fine wills ("noon" vs "one o'clock") disagree at the
  grain of times and agree, indeed are in concord, at the grain "meet or not" (`grain_matters`).
- **Under the outer reading, coarsening can only create joint consistency, never destroy it.**
  Joint consistency is upward closed in the grain lattice. A coarsening reflects disagreement for
  every profile only if it is injective, that is, only if it is no coarsening at all.
- **The inner reading is the opposite.** Coarsening can destroy joint consistency but never create
  it.
- **The two readings coincide exactly on saturated wills** (wills that are unions of grain cells).
  Outer and inner are the two adjoints of pullback (image ⊣ preimage ⊣ inner). So they are
  canonical, not ad hoc.
- **Establishing the space does not need a prior agreement.** The verdict needs a *given* frame,
  not an *agreed* one.
  - If one demands that every space be established by a strictly *earlier* agreement over candidate
    spaces, the demand is a vicious regress unless some level is fixed otherwise: given, discovered,
    mapped, or a single candidate (`grounded_of_prior`).
  - If one demands agreement at every level *at once*, there is no regress, but the demand is
    satisfiable trivially (`tower_satisfiable`).
- **Agreement about the matter and agreement within it are independent** (all four combinations
  occur, with meaningful stances). Even unanimous agreement on the matter does not fix the verdict
  within it: *which* grain is agreed decides it.
- **Ignorance of the identification is not incomparability.** In one model a common matter exists
  and is known to exist, and the true verdict is agree or disagree, yet the observer cannot tell
  which. In another model there is no reading at all. The wills are the same in both. Also, the bare
  *existence* of a common space is trivial: everything maps to a point. So incomparability is
  meaningful only relative to a class of admissible readings, which is a further parameter.
- **Origin is idle for the verdict, but not for power.** This holds by construction: the verdict is
  a function of the frame and the wills. Legitimacy is a separate conjunct.
  - Whoever fixes the grain has real power: every coherent profile with a shared stance, even one in
    conflict, is in concord at some surjective binary grain (`grain_manufactures_concord`).
  - That is a legitimacy and manipulation question (89, 97). It does not show the verdict depends on
    origin.
- **Verdict (f).** The mechanism that establishes the space is independent of the foundational
  mathematics. Keep (X, grain, readings, mode, admissible class) as explicit assumptions of every
  claim and defer the mechanism. No theory of negotiation or authority is needed.

---

## Definitions (OS.DEF1)

| name | definition | status |
|---|---|---|
| `Verdict` | agree, disagree or incomparable | — |
| `verdict H` | agree if `AgreeOn H`; else disagree if `DisagreeOn H`; else incomparable (98's `HProfile`) | derived |
| `frameH q P` | homogeneous frame: each party's space is X, read by the grain q : X → Y | free (X, Y, q, P) |
| `push q P` | outer reading: i ↦ q '' Pᵢ | derived |
| `pull q Q` | pullback: i ↦ q⁻¹ Qᵢ | derived |
| `inner q P` | inner reading: i ↦ {y ∣ every x with q x = y is in Pᵢ} | derived |
| `Saturated q L` | q⁻¹(q L) = L (L is a union of cells) | derived |
| `KnowsVerdict π H ω v` | the verdict is v at every candidate identification ω′ with π ω′ = π ω | derived from free π and H : Ω → HProfile |
| `KnowsComparable` | likewise for `Comparable` | derived |
| `Origin ι` | external, discovered, joint, imposed i, authorised, mapped (cases 1–6) | free |
| `Scenario` | (origin, HProfile) | free |
| `LegitClaim legit s` | `AgreeOn s.H ∧ legit s.origin` | free legit |

**(a) Free vs derived.**
- *Free:* ι, X, Y, the grain q (or per-party readings rᵢ), the reading mode, profiles, candidate
  grain families, observer partitions π, origins, legitimacy predicates.
- *Derived:* images, preimages, inner sets, saturation, verdicts, knowledge of verdicts.
- The reading mode is not a Lean object. It is the choice between `push` and `inner`. 98's
  `AgreeOn` hard-wires the outer mode (see Doubts).

## Results

Tags: [general], [model], [immediate] (rfl, Iff.rfl, or one unfolding), [by construction].

### §0 Explicit frames

**OS.THM0 (`verdict_agree_iff`, `verdict_disagree_iff`, `verdict_incomparable_iff`) [general;
immediate from 98's `trichotomy`].** The three-valued verdict is a well-defined function of the
HProfile.

**OS.THM1 (`frame_comparable` [immediate], `agreeOn_frame_iff` [one unfolding], `verdict_frame`
[general]).**
- A homogeneous frame (X, q) is always comparable.
- Its verdict is agree iff `JointConsistent (push q P)`, and otherwise disagree.
- So "incomparable" needs heterogeneous spaces or a missing reading.

### §1 Refinement and coarsening (question c)

Hypotheses are as stated in each row. "Surj" means the grain q is surjective.

| property | pullback of Y-wills to X | outer coarsening (image) of X-wills | inner coarsening |
|---|---|---|---|
| joint consistency | always reflected (`jc_of_jc_pull`); preserved iff surj (`jc_pull_iff`); **lost** without surj (`jc_pull_not_surj`, CEX) | **preserved** (`jc_push`); **can be created** (`coarsening_creates_concord`, CEX) | **reflected** under surj (`jc_of_jc_inner`); **can be destroyed** (`inner_destroys_jc`, CEX) |
| disagreement (¬JC) | preserved and reflected under surj (from `jc_pull_iff`) | **can be lost**; reflected for all two-party profiles **iff q is injective** (`push_reflects_iff_injective`) | preserved (contrapositive of `jc_of_jc_inner`); can be created |
| shared stance | iff under surj (`shared_pull_iff`) | coarse ⇒ fine under surj (`shared_of_shared_push`); **can be lost** (`coarsening_loses_stance`) | — |
| meaningful stance | iff under surj (`meaningful_pull_iff`) | coherence is exactly preserved (`coherent_push_iff`, immediate); a stance cannot be created (`takes_of_takes_push`, `meaningful_of_meaningful_push`, surj); **can be lost** (`coarsening_loses_stance`) | — |
| concord | iff under surj (`concord_pull_iff`) | **can be created from conflict** (`coarsening_creates_concord`) and **lost** (trivial grain) | — |
| realisation / fit | pointwise: x fits iff q x fits (`realised_pull_iff`, immediate) | preserved (`realised_push`); **coarse fit without fine fit** (`coarse_fit_not_fine`, CEX) | — |
| cross-responsiveness (J3′) | coarse-induced responsiveness gives fine (`responds_of_pull`) | coarse responsiveness lifts to fine under surj (`responds_lift`) | — |
| J3′ lost | — | — | responsiveness to a fine distinction vanishes at the trivial grain (`responsiveness_lost`, CEX) |

**OS.THM2 (saturation) [general].**
- `saturated_iff`: a set is saturated iff it is closed under having the same cell.
- `saturated_pull` [immediate]: every pullback is saturated.
- `jc_push_iff_of_saturated` (needs ι ≠ ∅): on saturated wills, outer coarsening reflects joint
  consistency.
- `inner_eq_push_of_saturated` (surj): on saturated wills, inner = outer.

**OS.THM3 (adjunctions) [general].**
- `push_subset_iff` [immediate, Mathlib]: image ⊣ preimage.
- `pull_subset_iff_inner`: preimage ⊣ inner.
- `inner_subset_push` (surj): inner ⊆ outer.

Outer and inner are the canonical left and right "coarse readings" of a fine will.

**OS.CEX1 (`coarsening_creates_concord`) [model].**
- Fine outcomes: noon, one, no meeting. The wills are {noon} and {one}.
- Fine level: not jointly consistent, all meaningful, with a shared stance (both exclude "no
  meeting").
- At the grain "meet or not": concord, with all meaningful.

Check (f): this is not vacuous. Each property fails somewhere else: concord fails at the fine level,
and meaningfulness fails at the trivial grain.

**OS.CEX2 (`inner_destroys_jc`) [model].**
- Both parties will {noon}.
- Inner reading at "meet or not": empty, so not jointly consistent.

**OS.CEX3 (`responsiveness_lost`) [model].**
- The response is `gFine P i := (true ∈ P(¬i) ↔ false ∈ P(¬i))`. It is cross-responsive.
- The response induced on the trivial grain is constant.

### §2 The grain lattice

**OS.THM4 (`push_comp` [immediate], `jc_coarser` [general]).** Under the outer reading, joint
consistency is upward closed in the grain order.
- Agreement at a grain gives agreement at every coarser grain.
- Disagreement at a grain gives disagreement at every finer grain.

**OS.THM5 (`robust_agree_iff_finest`, `robust_disagree_iff_coarsest`) [general].** Take a family of
candidate grains, all factoring through a finest one.
- Agreement at every candidate is equivalent to agreement at the finest.
- Dually, disagreement at every candidate is equivalent to disagreement at the coarsest.

So a dispute about the grain matters for the verdict only if the verdicts at the finest and the
coarsest candidates differ.

**OS.THM6 (`grain_matters`) [model].** The same fine wills give verdict disagree at the grain id and
agree at `meetGrain`.

**OS.THM7 (`jc_trivial_grain_iff`, `trivial_grain_no_stance`) [general].**
- At the one-point grain, joint consistency is each party's coherence.
- At that grain, no coherent will takes a stance.

**OS.THM8 (`grain_manufactures_concord`) [general].**
- *Hypotheses:* ι ≠ ∅; every will is coherent; there is a shared stance.
- *Conclusion:* there is a **surjective** q : X → Bool with concord and all meaningful at q. This
  holds whether or not the fine profile is jointly consistent.
- *Caveat (check d):* the grain is built from the wills ("willed by someone or not"). This is
  82.CEX3's trivialisation moved to the grain. Its content is about the power of whoever chooses the
  grain, not about agreement.

### §3 Different spaces per party (case 6)

**OS.THM9 (`refinement_imp_coarsening`) [general].**
- *Setting:* each party has its own space Xᵢ, a map pᵢ from a common refinement Ω, and a map rᵢ to a
  common coarsening M, with rᵢ ∘ pᵢ = c for all i.
- *Conclusion:* joint consistency of the pulled-back wills on Ω gives `AgreeOn` at M.
- *Converse fails* (OS.CEX1, with p = id and r = meetGrain). The verdict at the meet (common
  refinement) and at the join (common coarsening) can differ.

**OS.THM10 (`independent_aspects_jc`, `join_of_independent_trivial`,
`independent_aspects_talk_past`) [general].** Take two parties whose wills are about independent
coordinates (time vs place, Ω = X₁ × X₂):
- coherent wills are always jointly consistent on Ω;
- every common coarsening is constant;
- so at any common coarsening both wills read as the same singleton.

Formally this is "talking past each other": no conflict, and no common stance.

**OS.THM11 (`comparable_unit`) [general].** Any family of wills, on any spaces, is comparable via
Unit. There, `AgreeOn` holds iff every will is non-empty.

So the mere existence of a common space is trivial. Incomparability (00.DEF1) is only meaningful
relative to a fixed common matter M and a class of admissible readings.

### §4 About vs within (question b)

**OS.THM12 (`about_within_independent`) [model].**
- *Setting:* meta-wills over two candidate grains, and within-wills on the fine space.
- *Conclusion:* for every (a, b) ∈ Bool², meta joint consistency holds iff a, and within joint
  consistency holds iff b. All stances at both levels are meaningful
  (`meaningful_singleton_bool`, `meaningful_singleton_fin3`).

**OS.THM13 (`agreed_grain_decides`) [model].**
- Unanimity on "the matter is the time" goes with disagreement within.
- Unanimity on "the matter is whether we meet" goes with agreement within.
- The fine wills are the same in both.

So agreement about the matter does not determine agreement within it, even when the within-verdict
is taken at the agreed grain.

### §5 Regress (question a)

**OS.THM14 (`no_infinite_descent`, `grounded_of_prior`) [general].**
- *Hypothesis:* if level n's space is established by agreement at level n+1 (est n = true), then
  that agreement is strictly earlier in ℕ-time.
- *Conclusion:* above every level there is a level **not** established by agreement.
- *Reading:* the priority requirement makes "always by agreement" a vicious regress.

**OS.THM15 (`tower_satisfiable`) [immediate].** Requiring joint consistency at every meta-level
simultaneously is satisfiable, by neutral meta-wills. It is not vicious, but it is uninformative
(98's R2).

**OS.THM16 (`singleton_meta_jc`, `singleton_meta_no_stance`) [general].** Over a single candidate,
meta-agreement is mere coherence, and no coherent meta-will takes a stance. This is where a tower
bottoms out without a further agreement.

### §6 Incomparability vs ignorance (question d)

**OS.THM17 (`knows_of_injective`) [immediate].** Under full information the verdict is known.
Ignorance adds no fourth verdict value.

**OS.CEX4 (`insufficient_knowledge`, with `Hk_true` and `Hk_false`) [model].**
- *Setting:* the candidate identifications are id and not for party false (87.CEX1). The wills are
  {true} for both parties. The observer has no information.
- *Results:*
  - the profile is comparable in every candidate, and the observer knows it;
  - the verdict is agree in one candidate and disagree in the other, never incomparable;
  - the observer knows no verdict.

**OS.CEX5 (`genuine_incomparability`, `Hg_incomparable`) [model; by construction].** Party false has
no reading at all. The verdict "incomparable" is known under any partition.

**OS.THM18 (`same_wills`) [immediate, rfl].** CEX4 and CEX5 have identical wills. The difference lies
only in the identifications.

**OS.CEX6 (`unknown_comparability`) [model].** In a mixed candidate set, the observer knows neither
whether the profile is comparable nor the verdict.

### §7 Origin (question e)

**OS.THM19 (`origin_idle`) [by construction].** Scenarios with the same HProfile get the same verdict.

**OS.CEX7 (`legitimacy_padoa`) [model; by construction].**
- *Setting:* the same `Hk true`, with origin external in one scenario and imposed by party false in
  the other.
- *Results:* both verdicts are agree. With legit := "not imposed", the legitimacy-qualified claim
  holds in one scenario and fails in the other.
- *Check (f):* the verdict does vary in other models (`Hk_false`), so the equality is not forced.

**ARG1 (where origin really bites).** Origin acts on the verdict only by choosing the frame (X, q,
mode). Under the outer mode the chooser can:
- create agreement (OS.THM8, `jc_coarser`);
- not destroy it (`jc_push`).

Under the inner mode the chooser can destroy agreement (`inner_destroys_jc`). On saturated wills
there is nothing to manipulate between modes (OS.THM2). Coarsening can still create concord when the
wills are formulated at the fine grain.

## Verdicts

**(a) Regress.**
- *What the verdict needs.* The verdict needs a **given** frame, not an agreed one. No definition
  is circular: the verdict at level 0 never mentions level 1.
- *Establishment by agreement.* "Establishing X by agreement" (case 3, and case 4 read as
  acceptance) is joint consistency over a candidate set C. C is itself a given space with its own
  grain: the same structure one level up.
- *Priority (vicious unless grounded).* If each space must be established by a strictly earlier
  agreement, the regress is vicious unless it is grounded. It bottoms out at a level fixed
  non-agreementally:
  - case 1 (external);
  - case 2 (discovered, which is epistemic and involves no agreement);
  - case 6 (maps given as structure);
  - case 5, *if* the authority's standing is not itself agreed (otherwise it is 89's own tower);
  - or a singleton candidate set (OS.THM16).
- *Simultaneous agreement: no regress, no content.* If agreement at every level is required at
  once, there is no regress but also no content (OS.THM15).
- *When meta-agreement is needed at all.* It is needed only in grain-sensitive cases (OS.THM5).

**(b) About vs within.** They are independent (OS.THM12). Agreeing about the matter does not fix the
verdict within it (OS.THM13).

**(c) Refinement and coarsening.**
- Pullback along a surjective grain preserves and reflects everything tested.
- The outer reading preserves joint consistency, fit and coherence. It can create joint
  consistency, concord and fit, and can lose stance, shared stance, disagreement and responsiveness.
- The inner reading is the mirror image for joint consistency.
- Saturated wills make both readings lossless.

The table in §1 is the precise statement.

**(d) Incomparability vs ignorance.** They are separated with identical wills (OS.CEX4–6).
Ignorance is a property of the knowledge layer over candidate identifications (87's fixed
identification), not a fourth verdict value. Genuine incomparability is relative to an admissible
class of readings, since existence alone is trivial (OS.THM11).

**(e) Origin.**
- Origin does not affect the validity of the verdict. That holds by construction, and it is the
  right construction, because the verdict depends only on the frame and the wills (THM19, CEX7).
- Legitimacy is a separate conjunct.
- The genuine exception is causal, not logical: whoever fixes the grain can manufacture concord
  (THM8). Whether an agreement reached inside an imposed or unauthorised frame *binds* belongs to
  97's binding norm and 89's sources of legitimacy. It does not belong to the verdict.

**(f) Recommendation.**
- **Independent; keep as explicit assumption; defer.** Every claim should be written
  JC_{X,q,mode}(P), with comparability relative to (M, admissible readings).
- The canonical case is wills saturated at the grain, where the mode is idle.
- No foundational deficiency was found that a theory of negotiation or authority would repair.
- One genuine addition to the parameter list was found: the **reading mode**. It is needed whenever
  wills are finer than the grain at which the claim is made.

## Standing checks

- **(b) Hypotheses.**
  - Surjectivity of q is required by the "iff" rows and by `responds_lift`.
  - ι ≠ ∅ is required by `jc_push_iff_of_saturated` and `grain_manufactures_concord`.
  - `push_reflects_iff_injective` is for two-party profiles.
  - THM14 assumes ℕ-time and strict priority.
  - CEX4–6 use a constant observer partition.
- **(d)/(g) Immediate or by construction.**
  - *Immediate:* THM0, `frame_comparable`, `agreeOn_frame_iff`, `realised_pull_iff`,
    `coherent_push_iff`, `push_subset_iff`, `push_comp`, `saturated_pull`, THM15, THM17, THM18.
  - *By construction:* THM19, CEX5 and CEX7. The origin-idleness is a design decision, defended in
    the verdict on (e), and the Lean does not prove it is forced.
  - *Substantive:* the §1 counterexamples, `push_reflects_iff_injective`, the adjunction
    `pull_subset_iff_inner`, THM4–5, THM8–10, THM14 and CEX4.
- **(f) Every criterion can fail.** Each property in the §1 table holds in some model here and fails
  in another. The verdict varies (`Hk_true` vs `Hk_false`), and so does comparability (CEX4 vs CEX5).
- **No new primitives.** Everything is defined over 98's `JointConsistent` and `HProfile`. `Origin`
  and `legit` are free labels used only to show they are idle.

## Doubts

1. **98's `AgreeOn` hard-wires the outer (image) reading.** That is the *generous* mode: per OS.THM4
   it can only make agreement easier as readings coarsen. A per-party reading that merges distinct
   outcomes therefore biases towards "agree". This should be flagged in the layers note.
2. **OS.THM8 is close to a trivialisation.** It shows the power of whoever chooses the grain, but
   its grain is gerrymandered from the wills. A fair restriction would require the grain to be fixed
   before the wills, which is exactly an origin or timing condition. That suggests origin matters
   for *manipulation-resistance*, which I did not formalise.
3. The meta-level is modelled as joint consistency of meta-wills over a finite candidate set. A
   richer "agreement about X" (concord, acceptance under authority) was not modelled.
4. THM14's viciousness depends on strict priority in discrete time. With dense or ill-founded time
   (59's "agreement without beginning"), an ungrounded tower is consistent. The regress verdict is
   therefore conditional on well-founded time.
5. Case 6 with Galois connections between *different* partitions of a common base was treated only
   through meet and join (THM9–10). Non-commuting squares (parties' maps to M that disagree on Ω)
   were not examined.

## Questions for the user

1. **Reading mode.** Should a fine will be read at a coarser grain by the outer reading (current
   `AgreeOn`), by the inner reading, or should claims be restricted to wills saturated at the grain?
2. **Incomparability.** Should it be relative to an explicit class of admissible readings? One
   candidate is readings under which every coherent stance stays meaningful, which would exclude
   the trivial Unit reading of OS.THM11.
3. **Grain manipulation.** Should OS.THM8 be recorded under 89, as a legitimacy item ("the frame
   must be fixed independently of the wills"), or left out of scope?
