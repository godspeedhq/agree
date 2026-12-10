# 31 — Adversarial audit: a sceptic's reading of stages 00–30

*Stage 31. Date: 2026-12-10. The fourth audit; the first done explicitly in the posture of a sceptical
mathematician trying to invalidate the work.*

## Plain-language summary

The user asked us to read the investigation from time to time as a hostile mathematician would. The
sceptic looks for:
- circular definitions and hidden assumptions;
- vacuous truths and over-restrictive definitions;
- unjustified generalisations, and the word "agreement" used in shifting senses;
- finite/infinite boundaries;
- results that are correct but uninformative;
- "discoveries" that merely restate known theorems.

It also asks where the literature contradicts us. This stage records what such a reading finds, including
our own failed attempts.

**What the sceptic finds:**

1. **Plurality is assumed, not derived.** Every definition of "distinct" in the log takes parties that
   are already labelled as several. The investigation explains what distinguishes parties *given* that
   there are several. It does not derive that there are several. This is a standing assumption, now
   stated as one.
2. **"Agreement" with zero or one parties is vacuous in the stage-09 sense.**
   - With no parties at all, everything counts as agreed.
   - With one party, its agreement set is just its own will.

   Both facts are machine-checked. The stage-23 sense excludes these cases; the stage-09 sense does not.
   From now on each sense gets its own name.
3. **A finite/infinite boundary in an early theorem.** "Intervals that overlap two at a time all
   overlap" (stage 11) is true for finitely many closed intervals. It fails for infinitely many open
   ones, and even for infinitely many closed but unbounded ones (machine-checked). The exact condition
   is finiteness or compactness. This is the third finite/infinite boundary found (with 24.REV1 and
   28.REV5).
4. **An overclaim of independence.** Stage 21 called five kinds of freedom "pairwise independent"
   but exhibited only 7 of the 19 separations needed. Stage 26 exhibited all the one-way separations
   for its eight roles, but not that each pair can occur together. Both claims are corrected.
5. **Much of what is machine-checked is mathematically shallow.** That is fine, but it must be said
   plainly. The value of the formalisation has been in **exposing hypotheses** (six so far), not in
   proving deep theorems. Several "results" are standard facts in new words. They are listed, with
   their known sources.
6. **One point of tension with the literature.** Major philosophical accounts of shared intention
   build in common knowledge. Stage 16 found common knowledge unnecessary except for simultaneous
   action over unreliable channels. The two claims concern different things: the **concept** of shared
   intention versus the **function** of coordination. That is recorded as a tension to investigate, not
   as a win.

---

## 1. Circular definitions

| Suspect | Verdict |
|---|---|
| Distinctness (23.DEF1, 30.THM1) defined through swapping **labelled** parties | **Not circular, but presupposing.** Plurality is primitive (identity by index, 01.ASM1). **31.ASM1**, made explicit: *the investigation assumes a given plurality of parties; it characterises distinctness among them, not their being many.* |
| Weak discernibility: an irreflexive relation "between them" | Already flagged (10.PHIL2): it may presuppose two. It remains open (30.OPEN2) |
| Commitment = a will about one's own future will (14.DEF9); restraint from commitment (29) | **Layered, not circular.** First-order will, then a second-order constraint on it. 29.THM3 shows the second layer is not definable from the first plus preferences |
| Authority from commitment (10.DEF1); leadership from difference-making (09) | Not circular: authority uses commitment and leadership uses rules over profiles. Neither presupposes the other (26.THM1) |
| Agreement (09) from wills, and wills read off agreement in examples | Not circular: wills are primitive (25), and agreement is defined from them |

## 2. Hidden assumptions found to date

| Found in | Hidden assumption | Status |
|---|---|---|
| 24.REV1 | finitely many parties ("sole difference-maker ⇒ dependence") | explicit; machine-checked both sides |
| 24.REV3 | outcomes do not mention parties (identity ⇒ alignment) | explicit; machine-checked both sides |
| 24.REV4 | non-empty output type (factorisation) | explicit |
| 27 | at least one act (characterisation of sufficiency) | explicit; machine-checked both sides |
| 28.REV1 | "local agreement" read as LC rather than LK | explicit; machine-checked counterexample |
| 31.REV1 (here) | 11.THM6 needs finitely many intervals, or bounded closed ones | explicit; machine-checked both sides |
| 31.ASM1 (here) | a given plurality | made a standing assumption |

## 3. Vacuous and near-vacuous truths

**31.THM1 (vacuity at n = 0 and n = 1) [general; machine-checked].** With no parties A(P) = X
(`agreementSet_no_parties`); with one, A(P) = L₁ (`agreementSet_one_party`).

**31.REV2 (named senses of "agreement").** To stop equivocation, the following names are used from now
on:
- **Agr₀₉** (alignment): A(P) ≠ ∅. Defined for any number of parties; vacuous at n = 0.
- **Agr₂₃**: Agr₀₉ together with distinctness on the matter, which needs n ≥ 2 (23.DEF5).
- **Agr_J**: genuine joint agreement, J1–J6 (16).
- **Agr_that**: acceptance of a common proposition (P5). Vacuous on necessary truths under coarse
  semantics (25.THM6).
- **Agr_test**: equality of reports (27.THM8). Evidence only under the conditions there.
- **GE / GK**: collective existence and consistency of sub-group wills (28).

**Other near-vacuous statements, flagged:**
- 23.THM5, "agreement needs no possible disagreement": true largely by definition of Agr₀₉.
- 30.THM3 (M5): true by definition.
- Fitting is vacuous when A(P) = ∅ (24).
- 10.THM9: with one outcome, nothing to break.

Each remains as stated, with its status visible.

## 4. Over-restrictive definitions

| Definition | Restriction | Consequence |
|---|---|---|
| will as a bare set (08 H10) | no degrees of acceptance | bag-valued agreement (28.ARG3(ii)) and partial acceptance are not expressible |
| knowledge as partitions (S5) | factive, with perfect introspection both ways | no unknowing ignorance. Belief (27.DEF1) is the non-factive alternative; S5's introspection is not argued for |
| IA as a product | the stit general case keeps relations (25.THM5) | none: the restriction is a condition, not an assumption |
| LK (exact projections) | strong local condition | it is what the theorem needs (28.THM3). It is not a natural "local agreement" |
| coarse propositions | logical omniscience | Agr_that trivial on necessary truths (25.THM6) |

## 5. Unjustified generalisations

**31.REV3 (of 21.THM1 and 26.THM1: "pairwise independent").** For k notions, pairwise
independence needs, for every ordered pair (A, B), a model with A and not B (k(k − 1) separations), and
for every pair a model with both.
- **26.THM1** (eight roles) gives, for each role, a model where it alone is present. That supplies all
  56 one-way separations. *(Withdrawn in 37.REV4: selection and execution coincide as defined.)* Co-occurrence of each pair was not shown, but follows by combining the two
  models side by side on separate matters.
- **21.THM1** (five freedoms) gives **7** rows against the **20** one-way separations required (less
  the definitional F-open ⇒ F-will-alone). So **most separations were asserted, not shown**. The claim
  is downgraded to [partially shown: 7 of 19 separations exhibited]. The rest are 31.OPEN4.
  *(Miscounted: the rows supply 11 (34.REV1). All are now shown, 34.THM1.)*
- **30.THM3**'s independence of the five readings of "meaningful" is likewise sketched, not exhibited
  pair by pair. It is marked as such.
- Whether every pair co-occurs **on the same matter** is a further question, not answered.

The sceptic's point stands: "independent" was used for a weaker thing than was shown.

**31.REV1 (of 11.THM6).** "Intervals that meet two at a time all meet" holds for finitely many closed
intervals (`closed_intervals_meet`). It fails for infinitely many open intervals (`open_intervals_fail`)
and for infinitely many closed unbounded ones (`closed_halflines_fail`). The informal statement did not
say "finitely many". Helly (11.THM5) did, and is correct.

**Other "for any n" claims re-checked:**
- 09.THM3: holds for any index type (machine-checked).
- 17.THM1: any index type, including the empty one (24.REV2).
- 10.THM4: finite only (24.REV1).
- 28.THM1: no finiteness needed.
- 28.COR1: finitely many relations.

## 6. Correct but uninformative; known results in new words

| Result | Honest description | Known as |
|---|---|---|
| 01.THM1 | standard | the factorisation lemma (a function factors through another iff kernel inclusion) |
| 09.THM3 | a one-line symmetry argument | — |
| 10.THM2 | antisymmetry of ⊆ | — |
| 10.THM8, 17.THM1 | standard | Moulin's anonymity/neutrality conflict (two-party case); Buridan |
| 26.THM6 | standard trade-offs | social choice: resoluteness vs anonymity and neutrality; randomisation and defaults as escapes **[REF? — standard]** |
| 27.THM1 | the finite deterministic case of a standard measurable-selection fact | in the spirit of Blackwell's comparison (28.REF2) |
| 27.THM4 | standard | Halpern & Moses' distributed knowledge. Handbook ch. 1, Example 1.4, is essentially the same example |
| 27.THM5 | standard | garbling and redundancy, the deterministic half of Blackwell |
| 27.THM2 | possibly known; not checked | the failure of sufficient partitions to have a least element |
| 28.THM3 | likely known in database theory; not checked | pairwise compatibility vs pairwise consistency |
| 28.THM5 | elementary | product sets |
| 29.THM2 | elementary constrained optimisation | — |
| 30.THM1 | 08.THM4 (automorphisms), restated | — |

**31.ARG1 (what the Lean work has and has not done).** Of the 61 machine-checked statements, the
substantial contribution is **six exposed hypotheses** (§2), not the difficulty of any proof.
Formalisation has acted as a discipline on statements. It has not yet verified anything a competent
reader would doubt. This is the intended role at this stage, and it should be described that way.

## 7. Where the literature disagrees

**31.ARG2 (common knowledge).** Bratman's and Lewis's accounts make common knowledge part of shared
intention or convention **[REF✓ via SEP, citation-level, 09; content as summarised]**. 16.ARG3 found
common knowledge needed only for simultaneous coordination over unreliable channels (Halpern–Moses).
- **Not a contradiction:** the literature states a condition in the **concept**; 16 tested what
  **coordination success** requires.
- **But a real tension:** if the concept requires common knowledge while successful joint action does
  not, then either the concept includes something that does no work in coordination, or the work it
  does is elsewhere (for example in J3′, responsiveness, or in the reflexive structure of commitment).
- Recorded as **31.OPEN1**, to investigate, not to defend.

> **[REV] 33.REV1, 33.REV3.** The Bratman reference is downgraded to [REF?] (not stated in the SEP entry
> read). Answered in 33.ARG1: common knowledge is forced by mutual epistemic conditioning or
> transparency, and absent under one-way responsiveness. The suspicion that it "does no work" is
> withdrawn.

**31.ARG3 (Gilbert on rescission).** Gilbert's view that joint commitments cannot be rescinded
unilaterally ([REF?], 12) takes the second horn of the dissent dilemma (17.THM3). That is consistent
with our result, which says the horns are exhaustive and does not choose between them.

**31.ARG4 (Arrow).** Arrow forces a dictator when a joint **ranking** is required (26.THM6(d)); with
infinitely many voters it does not (28.REV5). Our framework avoids Arrow by aggregating wills into
outcomes. This is a difference of setting, not a contradiction. Requiring a joint evaluation would
bring Arrow in full.

## 8. Failed attempts and rejected hypotheses in this phase (kept as history)

- 24: a Lean lemma that only restated its hypothesis (removed; 25 note in `Primitives.lean`).
- 27: `sufficient_iff` first stated without "at least one act", and false as stated (Lean found the
  empty case).
- 28: the parity construction for CONJ1 fails on the hypergraph of all three-element subsets of four
  parties.
- 28: 18.THM1's correspondence with BFMY was too loose: rejected and restated.
- 29: a Lean lemma "the chosen act is available" that only restated its type (not stated).
- 31: "closed intervals suffice" for the infinite case (refuted by closed half-lines).

## 9. Open questions

- *(Answered in 33.ARG1.)* **31.OPEN1** The common-knowledge tension (ARG2): does the concept of joint agreement require
  common knowledge for reasons other than coordination?
- *(Answered for freedoms in 34.COR1; open for roles.)* **31.OPEN2** For which pairs of roles (26) and freedoms (21) can both occur on the **same** matter?
- **31.OPEN3** Check the "possibly known" rows of §6 against the literature.
- *(Answered in 34.THM1.)* **31.OPEN4** Supply or refute the 12 missing separations of 21.THM1.

> **[REV] 32.REV3–4.** 15.THM2 joins the restated-theorems table (a restatement of surjectivity under
> IA). The axiom report used by this audit missed nested namespaces; fixed in 32.
