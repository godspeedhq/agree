*Consolidation review report (stage 94), written by an independent agent and kept verbatim as evidence. Repairs and responses are in notes/94-consolidation-review.md.*

# Adversarial challenge to 93 ("the foundational census is closed")

Target: the claim in `notes/93-census-closed.md` that every foundational question has been addressed
and that what remains is extensible. Read: 00, 25, 57 (outline), 68, 79, 81, 82, 84, 85, 90 (parts),
91, 92, 93, DEPENDENCIES, README; Lean: Kernel, Profiles, Boundaries, Primitives, Tree (head),
Restraint, Commitment (defs), Persistence, WillShape (§5), Powers (§1–3), Bridges.

Counterexamples are machine-checked in
`lean/Agree/Challenge.lean`
(checked with `lake env lean` from `lean/`; no errors; standard axioms only; repo untouched).
The Lean names are given below as `Challenge.*`.

Classes: (F) foundational gap; (C) conditional answer whose condition is foundational; (D)
definition/concept mismatch; (X) counterexample to a stated claim; (minor).

**Verdict.** The 93 claim does not hold as stated. At least two questions meet 79.ARG3's own
criterion for "foundational" and are in no census: who fixes the outcome space (F1), and where the
binding force of self-acts comes from (F2). Three items marked "answered" in 93 are answered only
conditionally on something foundational (C1–C3). One headline claim of 93's summary has a checked
counterexample (X1). And the core's "agreement" is a narrower concept than the one stage 00 asked
about (D1). Several candidates the brief suggested turn out to be covered; I say where.

---

## 1. (F) The outcome space X: who fixes it, whether it is shared, and at what grain

**Claim attacked.** 93: "Agreement is overlap: some outcome suits everyone." 82 answers "is a will a
set?" by moving every structure *into* X (conditions, priorities, reasons, covenants). So X carries
all the content.

**Evidence.**
- `Profile ι X := ι → Set X` (Profiles.lean). It assumes one outcome space, common to all parties,
  that the modeller supplies. Nothing in P1–P7 says who supplies it, or whether the parties share it.
- 00.DEF1 says agreement "requires a common matter … Without it, 'do they agree?' is *undefined*, not
  false", so there are three values: agree, disagree, incomparable. The typing of `Profile` removes
  the third value: incomparability cannot be stated. No later stage takes 00.DEF1 up (grep:
  "incomparab"/"comparab" appear only in 00 and in a table row of 09).
- **The verdict depends on the grain of X.** `Challenge.fine_disagree` and `Challenge.coarse_agree`:
  Ann wills {noon}, Ben wills {one o'clock}. Over the fine space the agreement set is empty. Push the
  wills forward along the coarse description "meet / not meet" and they agree. Neither description
  is privileged by any primitive.
- 85 (reconceiving) is about one agent's *awareness of kinds in a trust model*. It does not treat
  parties whose outcome spaces differ, or the choice of grain for a will profile. 23.THM3 makes
  *identity* matter-relative, not *agreement*. 84.DEF1's G_enc makes "overlap" relative to an encoding
  e, which is exactly a choice of X, and 84.OPEN1 (classed E) admits that no criterion constrains it.
- By 79.ARG3, this "decides whether a core notion is coherent". If its verdict varies with an
  unconstrained parameter, Agr₀₉ is not yet a well-defined relation among parties.

**Minimal repair.** Open a census item, 93.F1, "the matter". Make X (or a family X_i with maps to a
common quotient) explicit data, and state Agr relative to it. Then either
- prove invariance of the verdict under a stated class of redescriptions (refinement by pullback
  preserves it; pushforward does not), or
- record "agreement is matter-relative" as a characterisation, with "incomparable" restored when no
  common quotient exists.

## 2. (F) T_S presupposes an unconferred normative power: why does a self-act bind?

**Claim attacked.** 93: "T_S: all obligations come from one's own acts. Formally, everything is
reachable from a state with no duties and no powers over others (92)."

**Evidence.**
- In `Powers.lean`, `Can` makes promising (and accepting) "a power over oneself, always held". That
  power is not in the state. It is written into the transition law. `Challenge.empty_can_promise`
  shows `Can empty (.promise …)`; `Challenge.empty_cannot_decide` shows that deciding for another is
  not.
- 92.CEX2 shows that one unconferred power *over another* breaks T_S. The power to bind *oneself* is
  just as unconferred. It escapes CEX2 only because `Traced` counts any act labelled with the bearer
  as "own".
- `Challenge.runHeld_inert`/`no_duty_without_promise_power`: change the law so that self-binding needs
  a power held in the state (a practice of promising). Then nothing is ever reachable from `empty`:
  T_S yields no obligations at all. So whether T_S generates any duty depends on a norm ("promises
  bind") that no act produces. That norm is a T_N-type datum, placed in the law rather than in R_0.
- Nowhere in the log is the source of the binding force of commitment asked (grep for "pacta",
  "Hume", "bindingness", "normative force": no hits). 92.THM1's caveat ("relative to this act
  repertoire") concerns decrees, not the self-power.
- This changes a characterisation (T_S as reachability) and arguably adds a primitive (a norm of
  self-binding), so it meets 79.ARG3.

**Minimal repair.** Make the law (`Can`, `eff`) an explicit parameter of the normative layer. Restate
T_S as "reachable from `empty` *under a law whose only unconferred powers are self-powers*". Open an
item asking whether that self-power is itself T_S-derivable (it is not, by the regress) or is the
one T_N norm that T_S needs. Then the T_S/T_N fork is "which unconferred norms", not "empty vs rich
R_0".

## 3. (C) 00.OPEN1, "overlap is the root sense", is conditional on an honesty criterion classed E

**Claim attacked.** 93 table: 00.OPEN1 answered; summary: "Overlap is the root sense."

**Evidence.**
- 82.THM3 `overlap_of_downClosed`: every down-closed (hereditary) family of "agreeable sets of wills"
  is overlap under *some uniform encoding*. The witness builds the space from the agreeable sets
  themselves, which is the construction 82's summary calls dishonest ("outcomes must not be made of
  the wills"). 83.REV7 conceded that this rule is not formalised.
- **Counterexample (X).** `Challenge.disagreement_is_uniform_overlap`: take the hereditary property
  "every two distinct wills present are disjoint", i.e. pairwise *total disagreement*. There is a
  uniform encoding e under which the disagreement profile ({true}, {false}) satisfies
  `OverlapAgr e`, while its core agreement set is empty (`pdis_core_disagree`). Under the formal
  criterion actually used (G_enc, uniformity), disagreement is a species of "overlap".
- So "overlap generates the thin senses" (84.THM1) has content only under a stronger honesty
  criterion. That is 84.OPEN1, which 93 classes as E. Its answer decides whether 00.OPEN1's answer
  is true or empty. That is foundational by 79.ARG3, not extensible.

**Minimal repair.** Reclassify 84.OPEN1 as F. Restate 84.PHIL1 as conditional on it. As a first
formal candidate, require that the encoding commute with outcome relabellings, or that Y be
independent of the class of profiles. Check that `Challenge.disagreement_is_uniform_overlap` is then
excluded.

## 4. (C) "A will is a set" (20.OPEN1, A7) answers conditions, priorities and reasons, not degrees

**Claim attacked.** 93 table: 20.OPEN1 "yes for conditional wills via the graph enrichment".
DEPENDENCIES A7 is headed "wills are **sets** (no degrees)".

**Evidence.**
- 31's limits table recorded "no degrees of acceptance … partial acceptance [is] not expressible";
  28.ARG3(ii) notes that bags change BFMY. 82 treats conditions, priorities (argued), reasons
  (argued) and covenants. It never treats degrees. A7's "no degrees" clause has no argument anywhere.
- This matters for the core. 25.THM3(c) separates will from evaluation partly by *material*: "an
  evaluation is a chain; a single will is one set, not a chain". A graded will is exactly a chain of
  α-cuts (20.THM4's material). With degrees allowed, P4a and P4b have the same material. They are
  separated only by the act law, which 82's standing check admits is stipulated, with no evaluation
  in the Lean.
- 25.OPEN3's answer ("not needed for agreement of wills, given A7") inherits the same condition
  (91.REV12 already notes "given A7").

**Minimal repair.** Open "graded wills" as an F item, or argue A7's no-degrees clause. Test
- whether α-cut overlap is a G_set family (likely yes); and
- whether 25.THM3's will/evaluation separation survives without the material clause (it then rests
  on the stipulated act law alone).

## 5. (C) Wills about wills are already in the core: commitment is a second-order will

**Claim attacked.** 93: "wills about wills … (extensible; the one known limit of set-wills;
82.THM4)".

**Evidence.**
- 08 §5.3 and 08.REV3 define **commitment as a second-order will**: a will at t about one's own
  future wills. 11 repeats this, and DEPENDENCIES lists P4a as "first-order, and reflexive
  (commitment)".
- In the Lean, commitment is never a will. It is a separate datum each time:
  - the constraint `K` in `Restraint` (29.THM3 shows it is *not definable*; 74.REV1 calls it a
    primitive and moves the module to layer 2);
  - `NonNarrowing` trajectories in `Commitment`;
  - `Bond`s in `Powers`.
- So "a will is a set" holds only because the second-order will was moved out of P4a into an
  unlisted primitive. Either commitment is an eighth primitive missing from the P-list, or the
  hierarchy of 82.OPEN1 is already needed for breach, covenant and T_S. Neither option is extensible.
- Conflict *between levels within one agent*, as when I will x and also will that I not will x, cannot
  be represented. One party is one set, and 21/29/51 treat akrasia only as an act outside the will.
  So "agreement with oneself" (00 §2's one-party case) reduces to non-emptiness of one set. Divided
  wills are never examined.

**Minimal repair.** Add commitment to the primitive table (or derive it as a level-2 set over
will-trajectories, Set (ℕ → Set X), and state that this *is* the first step of 82.OPEN1). Then
reclassify 82.OPEN1 as F, at least for self-directed second-order wills.

## 6. (X) "Persistence is idle for agreement" fails for subgroup agreement over time

**Claim attacked.** 93: persistence is "needed to say who broke a promise, not to say whether people
agree (81)". 81's summary: "Only the set of parties present at each time matters."

**Evidence.**
- 81.THM1 (`agr_relabel`) is proved for the *whole-group* `Agr`. That notion is invariant under
  renaming because it quantifies over everyone (anonymity), not because of anything about time.
- 68.ARG2 lists "local vs collective" (which subgroups agree) as core structure 2. Ask whether a
  given subgroup's agreement endures. `Challenge.pair_endures_not_persistence_free` builds three
  holders whose slices are identical at every time (`Slices (Relabel W3 swap12) = Slices W3`). Under
  the identity identification, the pair {0, 1} agrees at times 0 and 1. Under a re-identification at
  time 1, it does not.
- So persistence is load-bearing for the endurance of *local* agreement, the hypergraph pattern over
  time, and not only for attribution.
- Hidden assumptions of 81 as well: wills are `Finset` (finite). Re-identification is a `Perm ι`, so
  the population and its size are constant. "Idle" is therefore shown only for a fixed population.

**Minimal repair.** Restrict 81.THM1 and the 93 summary to "whole-group agreement within a fixed
population". Add the subgroup counterexample as 81.CEX3, and move "endurance of local agreement" to
the load-bearing side.

## 7. (D) The core's Agr is joint consistency, not agreement among distinct parties with stances

**Claim attacked.** 93: agreement *is* overlap (Agr₀₉), and overlap is the root sense. 00 asked "what
does it mean for **distinct** entities to agree", and "what must hold for distinct entities to share
a **stance** toward a common matter?"

**Evidence.** Agr₀₉ is blind to each feature 00 named as essential:
- **Stance.** It is upward closed in each will (`Challenge.agree_mono`). Two parties with no stance
  at all (will = univ) agree (`Challenge.no_stance_agrees`). Abstention and acquiescence are
  agreement.
- **Distinctness and number.** It is hereditary and duplicate-insensitive (`overlap_hereditary`: it
  depends only on the *range* of P). Two parties with one will is the same case as one consistent
  party. The original question's "distinct" plays no role, and Agr₂₃ restores distinctness only as a
  thick sense.
- **Disagreement vs incoherence.** One internally inconsistent party (empty will) makes every group
  "disagree" (`Challenge.one_incoherent_kills`), so self-contradiction counts as conflict.
- **Coincidence.** 00.ARG1 says "agreement is therefore not merely a state", since a snapshot cannot
  tell agreement from coincidence. Yet 84.THM1 makes coincidence a case of overlap, and the root
  sense is a snapshot property.
- **Source.** 00.ARG2's conformity, obedience and coercion yield the same profile.
- **Will vs mere acceptability.** In layers 0–1 nothing distinguishes a will from a wish, belief set
  or threshold set. The role laws that make it a *will* (82's act law) are stipulated and absent from
  the core Lean (82 standing check). `Profile`'s holders ι are not linked to P2's choosers N.

84.PHIL1 says openly that agreement is joint consistency (00.CONJ1). But then 93's "overlap is the
root sense of agreement" answers a different question from 00's. Every feature 00 thought essential
is pushed into "agreement plus".

**Minimal repair.** Rename the root notion (e.g. "joint admissibility") and state in 93 that the
answer to 00.OPEN1 is "the root of the *thin* senses is joint consistency". Record that 00's
distinctness, stance, coincidence and source conditions are never generated by it. Optionally define
"stance-bearing agreement" (overlap with each will a proper subset of X), and check which core
theorems survive.

## 8. (D) In the powers model, "own act" is a label, acts have no actor, and nothing is simultaneous

**Claim attacked.** 93/92: T_S, "every duty traces back to an act of the person who bears it".

**Evidence.**
- `Act.promise x y φ` records no performer. The history `h : ℕ → Act` has **one act per instant for
  the whole world**. `Powers` imports only `JointWill` and `UnityLink`, not `Tree`. So "an act of the
  bearer" is not connected to P2 (whose choice it was).
- Coerced or forged "promises" are formally the bearer's own acts. 89's "coercion is
  theory-relative" covers the reading, not this modelling gap.
- Simultaneous acts are not representable, yet 86/89 make simultaneity the case that needs a linking
  will.
- `Challenge.reachability_is_tag`: two bonds with the same bearer, addressee and content differ in
  T_S-reachability only through the free `src` tag. 92.THM2 characterises a tag, not who owes what.

**Minimal repair.** Index acts by agent and time, or derive them from P2 choice cells. State 92.THM2
as being about provenance tags, and add a lemma tying `.self` provenance to the bearer's choice cell.

## 9. (minor) The normative and commitment layers assume discrete time, unlisted under A12

`Commitment`, `Persistence` and `Powers` all run on ℕ. 92.THM6 ("R_s depends only on earlier acts")
and reachability are recursion on ℕ. A12 is listed only "where strategies across time are used".
Two cases are open:
- with ω-many acts, e.g. accept/revoke alternating, `pow` has no limit at time ω, so the state is
  undefined there;
- in dense time, "reachable by acts" has no recursion at all.

62 shows that limit moments matter for the tree. *Repair:* add these layers to A12's "where used"
column, and state well-ordered time as a hypothesis of T_S-as-reachability.

## 10. (minor) No release or waiver; T_S duties only accumulate

`Challenge.self_bond_permanent`: no act removes a `.self` bond. The promisee's power of release, a
canonical Hohfeldian power (90 claims "Hohfeld's eight positions"), is absent. So T_S states are
monotone in self-duties. *Repair:* add a `release y x φ` act held by the addressee, and recheck
92.THM1–2. This is extensible, not foundational.

## 11. (minor) `will_not_from_evaluation` docstring

Primitives.lean says "even when wills are required to be upward closed". The statement quantifies
over unconstrained pairs and imposes no such requirement. It is true for the instances used (univ and
∅ are upward closed), so the claim survives. *Repair:* add the hypothesis or drop the phrase.

---

## Candidates checked and found covered (honest negatives)

- **Empty profile / zero parties.** Covered by 31.THM1, `agreementSet_no_parties`: vacuous, and
  dependent on X being nonempty. Agr₂₃ excludes it. No gap beyond F1/D1.
- **Infinitely many parties.** Covered as boundaries:
  - 24.REV1, `eventuallyTrue_noDifferenceMaker`;
  - 31.REV1, `closed_halflines_fail` (no compactness: finite subgroups agree, the whole does not);
  - 50 (infinite paths), 28.REV5 (Fishburn ultrafilters).

  What remains is a definitional choice: full intersection, "every finite subgroup", or
  ultrafilter-many. 24.OPEN1 already records it. I accept E, with the note that A4 and A8 should
  say the choice is unmade.
- **Classical logic.** I checked the constructive claims with `#print axioms`:
  - `viable_iff_iaAll_of_noNature` uses only `Quot.sound`;
  - `allRobust_of_iaAll`, `cg_of_transparent` and `sel_exec` use no axioms;
  - `five_combinations` uses propext and Quot.sound.

  The notes' "constructive" labels are honest. The real classical presupposition is bivalence:
  disagree = ¬agree, which absorbs 00.DEF1's third value (see F1), and Hohfeld's
  Disability = ¬Power. Minor.
- **Time's structure for the tree.** Covered: A12, 50, 62, 71 and 78 treat ω-histories, limit moments
  and busy choosers. The gap is only in the normative layers (item 9).
- **Agreement and truth.** Agr_that (P5), factivity (25.THM3), testimony (27) and Condorcet (27.ARG2)
  cover it adequately for the census's purposes. "Agree with" (endorsement) is argued only (84);
  minor.
- **Number of parties as data.** 81.THM5 (plurality underdetermined by choices) covers the P2 side.
  The agreement side (Agr cannot count) is folded into D1.

## Summary table

| # | Class | Item | Census status in 93 | Should be |
|---|---|---|---|---|
| 1 | F | who fixes X; grain; incomparability | absent | new F item |
| 2 | F | binding force of self-acts; T_S presupposes a norm | absent | new F item; restate T_S |
| 3 | C/X | 00.OPEN1 rests on 84.OPEN1; disagreement is uniform overlap | answered / E | 84.OPEN1 → F |
| 4 | C | A7 degrees; will vs evaluation by material | answered | open (degrees) |
| 5 | C | commitment = second-order will, unlisted primitive | E (82.OPEN1) | F |
| 6 | X | persistence not idle for subgroup endurance | "idle for agreement" | restrict claim |
| 7 | D | Agr₀₉ is consistency, blind to stance, distinctness, source | "overlap is the root sense" | reword |
| 8 | D | powers: no actor, no simultaneity, tag-reachability | answered | link to P2 |
| 9 | minor | discrete time in the normative layers | — | A12 scope |
| 10 | minor | no release/waiver | — | E |
| 11 | minor | docstring | — | fix |
