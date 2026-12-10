# 24 — Third audit, and what the Lean prototype found

*Stage 24. Date: 2026-12-10.*

## Plain-language summary

The user asked for a review before anything is pushed, and for a small Lean 4 prototype that would
**challenge** the mathematics rather than merely translate it. This stage reports both.

**Lean** (folder `lean/`). Eighteen theorems from stages 01, 09, 10, 17 and 23 are machine-checked:
- no `sorry`, no `admit`, no added axioms;
- only Lean's three standard axioms are used.

The formalisation found **three real problems** in the informal notes:

1. **A hidden finiteness assumption.** Stages 09–10 reasoned: "if only i can make a difference, the
   result depends only on i". That is true with finitely many parties and false with infinitely many.
   *Example:* a rule like "the eventual consensus of an endless line of voters" depends on the voters,
   yet no single voter can change it.
2. **Stage 17's tie-breaking theorem had more hypotheses than it needed.** Even-handedness about
   outcomes, plus always picking exactly one, already makes it impossible. Even-handedness about
   *parties* was never needed, and the result holds even with **no parties at all**. This
   strengthens stage 17's point that tie-breaking is not about groups.
3. **Stage 23's first theorem was false as written.** It claimed that parties with no relevant
   distinction automatically agree. But take two people who each want the cake *for themselves*: they
   are perfectly symmetric and have no will in common. The theorem holds only when the outcomes do
   not mention the parties. This error was found while auditing; Lean confirmed the counterexample
   and the corrected statement.

**The audit of the notes** covers:
- definitions that have shifted between stages;
- results whose claimed status is stronger than their proof;
- reference details;
- which results are standard mathematics, which were applied from the literature, and which were
  derived here.

One error in my previous report to the user is corrected: **22** local commits are unpushed (stages
00–23), not twelve. The remote has only the initial commit.

---

## 1. Scope

Audited: stages 09–23 (the commits `1462f1a` to `8f56128`) together with the root README. Stages
00–08 were audited in stage 08 and are re-checked here only where later stages depend on them.

## 2. Findings from the formalisation

**24.REV1 (of 09 and 10.THM4: hidden finiteness).** 10.THM4's proof begins "f depends only on Lᵢ",
inferred from "i is the only difference-maker" (09.DEF3).
- *Lean:* `depends_only_of_sole` proves the inference for finitely many parties, by changing one party
  at a time.
- `eventuallyTrue_noDifferenceMaker` and `eventuallyTrue_nonconstant` give a rule on infinitely many
  parties that is not constant, yet has no difference-maker at all.

**Correction:** 09–10 assume finitely many parties. This is now an explicit assumption. With infinitely
many parties, "leader" (sole difference-maker) and "the result depends on one will" come apart. A
collective can then determine an outcome without any single member making a difference.

**24.REV2 (of 17.THM1 and 10.THM8: surplus hypotheses).**
- *Lean:* `no_neutral_resolute` shows that, on the unrestricted domain, **neutrality + resoluteness**
  alone are impossible when |X| ≥ 2, for any index type of parties, including the empty one. The
  proof uses only the profile in which everyone accepts everything.
- *Lean:* `no_anonymous_neutral_on_disagreement` shows that the version of 10.THM8 for the
  disagreement profile ({true}, {false}) needs anonymity as well.

**Correction:** 17.THM1 is strengthened: anonymity and fitting are dropped. The two impossibilities have
different sources.
- **Indifference:** one will accepting several outcomes. This needs only neutrality, and it is
  Buridan's problem.
- **Disagreement:** different parties accepting different outcomes. This needs anonymity and
  neutrality together, and it is the two-party Moulin case.

Stage 17's conclusion, that tie-breaking is not a reason for a leader, is **reinforced**: the more basic
impossibility involves no parties at all.

**24.REV3 (of 23.THM1: false as stated).** 23.DEF1 defined indistinctness by a swap automorphism of the
whole M-structure. When outcomes refer to parties, that automorphism also permutes outcomes, so it
gives Lⱼ = σ(Lᵢ), not Lⱼ = Lᵢ.
- *Lean:* `symmetric_but_disjoint` gives two parties, each willing "I get the cake": symmetric, with
  disjoint wills.
- *Lean:* `aligned_of_swap_fixed` gives the corrected statement: if the swap fixes the profile (the
  outcomes do not mention the parties), indistinct parties with non-empty wills are aligned.

**Correction to 23.THM1:** add the hypothesis "the swap acts trivially on X_M".

**Consequence for 23's classification.** "Identity on M" splits in two.
- *Identity with party-neutral content* (THM1 corrected) gives alignment.
- *Identity with self-referential content* gives perfect symmetry without alignment. "Each wills its
  own good" is the standard case.

This also bears on 00–02: two entities that are **the same in nature** can still fail to agree when
what each wills is indexed to itself. Sameness of nature is not sameness of will **content**. The
theorems of 02 used party-neutral outcome spaces, and remain correct.

**24.REV4 (of 01.THM1: a silent hypothesis).** `factorisation` needs the output type T to be non-empty,
or the scenario space to be empty, to define the factor off the image of s. The informal proof used
this without saying so. This is harmless, but it is now explicit.

**What Lean confirmed without change:**
- 01.THM2 (`each_carries_whole_iff`);
- 01.THM6;
- 01.CEX2 (`codetermined_but_opposed`);
- 09.THM3 (`anonymous_differenceMaker`);
- 10.THM2;
- 10.THM4(a) (`leader_cannot_delegate`, given the dependence hypothesis);
- 10.THM9 boundary.

## 3. Consistency of definitions across stages

| Term | Earlier use | Later use | Status |
|---|---|---|---|
| **agreement** | 09.DEF1: A(P) ≠ ∅, with **no** distinctness requirement | 23.DEF5: distinct on M **and** aligned | **24.REV5:** the two are kept apart. "Aligned (09 sense)" is the weaker notion; "agreement (23 sense)" adds distinctness. Later stages must say which they mean. Stages 09–22 use the 09 sense throughout |
| **unity** | 12, 17: informally "one will" / shared will | 23.DEF3/5: wholeness (each carries Z) | 23's is broader: it includes wholes of opposition (23.THM2 row 1). The 12/17 usage is the special case "wholeness **with** alignment" (23.OPEN1) |
| **will** | 09: a non-empty set Lᵢ | 20: the will role, alongside the evaluation role | Consistent. 20 adds a role without changing the object. Lean allows empty wills; the results do not need non-emptiness |
| **independence (IA)** | 14.DEF3: a condition at a moment | 15, 21, 23: used as a hypothesis | Consistent. 18 lists IA as a condition, not an axiom |
| **anonymous** | 09.DEF5: invariance of the **rule** under permutations of parties | 12.COR2: invariance of the **model**; 23.DEF1: swap automorphism | Three related but different notions. **24.REV6:** distinguish *rule-anonymity* (09), *model-symmetry* (12) and *matter-indistinctness* (23). REV3 shows that the last two differ when outcomes mention parties |
| **leader** | 09.DEF4: sole difference-maker | 10: one of four relations | Consistent, subject to REV1 (finite parties) |

## 4. Status of claims: is each tagged as strongly as its proof allows?

| Claim | Tag | Problem | Correction |
|---|---|---|---|
| 22.THM1 | [general] | The proof is an argument that each choice enters only through one construction. That relies on a survey of definitions 00–21, not a proof by induction over a defined language | **24.REV7:** downgrade to [general relative to the notions surveyed; proof by inspection]. 22.REM1 already flags the limitation |
| 23.THM6 (G2) | [general] | "No wholeness" fails at a boundary. If one party's role-set is a singleton fixed by nature, the other can recover it, so wholeness can hold | **24.REV8:** add "with each role-set having at least two elements". The G1 and G3 claims stand: G3 has an explicit model |
| 21.THM2 | [model; proof sketched] | correctly tagged | — |
| 18.THM1 | [REF✓] | The statement is as reported by secondary sources; the original paper was not read | **24.REV9:** tag as [REF✓ via secondary sources: Atserias & Kolaitis; Maier ch. 13]. The application to shared wills is ours |
| 16.THM3 | [REF✓] | The statement is as reported in the abstract and in Fagin & Halpern | acceptable as tagged; same caveat as above |

No result tagged as a theorem rests on an open question or on a conjecture. Dependencies were checked
by following the cited numbers in 15–23. The only hidden assumptions found are REV1 (finiteness), REV3
(party-neutral outcomes) and REV4 (non-empty output).

## 5. References

| Reference | Claim supported | Finding |
|---|---|---|
| DeGroot 1974, *JASA* 69:118–121 | the consensus model (09.THM6) | details correct |
| Aumann 1976, *Ann. Stat.* 4:1236–1239 | agreeing to disagree (09) | details correct |
| Lewis 1969, *Convention* | conventions need no agreement (09) | via SEP; acceptable |
| Bratman 1992, *Phil. Review* 101 | three features of shared activity (09, 11) | via SEP, citation only; already tagged |
| Quine 1976, *J. Phil.* 73 | grades of discernibility (10) | details correct |
| Hawley 2006, *Analysis* 66:300–303; Saunders 2006, *Analysis* 66:52–63 | the debate on weak discernibility (10.PHIL2) | details correct |
| Moulin via Ozkes & Sanver 2020 | the divisor condition (10) | **unreconciled** with the gcd form, as already stated. REV2 adds that the indifference version needs no anonymity |
| Helly 1923 | 11.THM5 | details correct. **Mathlib v4.36.0 contains `Convex.helly_theorem`** (`Mathlib/Analysis/Convex/Radon.lean`), so it can be connected later |
| Condorcet | 11.CEX2 | [REF?] stays |
| Belnap, Perloff & Xu 2001; Horty 2001; Horty & Pacuit 2017 | stit framework (14) | tagged; exact formulations remain [REF?] as stated |
| Searle 1990 via SEP | picnickers (16.CEX1) | acceptable |
| Halpern & Moses 1990, *JACM* 37(3):549–587 | coordinated attack (16.THM3) | details correct |
| Rubinstein 1989, *AER* 79(3):385–391 | email game (16) | **24.REV10:** the full title is "The Electronic Mail Game: Strategic Behavior Under 'Almost Common Knowledge'". 16 gives only the subtitle |
| Beeri, Fagin, Maier & Yannakakis 1983, *JACM* 30 | acyclicity (18.THM1) | REV9 |
| Gilbert 1989 | plural subjects (12) | rescission claim correctly [REF?] |

No reference is cited for a claim it does not make, as far as the secondary sources show.

## 6. Where each result came from

**Standard mathematics, used as a tool:**
- factorisation (01.THM1);
- automorphisms and indiscernibility (08.THM4);
- Helly (11.THM5–6);
- intersection patterns as simplicial complexes (11.THM4 is an elementary instance);
- the product structure of choices (14.THM1).

**Existing results, recognised after the case was derived here:**
- 10.THM8 (the two-party case of Moulin);
- 17.THM1 / COR1 (Buridan);
- 17.CEX1 / 18.THM1 (the frustrated triangle, then the Beeri et al. theorem);
- 11.CEX2 (Condorcet);
- 16.CEX1 (Searle's picnickers).

**Existing results, applied:**
- DeGroot (09.THM6);
- Halpern–Moses and Rubinstein (16);
- the stit framework and its conditions (14);
- Quine's grades (10).

**Derived here.** These are new **within this log**. Novelty against the literature has **not** been
checked, and many are elementary enough that they may be known:
- 09.THM2–5;
- 10.THM2–5, 10.THM10–11;
- 11.THM2, 11.THM7–9;
- 12.THM1–9;
- 13.THM1–6;
- 15.THM1–4;
- 16.THM2, 16.THM4;
- 17.THM2–5;
- 19.THM1–4;
- 20.THM1–5;
- 21.THM1–3;
- 22.THM1–5;
- 23.THM2–6.

## 7. Earlier conclusions revisited in light of later ones

- **01–02 (sameness gives agreement):** refined by REV3. Sameness of nature with self-indexed content
  does not give agreement. 02's results stand, because their outcome spaces were party-neutral.
- **09 (no leader needed):** stands. REV1 adds an infinite-party boundary at which "depends on the
  collective" and "has a sole difference-maker" come apart.
- **10.THM8 and 17.THM1 (tie-breaking):** strengthened by REV2.
- **12 (a shared will cannot express disagreement, 12.THM9):** stands. Stage 22 placed it under the
  DW trigger.
- **15.THM2 (freedom versus necessary agreement in act):** stands, and is used in 23.ARG1.
- **18.CONJ1:** refined by 19.THM4 and then 22.THM1. The history is intact.
- **Rejected hypotheses:** all remain in place in their stages (e.g. 08's rejected primitives, 16's
  original J3 replaced by J3′, 20's E-thr and E-atc). None was deleted.

## 8. Revisions recorded in this stage

REV1–REV10 above. Forward pointers have been added at:
- 01.THM1;
- 10.THM4;
- 10.THM8;
- 16 (the Rubinstein citation);
- 17.THM1;
- 18.THM1;
- 22.THM1;
- 23.DEF1, 23.THM1 and 23.THM6.

## 9. Open questions

- **24.OPEN1** With infinitely many parties (REV1), what replaces "difference-maker"? Ultrafilter-style
  "decisive coalitions", known from Arrow's theorem with infinite electorates, are the obvious
  candidate. This is [REF?], to be checked before use.
- **24.OPEN2** For self-indexed content (REV3), what is the right notion of "the same will"? Is it
  "the same content up to the swap" (σLᵢ = Lⱼ)? If so, two people each wishing their own good would
  share a will in that sense, while agreeing on nothing.
- **24.OPEN3** Formalise next: the branching structure (14.THM1), the connection to Mathlib's Helly,
  BFMY acyclicity, and stage 20's evaluation results.
