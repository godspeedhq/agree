# 100 — The outcome space and its grain

*Stage 100. Date: 2026-12-11. This stage answers 94.F1, under the user's bounded instruction:
- make the outcome set and its grain explicit parameters of every agreement claim, keeping agree /
  disagree / incomparable;
- investigate how the space is established in six cases;
- ask whether a common space needs a prior agreement;
- separate agreement *about* the matter from agreement *within* it;
- state exactly what survives refinement and coarsening;
- separate incomparability from ignorance;
- ask whether the space's origin bears on validity;
- defer the mechanism if it is independent of the foundational mathematics.

Work by an independent research agent; I scrutinised it before admitting it. Its report is kept
verbatim in [consolidation/outcome-space.md](consolidation/outcome-space.md). Lean:
`OutcomeSpace.lean` (integration layer).*

## Plain-language summary

**Every agreement claim now names its frame (100.DEF1).** A frame has three parts:
- the outcome set X;
- its grain (which outcomes are lumped together);
- a **reading mode**, which the instruction did not list.

When a will is drawn finely ("noon", "1pm") but judged at a coarse grain ("meet"), there are two
canonical readings:
- **outer**: "meet" is acceptable if *some* way of meeting is;
- **inner**: "meet" is acceptable if *every* way is.

They differ, and the existing `AgreeOn` (98) silently uses the outer one.

**Coarsening and refinement (100.THM2–5).**
- **Making the grain coarser** under the outer reading keeps agreement, and can *create* it from
  conflict: "noon" vs "1pm" become agreement on "meet", even with meaningful stances and a shared
  stance on both sides.
- Coarsening can also make stances vanish.
- **Disagreement survives every coarsening only if nothing is actually merged.**
- The inner reading is the mirror image: coarsening can destroy agreement.
- **Pulling coarse wills back to a finer grain** loses nothing, provided every coarse outcome has a
  fine realisation.
- If the wills already respect the grain, both readings coincide and nothing is lost.

**Robustness (100.THM5).** Agreement at every candidate grain holds exactly when it holds at the
finest. Disagreement at every candidate grain holds exactly when it holds at the coarsest.

**Who draws the grain can manufacture concord (100.THM8).** For almost any profile, some yes/no grain
built from the wills puts them in concord. This is a warning about manipulation, not a defect in
the definition.

**About vs within (100.THM12–13).** Agreeing on *what the matter is* and agreeing *within* it are
independent: all four combinations occur. Even unanimous agreement on the grain does not fix the
verdict within it.

**No circularity (100.THM14–16).** The verdict needs a *given* frame, not an *agreed* one. Agreeing
on a frame is itself joint consistency over candidate frames, and that needs its own given grain.
Requiring every frame to be agreed strictly earlier forces a regress, unless it bottoms out in a
frame that was not agreed:
- externally given;
- discovered;
- connected by given maps;
- set by an authority whose standing is not itself agreed;
- a single candidate.

**Incomparability vs not knowing (100.CEX4–6).** With the same wills, one observer cannot tell
whether the parties agree, although they are comparable and the observer knows it. In the other
case there is no common reading at all. Ignorance belongs to the knowledge layer, not to a fourth
verdict.

There is a catch: some common space **always** exists trivially. Comparing on "something or
nothing" works for anyone (100.THM11). So "incomparable" only means something **relative to a
stated class of admissible readings**.

**Origin is idle for the verdict (100.THM19, CEX7).** Whether the space was given, discovered,
agreed, imposed by one party or set by an authority does not change whether the wills agree within
it. It **can** change whether the agreement *counts* (its legitimacy), but that is a separate
condition, belonging to 97 and 89.

**Verdict.** How the outcome space is established is **independent of the foundational mathematics**
of agreement. It is kept as an explicit assumption and deferred, as the user instructed. Each claim
is written "joint consistency at (X, grain, mode)", with comparability relative to a stated class of
admissible readings.

---

**100.DEF1.**
- `verdict H` over 98's `HProfile`; the frame `frameH q P`.
- `push q P` (outer), `inner q P` (inner), `pull q Q` (pullback); `Saturated` (a union of cells).
- `KnowsVerdict` and `KnowsComparable`, using an observer partition over candidate identifications.
- `Origin` (cases 1–6), `Scenario`, `LegitClaim` (a free legitimacy predicate).

*Free:* X, Y, q, the mode, profiles, candidate grains, the observer partition, origin, legitimacy.
*Derived:* images, preimages, inner sets, verdicts, knowledge.

**100.THM0–1 (`verdict_*_iff`, `frame_comparable`, `agreeOn_frame_iff`, `verdict_frame`) [immediate].**
A homogeneous frame is always comparable. ✓L

**100.THM2 (pullback) [general].** ✓L
- `jc_of_jc_pull`, `jc_pull_iff` (iff q surjective); CEX `jc_pull_not_surj`.
- `shared_pull_iff`, `meaningful_pull_iff`, `concord_pull_iff` (surjective).
- `realised_pull_iff` [immediate].

**100.THM3 (outer coarsening) [general; models].** ✓L
- `jc_push`, `realised_push`, `coherent_push_iff` [immediate].
- CEX `coarsening_creates_concord`, `coarse_fit_not_fine`, `coarsening_loses_stance`.
- `shared_of_shared_push`, `takes_of_takes_push`, `meaningful_of_meaningful_push`.
- **`push_reflects_iff_injective`** [substantive]: two-party disagreement survives coarsening iff q is
  injective.

**100.THM3a (inner reading; saturation; adjunctions).** ✓L
- `jc_of_jc_inner`; CEX `inner_destroys_jc`.
- `saturated_iff`, `saturated_pull`, `jc_push_iff_of_saturated` (ι ≠ ∅), `inner_eq_push_of_saturated`.
- `push_subset_iff` (image ⊣ preimage), `pull_subset_iff_inner` (preimage ⊣ inner), `inner_subset_push`.
- Responsiveness: `responds_lift`, `responds_of_pull`; CEX `responsiveness_lost`.

**100.THM4–7 (`jc_coarser`, `push_comp`, `robust_agree_iff_finest`, `robust_disagree_iff_coarsest`,
`grain_matters`, `jc_trivial_grain_iff`, `trivial_grain_no_stance`).** ✓L

**100.THM8 (`grain_manufactures_concord`) [general; close to a trivialisation, since the grain is
built from the wills].** ✓L

**100.THM9–11 (`refinement_imp_coarsening`, `independent_aspects_jc`, `join_of_independent_trivial`,
`independent_aspects_talk_past`, `comparable_unit`).** These cover different spaces per party (case 6).
"Talking past each other" becomes: the only common coarsening is constant. Bare comparability is
trivial. ✓L

**100.THM12–13 (`about_within_independent`, `agreed_grain_decides`).** ✓L

**100.THM14–16 (`no_infinite_descent`, `grounded_of_prior`, `tower_satisfiable` [immediate],
`singleton_meta_jc`, `singleton_meta_no_stance`).** These assume ℕ-time and strict priority. ✓L

**100.THM17–18; CEX4–6 (`knows_of_injective` [immediate], `insufficient_knowledge`,
`genuine_incomparability` [by construction], `same_wills` [rfl], `unknown_comparability`).** ✓L

**100.THM19 (`origin_idle`) [by construction]; CEX7 (`legitimacy_padoa`) [by construction].** ✓L

**100.PHIL1 (verdict).** The frame (X, grain, mode, and the admissible readings for comparability) is
an explicit parameter. The mechanism that establishes it is independent of the foundational
mathematics, so it is kept as an assumption and deferred. I found no deficiency that would warrant a
theory of negotiation or authority.

**100.REV1.** 98's `AgreeOn` builds in the outer reading, which biases towards "agree" as readings
coarsen (100.THM4). A REV marker is added at 98.

**Questions recorded for the user (current choices kept meanwhile).**
- **100.Q1.** Should a fine will be read at a coarser grain by the outer reading (current), by the
  inner reading, or should claims be restricted to wills that respect the grain (where the two
  coincide)?
- **100.Q2.** Should incomparability be relative to an explicit class of admissible readings (for
  example, ones that keep coherent stances meaningful, excluding the trivial one)?
- **100.Q3.** Should grain manipulation (THM8) be recorded under 89 as a legitimacy item?
*[REV at 105 (label corrected by 109.REV10): Q1–Q3 decided after 103. Lenient, strict and grain-respecting readings are kept as separate constructions with proved relations (105.THM1–3); incomparability is relative to stated admissible readings and kept apart from insufficient knowledge (105.THM6–7); grain manipulation is a potential legitimacy item, assessed relative to a stated purpose (105.DEF4, THM8–11), and coarsening is not illegitimate as such (105.CEX5–6).]*

*Standing check.*
- **Immediate:** THM0–1, `realised_pull_iff`, `coherent_push_iff`, `push_subset_iff`, `push_comp`,
  `saturated_pull`, `tower_satisfiable`, `knows_of_injective`, `same_wills`.
- **By construction:** THM19, CEX5, CEX7.
- **Substantive:** the §1 counterexamples, `push_reflects_iff_injective`, `pull_subset_iff_inner`,
  THM4–5, THM8–10, THM14, CEX4.
- **(f):** each property holds and fails somewhere.
- **No new primitives.** Origin and legitimacy are free labels used only to show that they are idle.
- **Doubts:**
  - a fair "fix the grain before the wills" restriction would make timing or origin matter for
    resistance to manipulation (not formalised);
  - the meta level is modelled as joint consistency only;
  - THM14 assumes well-founded time, whereas under 59's "without beginning" an ungrounded tower is
    consistent;
  - case 6 is treated only through common refinement and coarsening.

*[REV 102: THM14 assumes well-founded ℕ-time; on ℤ-time (59, 97.THM5) an ungrounded tower of frames is
consistent, so the no-regress result is relative to a first moment.]*

*[REV 103 (audit-102 A7–A9): THM2's "iff q surjective" is `jc_pull_preserves_iff_surjective` (with at
least one party); `jc_pull_iff` gives only ⇐. THM3a: `inner_eq_push_of_saturated` needs surjective q
(`saturated_needs_surjective`), and `pull_subset_iff_inner` is immediate. THM8 needs at least one
party, coherent wills and a shared stance. THM14–16 are immediate (well-foundedness of ℕ).]*
