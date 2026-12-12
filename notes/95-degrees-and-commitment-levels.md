# 95 — Wills with degrees; commitment as a will about one's own will

*Stage 95. Date: 2026-12-11. This stage covers two gaps from the consolidation challenge (94):
- A7, "wills are sets, with no degrees", which was never argued for;
- commitment, which the log already treats as a will about a will.

The user asked for both to be investigated now. Work by an independent research agent; I scrutinised
it before admitting it. Lean: `WillOrders.lean` (layer 2).*

## Plain-language summary

**1. Can one will something to a degree?** Suppose Ann is keen on noon, would accept 1pm and refuses
2pm. That graded will is exactly a set of (degree, outcome) pairs, so the existing "set" picture
covers it (95.THM1).
- "We agree at least to degree d" is ordinary overlap at that degree.
- With finitely many parties, it holds exactly when the worst-off party's degree is at least d
  (`agreeDeg_iff_maximin`).

**Grading has two costs.**
- **It needs a common scale (95.CEX2).** Two profiles can give every party the same ranking of
  outcomes and still differ on "agree to degree 2", because the parties' degrees sit on different
  scales. Plain yes/no wills get a common scale for free ("accepted" means the same for everyone).
  Graded wills need it as a further datum. This parallels 87: "the same act" needs a fixed matching.
- **It erases the material difference between will and evaluation (95.THM2).** A graded will and an
  evaluation are the same kind of thing: a ranking of outcomes. They remain distinct attitudes, since
  a person can will what they value less (costly restraint). But their roles are then told apart only
  by **laws**: the will guides action, and its degrees are on a common scale. Those role laws become
  primitive. Before, the shape of the material backed them up.

**Not every graded notion is a threshold notion (95.CEX1).** Some notions look above the common
level, such as "someone is more than lukewarm". These are not overlap at any degree. They select
rather than test consistency.

**2. Is commitment a will about one's own will?** Yes, it can be read that way.
- "I am committed to φ" is "my will stays within φ".
- "I won't narrow" is "my future will contains my present one" (95.THM4).
- These two forms can be stored as an ordinary set only because of their special shape (95.THM5).
- The log already uses a genuine second-order will that cannot be so stored: 58.THM5's family
  (95.CEX3).

So the second level is already in use, and A7 should read "**at each level**, a will is a set".

**Cantor's limit is not what the log feared.** It bites only when a will must range over the whole
attitude, **itself included**, in one space (95.THM6). Commitments about one's own first-order will,
and wills conditioned on others' first-order wills, need no hierarchy.

**Two readings of commitment come apart, so they are kept as a fork.**
- **The attitude:** a will about one's own will.
- **The bond:** an obligation created by a promise (92).

An insincere promise gives a bond with no inner commitment. A private resolution gives an inner
commitment with no bond.

**Conflict inside one agent.** A first-order will outside one's own second-order will is a **divided
will**. It is not a breach.
- It can resolve without any violation.
- A violation can occur with no conflict at any moment (95.CEX4).
- Whether a change is breach or legitimate revision needs a further rule about revising the
  commitment: a third level, or 92's powers.

---

**95.DEF1.**
- `GradedWill X D := X → D`, with D a linear order.
- `cut g d = {x | d ≤ g x}`.
- `hyp g` is the graph of the cuts (82's enrichment).
- `AgreeDeg d P` is agreement at degree d.
- `Lift P` is "everyone at least 1 and someone at least 2".
- `Will2 X := Set (Set X)`.
- `within φ = {L | L ⊆ φ}`; `keepOpen L = {L' | L ⊆ L'}`.
- `LevelConflict L K t := L t ∉ K t`; `Violation L K t := L (t+1) ∉ K t`.

*Free:* D, the scale, K. *Derived:* cuts, hyp, the common graded set.

**95.THM1 (`cut_injective`, `hyp_injective`, `hyp_range_iff`, `cut_antitone`, `agreeDeg_iff_overlap`,
`agreeDeg_iff_maximin`, `mem_common_hyp`, `agreeDeg_of_common`) [general; several immediate].** ✓L
- Graded wills are exactly the sets over D × X whose fibres are principal down-sets.
- Agreement to degree d is overlap at d (`Iff.rfl`).
- For finite, non-empty parties it equals maximin ≥ d.

**95.CEX1 (`lift_not_from_common`, `lift_not_overlap`) [model].** The same common graded set, but
different `Lift`. `Lift` is not hereditary, so it is overlap under no uniform encoding. ✓L

**95.CEX2 (`degree_needs_common_scale`) [model].** The same ordinal ranking per party gives different
degree-2 agreement. ✓L

**95.THM2 (`graded_will_not_from_evaluation`, `graded_restraint_not_monotone`) [general].** ✓L
- A graded will is not definable from the evaluation.
- Costly restraint excludes any monotone function.
- 25.THM3(c)'s material clause ("one set, not a chain") fails under grading.

**95.THM3 (`cut_min`, `cut_proj`) [general].** Cuts commute with min-joins and max-projections, so
28's BFMY applies degree by degree. ✓L
- That joins give nested witnesses is argued only.
- *28.ARG3(ii) conflated degrees (ordinal, min) with bags (multiplicities, sums).* Only bags are a
  different structure.

**95.THM4 (`committed_iff`, `nonNarrowing_iff_second`) [immediate, `Iff.rfl`].** 60.DEF1's
commitment is membership in `within φ`; 58's non-narrowing is faithfulness to `keepOpen`. ✓L

**95.THM5 (`eq_within_iff`, `eq_keepOpen_iff`) [general].** ✓L
- A second-order will is `within φ` iff it is down-closed and contains its union.
- It is `keepOpen L` iff it is up-closed and contains its intersection.

**95.CEX3 (`famK_not_principal`) [model].** 58.THM5's family {0,1} or {0,2} is neither form. ✓L
The link between `famK` here and `Commitment.fam 0` is by inspection only.

**95.THM6 (`no_universal_profile_space`, `conditioned_on_other_is_graph`) [general; second
immediate].** ✓L
- No space carries every profile of wills over itself, for any non-empty set of holders.
- Wills conditioned on others' first-order wills are graphs.

**95.CEX4 (`conflict_without_violation`, `violation_without_conflict`) [model; by construction].**
✓L

**95.PHIL1 (verdict on degrees).**
- A7 holds WLOG via the graph enrichment, at two costs: a **common-scale datum**, and will vs
  evaluation separated **only by role laws**, with the act law primitive by role.
- Under grading, 85's "given A7" weakens to "given wills over points, graded or not" (argued).

**95.PHIL2 (verdict on commitment).**
- A fork. Commitment as a second-order will is definable within P4a, applied reflexively. It is
  primitive data, not a new kind of primitive.
- Commitment as a bond is 92.
- 82.OPEN1 is foundational only in its **self-inclusive** part.

**Questions for the user (recorded; both readings kept meanwhile):**
- **95.Q1.** Is accepting an outcome binary by nature, or can one will something to a degree? If
  degrees are allowed, are they comparable across parties (a new primitive)?
  *[REV at 104 (label corrected by 109.REV10): decided by the user after 103: binary and graded wills are both kept, neither as the nature of will. "Strong" agreement is split into three named properties S1–S3 in 104.]*
- **95.Q2.** Does a promise bind without the inner commitment (an insincere promise)? This decides
  whether commitment is the attitude, the bond, or both.
  *[REV at 106 (label corrected by 109.REV10): decided: ext (an otherwise valid promise binds without sincere intent) is the preferred normative model; sinc and cont stay as named alternatives (106.THM1).]*

*Standing check.*
- **Immediate:** `committed_iff`, `nonNarrowing_iff_second`, `agreeDeg_iff_overlap`,
  `conditioned_on_other_is_graph` (check (g)). The distinctions they bear show in THM5 and CEX3.
- **By construction:** CEX4.
- **(f):** each CEX4 criterion fails somewhere.
- **Doubts:**
  - `Lift` may be selection rather than agreement;
  - that K guides revisions is argued;
  - the bag literature is unchecked.

*[REV pointers added at 25 (THM3(c)), 28.ARG3, 58.THM5, 82.OPEN1 and DEPENDENCIES A7.]*

*[REV 99.REV1: (i) a common scale is needed only for comparisons between parties (99.THM1–3);
(ii) 95.THM2's role laws should not include "a common scale": the act law sees only the ordering
(99.THM4), so the scale is an interpersonal datum; (iii) yes/no wills do not "get a common scale for
free", they need none (`binary_scale_free`).]*

*[REV 101: Q2 is now a choice among three models of binding (ext, sinc, cont), all kept; sinc is ext
with sincerity as a validity condition of the act (`sinc_eq_ext_fold`).]*

*[REV 103 (audit-102 A6): `graded_will_not_from_evaluation` holds by construction (a free product), not in
general.]*
