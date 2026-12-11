# 98 — Joint consistency as the root; richer agreement in layers

*Stage 98. Date: 2026-12-11. This stage answers the user's instruction after 94: "Rename and layer,
preserving the established mathematical results wherever they remain valid."
- Call the root joint consistency, if accurate, without strengthening it.
- Build richer agreement from separable components.
- Distinguish neutrality, indifference, abstention, ignorance, compatibility, coincidence and
  agreement.
- Obtain non-coincidence from existing structure, without requiring that disagreement be possible.
- Audit every "agreement" theorem, and revisit stage 00.

Work by an independent research agent; I scrutinised it before admitting it. Its full report,
including the roughly 60-row audit table, is kept verbatim in
[consolidation/layers.md](consolidation/layers.md). Lean: `AgreementLayers.lean` (integration layer:
it imports `Levels` and `Bridges`).*

## Plain-language summary

**The rename is accurate.** What the log has called "agreement" since 09 (some outcome lies in
everyone's will) is **joint consistency**: everyone's will can be satisfied at once.
- It is stage 00's own word, "compatibility" (00.DEF2).
- It sees only the *set* of wills: not who holds them, how many there are, whether anyone takes a
  stance, or why they match.
- It applies word for word to obligations, which are nobody's stance (72.THM1).

So it needs no strengthening; it needs a more modest name.

**Richer agreement is built in layers.** Each form is joint consistency, or something else, **plus**
independent components:
- comparability (a common matter);
- a meaningful stance (each party actually rules something in and something out);
- a shared stance (something everyone rules out);
- distinctness of the parties;
- knowledge of the fit;
- non-coincidence (each one's will makes a difference to the other's contribution);
- commitment over time;
- realisation (the outcome actually falls in every will).

Each component can fail while the others hold (98.THM1–2). Joint consistency is **necessary** for a
form exactly when the form says the wills *are* consistent, or that the outcome *does* fit. It is
**sufficient** for none of the richer forms. Agreement-that and shared stance need no consistency.
Covenants need commitment and the full account of joint action (GJ) does not. GJ needs
non-coincidence and Agr₂₃ does not.

**Absence of opposition is not agreement (98.THM3).**
- Parties with no stance at all, neutral or abstaining, pass the joint-consistency test.
- Failing the test lumps together two different things: a party who is incoherent alone, and parties
  who conflict.
- Every pair can be consistent while the whole group is not (00.CEX1, now in Lean).
- Identical acts can hide wills with nothing in common.

**Non-coincidence needs no new primitive (98.THM4).** The log's existing difference-making (09.DEF3,
80) yields it. A snapshot of wills, acts and outcome cannot tell coincidence from agreement; that is
00.ARG1, now machine-checked. Non-coincidence does **not** require that disagreement be possible:
- under one necessary will it survives in the counterpossible reading;
- in the restricted reading it needs wills that *can vary*, not wills that can conflict.

Its one dependence is the stipulated law that wills guide acts (82).

**The audit (98.REV1).** **No theorem becomes false.** Most "agreement" results establish joint
consistency only. The corrections are in wording, plus two word collisions:
- "coincide" has meant both **equal wills** (09, 12, 33, 84) and **accidental match** (00.ARG1);
- "aligned" (23.DEF2) has meant joint consistency.

Stage 00's starting question is answered **as a layering**:
- "share" is joint consistency or a shared stance;
- "stance" is a meaningful stance;
- "distinct" is Agr₂₃;
- "common matter" is comparability.

None of these gives the others. 00.CONJ1, "agreement is consistency across entities", is **exactly
true of the root and false of every richer form**. There is **no single primary sense of agreement**.

---

**98.DEF1 (components).**
- `JointConsistent P` (⋂ Lᵢ ≠ ∅; formerly "agreement", Agr₀₉).
- `Comparable`, with three-valued `AgreeOn`/`DisagreeOn`.
- `AllMeaningful` (each Lᵢ ≠ ∅, X).
- `SharedStance` (⋃ Lᵢ ≠ X).
- `Agr23` (JC ∧ distinct records).
- `EachKnowsJC`, `CommonKnowsJC`, `KnownFit`, `Recognises`.
- `CrossResponsive`, `CrossResponsiveOn` (J3′).
- `Committed`, `Covenant`.
- `Realised`.
- Concord := JC ∧ SharedStance.

*Free:* profiles, records, information, the response map, trajectories. *Derived:* agreement sets,
events, E/CK, difference-making.

**98.THM0 (`jc_iff_sInter_range`, `jc_iff_one_party`, `jc_iff_jointlySatisfiable`, `jc_mono`,
`jc_univ`, `not_jc_of_empty`, `jc_comp_surj`) [general; several immediate].** ✓L
- JC depends only on the set of wills.
- It is the self-consistency of one combined will (00.CONJ1 for the root).
- It is the same notion for obligations.
- It is upward closed: no-stance parties pass, and one empty will defeats it.
- It cannot count parties.

**98.THM1 (`seven_combinations`, `meaningful_of_concord`) [model; general].** For two parties and
three outcomes, (JC, AllMeaningful, SharedStance) take every combination except (T, F, T). ✓L

**98.THM2 (forms as conjunctions; non-redundancy witnesses).** ✓L
- `agr23_padoa`: distinctness is not a function of the will profile.
- `compatible_not_aligned`, `aligned_not_jc`.
- `shared_iff_jc_compl`, `shared_iff_agreeThat`, `agreeThat_vs_jc`.
- `jc_not_realised`.
- `knownFit_realised` [immediate]: J1 is redundant given S5 J4.
- `picnic_full_information`, `responsive_not_known`: J3′ and J4 are each needed.
- `snapshot_breaks`, `committed_not_jc`, `covenant_endures`.

The full table is in [consolidation/layers.md §2](consolidation/layers.md).

**98.THM3 (`neutral_party_invisible`, `abstention_is_neutrality`, `neutral_indifferent_independent`,
`not_jc_iff`, `incoherent_not_conflict`, `pairwise_not_joint`, `identical_acts_not_jc`,
`realised_no_stance`) [models; general].** ✓L

**98.THM4 (`snapshot_padoa`, `necessary_alignment_noncoincident`,
`necessary_jc_restricted_noncoincident`) [models].** ✓L
- 00.ARG1's snapshot claim.
- Non-coincidence under necessary alignment (counterpossible reading).
- In the restricted reading it needs variable wills, not possible conflict.

**98.THM5 (`trichotomy`) [general].** Agree / disagree / incomparable via `HProfile`. The grain of
the matter (94.F1) is untouched. ✓L

**98.THM6 (`concord_not_monotone`, `committed_breaks_concord`) [models].** ✓L
- JC is upward closed and hereditary but does not glue.
- Shared stance is downward closed; concord is neither.
- Commitment preserves JC but not concord.

**98.REV1 (terminology, applied by REV markers, not silent rewrites).**
- 09.DEF1/2 and Agr₀₉ → **jointly consistent**; 23.DEF2 "aligned" → **jointly consistent**.
- "coincide" (meaning equal wills: 09.DEF2, 12.THM3, 33.THM3, 84) → **will-equality**.
- `ActualAgr` / `NecessaryAgr` (Consolidate) read as **actual fit** / **necessary fit**. The Lean
  names are kept to avoid breaking citations.
- 93's headline → "**joint consistency** is the root of the thin senses, conditional on 84.OPEN1".
- 00 §2's claim that two parties cannot separate sameness from compatibility is **incorrect as
  worded** (84.CEX1). What needs three parties is pairwise vs joint failure.
- 15.THM2 and 23.THM6 G2 are coincidence-type (separable).
- 58.THM1/81.THM1: commitment preserves JC, **not** concord.

**98.PHIL1 (verdict).** The root is joint consistency, accurately named and not strengthened. Richer
agreement is a family of conjunctions of independent components. JC is necessary exactly for the
factive forms. Linking covenants (86, 89) need a joint will and are **not** a conjunction of
individual components; they are kept as a separate form, a recorded fork.

**Open (recorded).**
- 94.F1, the grain of the matter (skipped by the user, to be re-asked).
- J3′ rests on the will→act law (82).
- "Agree with" (endorsement) has no formal component.
- The J6 source variants (00.ARG2/OPEN3) are not layered.

*Standing check.*
- **Immediate or by construction:** the conjunctions are definitional, and `jc_iff_jointlySatisfiable`
  and `knownFit_realised` are immediate. The content is the non-redundancy witnesses and the
  dependency results.
- **(f):** each component fails in some JC model.
- **(e):** integration layer, by its imports.
- **(c):** no Greek or Hebrew.

*[REV 100.REV1: `AgreeOn` builds in the outer reading of a fine will at a coarse grain, which biases
towards "agree" as readings coarsen (100.THM4). Every claim now names its frame (X, grain, mode), and
"incomparable" is relative to a stated class of admissible readings (100.THM11).]*

*[REV 103 (audit-102 A10, A14): `abstention_is_neutrality` holds by definition. THM5 (`trichotomy`) is for
the outer reading used by `AgreeOn`, which is not adopted (100.Q1).]*
