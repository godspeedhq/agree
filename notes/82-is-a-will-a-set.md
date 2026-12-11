# 82 — Is a will always a set? (20.OPEN1, 25.OPEN2)

*Stage 82. Date: 2026-12-10. A foundational question from the census (79). Agreement-as-overlap (09)
rests on wills being sets of acceptable outcomes (assumption A7, marked open). Work by an independent
research agent; I scrutinised it and corrected one framing before admitting it. Lean:
`WillShape.lean` (layer 2).*

## Plain-language summary

Real wills seem to have more shape than "these outcomes are acceptable":
- **conditions:** "I'll go if you go";
- **priorities:** "ideally A; failing that, B";
- **reasons:** "I agree because …".

Must the framework's wills carry such structure?

**Answer: a will can be taken to be a set without loss, provided the structure is moved into the
outcomes (82.THM1).**
- A conditional will becomes a set of (condition, outcome) pairs.
- A priority becomes a condition on what is feasible.
- A reason becomes a coordinate of the outcome.

Nothing is lost *[REV 83.REV6: proved bijective for conditional wills only. For covenants the map is
not injective (vacuous = unconditional), losing only agreement-irrelevant detail; for priorities and
reasons this is argued, and `reasonWill r ∅` forgets r]*: each structured will corresponds exactly to one such set, and agreement under each
condition is overlap of those sets. Stage 66's networks of conditional promises are already an
instance: their consistent states are exactly the agreement set of the corresponding set-wills
(82.THM2).

**Two limits:**
1. **The move must be honest.** *[REV 83.REV7: the operative condition is **uniformity**. 82.CEX3
   needs per-party encodings; with a uniform encoding even over a space built from attitudes,
   non-hereditary notions stay excluded. "Outcomes must not be made of the wills" is not formalised.]* If each party may encode its will in its own way, or the outcome
   space may be built from the attitudes themselves, then **anything** can be called overlap, and
   the claim becomes empty (82.CEX3). The encoding must be the same for everyone, and the outcomes
   must not be made of the wills.
2. **Wills about wills.** A will conditioned on other parties' arbitrary wills cannot live on a single
   outcome space that records every will over itself. This is Cantor's theorem (82.THM4). That needs
   a hierarchy, as in type spaces for beliefs. It is the one place *[REV 83.REV8: the one place found; exhaustiveness is not proved]* where set-wills over a single
   space genuinely fail.

**What really separates kinds of agreement** is not "set vs structured will". It is whether the
notion is **existential** ("some outcome suits everyone": overlap) or about **uniqueness or selection**
("exactly one outcome suits everyone", "the least consistent state"). The second kind cannot be
overlap under any honest encoding (82.THM3). It is still definable from set-wills, as a property of
the agreement set and its order.

**Will vs evaluation (25.OPEN2).** Both are unmoved by evidence about which world is actual: neither
is a belief. What separates a will from an evaluation is how each relates to **action**. Acts are
guided by the will when the two diverge (costly restraint, 20). So the roles are distinguished by
two laws, one for information and one for action. *[REV 83.REV8: the laws are stipulated, so CEX4 holds by construction; no evaluation appears in the
Lean; `cond_agreement` and `evidential_loses` assume at least one party.]* Two attitudes with the same static content can
behave differently under the same evidence (82.CEX4).

---

**82.DEF1.**
- `CondWill C X = C → Set X`.
- `graphOf w = {(c,x) | x ∈ w c}`.
- `planWill w = {p : C → X | ∀ c, p c ∈ w c}`.
- `AgreeAt c P`: the wills at condition c overlap.
- `netWill v`: 66's covenant as a set over performance states.
- `reasonWill r L = {r} × L`.
- `OverlapAgr e P`: overlap after a **uniform** encoding e.
- Update laws: `condUpd` (conditioning), `keepUpd` (invariant), `Guides` (acts drawn from will ∩
  feasible).

**82.THM1 (`graphEquiv`, `graphOf_injective`, `graphOf_iInter`, `agreeAt_iff_graph`,
`factors_through_graph`, `bound_recoverable`, `reason_overlap_iff`) [general; immediate].** ✓L
- Conditional wills correspond exactly to sets over C × X, preserving inclusion and intersection.
- Agreement at c is overlap within the fibre over c.
- Every notion on conditional profiles factors through the graph-wills.
- Overlap of reason-wills means the same reason and overlapping outcomes.

**82.THM2 (`consistent_iff_mem_agreementSet`, `lfp_least_of_agreementSet`) [general].** 66's
consistent states are exactly the agreement set of the netWills, and the forced performers are its
least element. ✓L So the fixed-point reduction (66) and the graph reduction are the same reduction.

**82.CEX1 (`plan_reduction_lossy`) [model].** Two conditional wills with the same plan-set differ on
agreement at a condition. ✓L
*Correction (my review):* the loss arises only because one branch is **empty**, which makes the
plan-set empty. If every branch is non-empty, each branch is the projection of the plan-set, so the
plan reduction is faithful. The substantive difference is the **notion** of agreement: plan overlap
means agreement under **every** condition (`plan_overlap_iff`), graph overlap means under **some**
(`graph_overlap_iff`).

**82.CEX2 (`priority_padoa`, `vacuous_eq_unconditional`) [model].** ✓L
- Two prioritised wills with the same top set diverge on agreement once the feasible set excludes
  it. So priorities must become feasibility conditions.
- A vacuous condition and an unconditional commitment induce the same set-will. This is
  agreement-irrelevant (74.REV11).

**82.THM3 (`overlap_hereditary`, `overlap_of_downClosed`, `not_overlap_of_not_hereditary`,
`settled_not_hereditary`) [general].** ✓L
- Uniform overlap notions are hereditary: dropping or duplicating parties preserves agreement.
- Every down-closed family of "agreeable sets of wills" is overlap over some space.
- A non-hereditary notion is overlap under no uniform encoding. "A unique agreed outcome" is such a
  notion.

**82.CEX3 (`overlap_trivial`) [general].** With per-party encodings and an outcome space built from
the agreeing profiles, every notion is overlap. ✓L "A will is a set" needs the uniformity
constraint to have content.

**82.THM4 (`no_space_records_all_wills`) [general; immediate, Cantor].** No outcome space records, at
its points, every will over itself. ✓L The analogue for beliefs is Brandenburger–Keisler (REF?).

**82.THM5 (`keep_agreement_stable`, `cond_agreement`, `evidential_loses`, `roles_exclusive`,
`guided_fulfils`) [general].** ✓L
- Under the invariant law, information never changes agreement.
- Under conditioning, the agreement set becomes A ∩ E.
- A law that respects evidence and does not expand loses agreement when the evidence excludes it.
- No law is both invariant and evidence-respecting at an attitude not already inside the evidence.
- Under a guiding act law with feasible overlap, some next world fulfils every will.

**82.CEX4 (`law_padoa`) [model].** Same static profile, same evidence: agreement survives under the
invariant law and is lost under conditioning. ✓L

**82.PHIL1 (verdict on A7).**
- A will is a set **without loss of generality, relative to the graph enrichment**. That covers
  conditions on acts, information and feasibility, priorities as feasibility conditions, reasons as
  coordinates, and covenants as performance states.
- Conditioning on **arbitrary wills** needs a hierarchy. That remains open (82.OPEN1).
- The structure does not disappear. It moves into the outcome space, as 33–36 already did for
  intentions conditioned on knowledge.

**82.PHIL2 (verdict on 25.OPEN2).**
- Yes, given two laws: information (invariant vs conditioning) and action (guiding or not).
- Direction of fit separates will from **belief** (P3).
- Will and **evaluation** are separated by act guidance when they diverge (20's costly restraint).
- An information-invariant attitude that does not guide acts (a preference, or a stubborn belief)
  differs from a will only in the act law.

*Standing check.*
- **Immediate:** THM1, THM4, `roles_exclusive`, `keep_agreement_stable`.
- **Substance:** THM2, THM3's characterisation, CEX1–4.
- **Philosophical choice:** uniformity as the criterion of an honest encoding. For covenants, the
  encoding mentions the holder's own coordinate.
- **Argued only:** restraint for a reason needs two sets plus a reason label, not a third attitude.

**82.OPEN1.** Wills about wills: do type-space hierarchies suffice for wills conditioned on others'
wills, as they do for beliefs?

*[REV 95.THM6: Cantor's limit bites only for self-inclusive wills; commitments about one's own will and
wills conditioned on others' first-order wills need no hierarchy. 82.OPEN1 is foundational only in its
self-inclusive part.]*
