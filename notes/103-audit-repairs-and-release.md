# 103 — Adversarial audit of the synthesis; repairs; provisional release 0.1.0

*Stage 103. Date: 2026-12-11. Consolidation steps 4 and 6. An independent agent audited
SYNTHESIS.md and CORE.md adversarially; its report is kept verbatim in
[consolidation/audit-102.md](consolidation/audit-102.md). A second agent applied the repairs, and I
checked them. The theory survives, so the provisional versioned release is made
([../RELEASE.md](../RELEASE.md), tag `v0.1.0-provisional`).*

## Plain-language summary

**The audit tried to break the two documents.**
- It checked all 550 Lean names cited (every one exists).
- It compared more than 90 theorem statements with the prose.
- It tested several claims in Lean.

No mathematical conclusion was contradicted. The problems were dropped hypotheses, "iff" where Lean
proves one direction, and claims of strength or independence beyond the evidence.

**Five blocking findings, all repaired by rewording; no new mathematics was needed.**
1. Stale "not yet repaired" claims, already fixed in 102.
2. "No commitment primitive" was stated for all three binding models, but proved only for ext and
   sinc. cont is argued only, and is kept as a fork.
3. The binding rule was said to be needed by T_N too. In fact obligations no one created bind
   without it. The rule is needed for obligations that **arise from acts**. "Every grounding ends in
   one unconferred element" holds **within** the modelling law that every change in obligations is
   the use of a held power.
4. "Irreducible" was overstated. Most primitives are independent only **by construction** (they are
   free parameters). Genuine separations are shown only for persistence, the common scale and,
   partly, the joint will. CORE now gives the kind of evidence for each primitive, with one consistent
   count: eighteen primitive data and six stipulated laws or assumptions.
5. Scripture: "no passage says 'one will'" holds only of the passages fetched. John 4:34 and
   6:39–40 speak of one will.

**Two scope limits are now explicit.**
- **Fixed populations**: a party splitting, merging, joining or leaving cannot be stated. This
  limits persistence, the joint will, the normative layer and commitment.
- **Agreement of wills only**: agreement on facts and about norms has no formal object beyond the
  attitude-blind root.

**Forks added rather than resolved.**
- On non-well-founded time, frames may be agreed all the way down.
- The power-exercise law vs intrinsically binding promises (the second is unmodelled).
- Infinitely many parties is an unmade definitional choice.

---

**103.THM1 (`jc_pull_preserves_iff_surjective`) [general].** For at least one party: joint
consistency is preserved by pullback for **all** profiles iff the grain is surjective. ✓L This is the
converse that 100.THM2 claimed but did not have.

**103.CEX1 (`saturated_needs_surjective`) [model].** `inner_eq_push_of_saturated` fails without a
surjective grain. ✓L

**103.REV1 (REV markers added).**
- 75: THM1 immediate.
- 95: THM2 by construction.
- 97: the rule's scope; grounding within the law; self-procedure powers.
- 98: abstention by definition; `trichotomy` on the outer reading.
- 100: the THM2 iff; THM3a's hypothesis; THM8's hypotheses; THM14–16 immediate.
- 101: ext and sinc only.
- 102: no longer a draft.
- consolidation/scripture.md: fetched passages only.

The SYNTHESIS, CORE, DEPENDENCIES (§1 rows for the binding rule, the frame, the validity record and
power levels; A13–A14), the GLOSSARY and the three READMEs were corrected; the readers' starting
point is now SYNTHESIS and CORE.

**103.PHIL1 (verdict).** The theory survives as a **provisional** candidate foundation. The release
claims what the evidence supports, states the scope limits, keeps every fork, and lists what is
open. Recorded for the user: whether 81.OPEN1 (fission and fusion) should be reclassified from
extensible to foundational. The audit suggests it, given the scope limit.

*Standing check.* Two new theorems (one general, one model). Everything else is wording repairs
against Lean statements. The build has 64 modules and 1200 theorems, with 0 sorry, axioms, missing
or errors, and no upward imports.
