# 64 — Seventh audit (stages 58–62)

*Stage 64. Date: 2026-12-10. Independent adversarial audit of 58–62, with Lean recompiled. All repairs
are applied here or marked in place.*

## Plain-language summary

No machine-checked theorem was wrong. The same two faults found in 47 and 56 appeared again:
- **summaries said more than the theorems;**
- **"computed" or "built" was said of things that are free data or argued.**

There was also a Greek error. Stage 59 drew a contrast between two Greek verbs in 1 Corinthians 2:11.
But the Greek text behind the KJV uses the **same** verb in both places. The contrast exists only in
some modern editions, so it is withdrawn.

---

## 1. Findings and repairs

**64.REV1 (58 and 60: by construction; wording).**
- 60's breach model: each consequence is governed by one free parameter, so THM8's independence holds
  by construction. The only derived link is THM7.
- The model's wills also did not concern performance. They now do: both parties willed performance,
  and i was committed to it (`iWill`, repaired in Lean).
- 60.THM5: trust is a free attitude in the model; only "justified" is computed. Both are admitted in
  60.
- 58 summary: "no single outcome stays acceptable throughout" was false for particular trajectories.
  Now: "no outcome is guaranteed in advance".
- 58.ARG1's "third route" applies to agreement of **wills** only, and is itself a self-restriction.
- 58's "anchor" is renamed **fixed common outcome**: GLOSSARY had two incompatible "anchor" entries.
- 58's Rel₂-as-K3a is marked as a stipulation, and the 54 table row has a pointer.
- 60 summary: a breach changes agreement only if **some** will narrows (58.THM2), not necessarily the
  breaker's.

**64.REV2 (59: Greek and interpretation).**
- **1 Cor 2:11.**
  - The verbs' subjects are "who/no one", not the spirits.
  - Nestle 1904, Westcott–Hort and Tischendorf read οἶδεν … ἔγνωκεν.
  - The Textus Receptus (Stephanus 1550, Scrivener 1894), the Byzantine and the Greek Orthodox texts
    read οἶδεν twice.
  - The contrast is withdrawn. The interlinear pages do not name their base text, so the parsing of
    every verse in 59 is relative to an unnamed edition (believed to be a critical text). This is
    recorded as a standing caveat on 59 §2.
- The glosses of ὅτι and the βουλή / βούλομαι relation are marked as general lexicography.
- **Three readings are now marked [PHIL] interpretations:**
  - 59.PHIL1's "no man taketh it" as excluding the Father;
  - "glory given without loss";
  - 59.PHIL14's "reliance justified only if constancy is known". That one is a definition in 60, and
    arguable.

**64.REV3 (60: primitives, citation, scope).**
- "No new primitive under T_S" is an **argument**, not a theorem:
  - T_S is **identified** with "obligations come only from commitments";
  - "addressed commitment ⇒ entitlement" is a definitional bridge principle (already in 26.DEF1);
  - in Lean, entitlement is a bare datum, and capability, permission and commitment are not
    modelled.
- **Citation corrected:** 25.THM4 is a one-way embedding (28.REV3), not interchangeability.
- **60.THM1's hypothesis** ("j's information does not anticipate i's choice") is now kept in every
  restatement, and "disclosed" is widened to "anticipated". The Hebrews passage is no longer called
  "the one way out".
- THM1, THM2, THM9 (and 58.THM4) are marked immediate from the definitions.
- **Wording:** Ann and Ben's case is "justified reliance", with expectation kept separate.

**64.REV4 (61–62: scope and pointers).**
- 62 summary: "proved on paper, refereed, for well-ordered histories" added; "nothing changes" is
  restricted to well-ordered histories.
- "Global NoNature = local + no limit splits": only ⇒ holds in general. The converse needs immediate
  successors (false in dense time), and THM4's restatement is restricted accordingly.
- The equivalence-relation half of 62.THM1 is marked paper.
- 61: "modulo BFMY", and BFMY is stated for **finite** hypergraphs. Lean has no α-acyclicity.
- DEPENDENCIES' 41.THM0 row now reads "(⇒) ✓L modulo BFMY; (⇐) 28.COR1 paper".
- **Missing pointers added:** 41.THM0 → 61; 14.OPEN1 → 62. The 32.OPEN3 pointer now says "paper,
  refereed" and notes that calling the branching "nature" is a definitional choice.

## 2. What held up

- All Lean files compile with no sorry and only standard axioms, and every theorem is in the axiom
  report.
- **58:** THM1–3 and THM6–8 match their definitions; CEX3 fires; THM2 supports 13.THM3(b).
- **61:** the encodings of BFMY's two cases are faithful; REV1's three items are correct.
- **62:** the Lean lemmas are faithful; THM4's paper proof checks; the referee's caveats are
  recorded.
- **59:** the LING/PHIL separation holds; no theological conclusion is drawn; the God-and-people
  passages stay illustrations.

## 3. Lesson

**64.ARG1.** Three audits in a row (47, 56, 64) have found the same faults. A standing check is now
adopted for every stage that builds a model:
- **(a)** list which quantities in the model are **free parameters** and which are **derived**,
  before stating any independence;
- **(b)** restate each theorem's hypotheses in every plain-language summary of it;
- **(c)** for any original-language claim, name the edition.
