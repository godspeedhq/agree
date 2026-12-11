# 84 — Is there one primary sense of "agree"? (00.OPEN1, 00.CONJ1)

*Stage 84. Date: 2026-12-10. The first question of the log, and one of the census's foundational
items (79). Work by an independent research agent; I scrutinised it before admitting it. Lean:
`PrimarySense.lean` (layer 2).*

## Plain-language summary

"Agree" has many senses:
- agreeing **on** something (being the same in some respect);
- wills **coinciding**;
- wills **overlapping** (some outcome suits everyone);
- a will **fitting** the world;
- agreeing **that** something is so;
- agreeing in **preference**;
- **covenants** being consistent;
- agreement being **settled** (exactly one outcome suits everyone);
- the "thick" senses: joint action, commitment, relationship.

Is one of them the root?

**Answer: overlap is the root, with one caveat.**
1. **Overlap generates all the "thin" senses.** Each is overlap after encoding the attitudes in a
   suitable way, the same way for everyone, or a property of what everyone accepts (84.THM1).
   "Agreeing on" a value is overlap of singletons. Fit at x is overlap after restricting to x.
   Settledness is "the common set has exactly one point".
2. **The reverse fails.** *[REV 91.REV11: under uniform-encoding generation (G_enc/G_set),
   for two parties and at least two outcomes; under first-order generation with test parties everything
   collapses (THM0).]* Sameness in a respect can never produce overlap, in any respect and with
   any test on the common values (84.CEX1).
   - Overlap between two parties is not transitive: {a} meets {a,b}, which meets {b}, but {a} does
     not meet {b}.
   - Three parties can overlap pairwise without overlapping jointly.
   - Sameness has neither feature.

   Fit fails in the same way. Each party can be checked for fit on their own; overlap cannot be
   checked one party at a time (84.CEX2). So 00.CONJ1, "agreement is consistency across entities",
   is supported. Sameness is the special case of consistency where each party holds a single value.
3. **One operation, several attitudes.** The same overlap applied to wills, to beliefs or to
   evaluations gives different senses. Those attitudes are not reducible to one another (25.THM1,
   82.CEX4). So the minimal generating set is **overlap × the attitude roles**. The thick senses add
   further primitives (choice, knowledge, time), so they are "agreement plus", not separate roots.
4. **The caveat is the fork of 12.** Is a will shared by several (P4ˢ) something more than the
   overlap of their wills?
   - Read as distinct wills overlapping (F-I), overlap is primary.
   - Read as one will held by several (F-S), the shared will is the bearer and overlap is derived
     from it. Two shared wills can have the same individual parts and still differ (84.CEX4).

   The mathematics does not decide between these readings. Following the standing instruction
   (keep both forks), both are recorded and neither is chosen.

---

**84.DEF1 (what "generates" means).**
- **G_enc:** N(P) ↔ ⋂ e(Pᵢ) ≠ ∅ for one uniform encoding e (82).
- **G_set:** N(P) ↔ Φ(⋂ e(Pᵢ)) for a uniform e and some property Φ of the common set.
- **G_FO:** first-order definability with fixed test parties.

**84.THM0 (`membership_from_overlap`, `membership_from_sameness`) [immediate].** With test parties,
overlap and sameness each recover membership, so the whole profile. ✓L So under G_FO, primacy is
empty. The question has content only under G_enc or G_set.

**84.THM1 (`sameness_iff_overlap_singleton`, `coincidence_iff_overlap`,
`codetermined_iff_overlap`, `fit_iff_overlap_restrict`) [general; immediate].** Each holds given at
least one party where stated. ✓L
- Sameness (01), coincidence (09.DEF2), co-determination (01.DEF6) and fit at x are overlap under a
  uniform encoding.
- With 82.THM2 (covenants) and 82.THM3 (settledness under G_set, not G_enc), overlap generates every
  thin sense.

**84.CEX1 (`overlap_not_from_sameness`, `sameness_pairwise`, `overlap_gap_witness`) [general].**
✓L
- For two distinct outcomes, no respect π and no property Φ of the common π-values matches overlap.
- n-party sameness is fixed by its pairs. Overlap is not: the hollow triangle.

**84.CEX2 (`overlap_not_separable`, `overlap_not_from_fit`) [general].** Fit at a point is checked
party by party; overlap is not. ✓L

**84.CEX3 (`coincidence_padoa`, `coincidence_not_set_property`) [model].** ({true},{true}) and
({true}, univ) have the same common set but differ on coincidence. ✓L So coincidence needs a
re-encoding before intersecting, not just a property of the agreement set.

**84.CEX4 (`shared_padoa`, `shared_is_overlap_of_copies`) [model; THM immediate].** ✓L
- The diagonal and the full Bool × Bool have the same projections, so the same role wills. They
  differ on whether (true,false) is agreed.
- A shared will is the overlap of copies of itself (12.THM5).
- So P4ˢ is not generated from role wills (12.THM4).

**84.PHIL1 (verdict on 00.OPEN1).**
- **Primary sense:** overlap under a uniform encoding, together with properties of the common set.
- **Generating set:** {overlap} × {attitude roles}.
- **Conditional on 12's fork:** under F-S, the shared will is a second primary bearer.
- 00.CONJ1 is supported, in this form: agreement is joint consistency, and sameness is its
  single-valued case.

**84.PHIL2 (agreeing to vs agreeing that).** The same overlap content distinguishes them only by the
attitude law (82.CEX4). That is a difference of role, not of sense of "agree".

*Standing check.*
- **Immediate:** THM0 and THM1 (each is a choice of encoding).
- **Substance:** the negative results CEX1–CEX3.
- **By construction:** the thick-sense separations (25.THM1), since their extra data are free.
- **Scope:** the verdict depends on G_enc/G_set as the notion of generation. The singleton encoding
  for coincidence maps into the space of wills itself. That is allowed under uniformity (83.REV7),
  but a stricter "outcomes not made of wills" criterion would exclude it.
- GK (28) as overlap is argued only. "Agree with" (endorsement), read as fit of another's
  proposition in one's own acceptance set, is argued only.

**84.OPEN1.** Formalise an honesty criterion stronger than uniformity, and check which of THM1's
encodings survive it.

*[REV 98: the root is renamed **joint consistency**; "coincidence" in the thin senses is will-equality.
There is no single primary sense: richer forms are conjunctions of independent components (98).]*
