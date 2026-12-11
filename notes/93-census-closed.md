# 93 — The foundational census, closed

*Stage 93. Date: 2026-12-11. An update to stage 79's census. All 14 items classed foundational (F)
in 79 now have answers. This stage records how each was answered, what kind of answer it is, and what
remains. Every remaining question is classed as either extensible or a recorded fork.*

## Plain-language summary

**The fourteen foundational questions of stage 79 are all answered.** "Answered" does not always mean
settled: for several, the answer is that the mathematics allows two readings, and both are kept.

The theory now has these parts:
- **A small core:** a branching tree of possibilities, indexed choices, information and wills as sets.
  Agreement is overlap: some outcome suits everyone. Overlap is the root sense, and sameness and fit
  are special cases of it (84).
- **Things that are basic only for some purposes.**
  - Persistence ("the same party later") is needed to say who broke a promise, not to say whether
    people agree (81).
  - Shared kinds of act are needed only for "the same act" by different people (87).
  - Finer-than-possibility contents are needed only for agreeing *that* something necessary holds
    (85).
- **A normative layer**, with obligations, entitlements and powers in Hohfeld's sense, and two
  starting points:
  - **T_S:** all obligations come from one's own acts. Formally, everything is reachable from a state
    with no duties and no powers over others (92).
  - **T_N:** some obligations exist from the start.
- **Supported variations**, which the user asked to keep as separately identifiable models:
  - a joint will held as its own bearer, or the overlap of individual wills (88, 92);
  - an entitlement always correlative to a duty, or not (90);
  - an overridden promise that revives, or an extinguished one that does not (90);
  - accepting a decision as a commitment, or not (92).

**What remains is extensible, not foundational.** The remaining questions deepen existing structure.
None of them asks whether the core needs another basic ingredient.

## Table: the 14 F items of 79

| Label | Question | Answered in | Kind of answer |
|---|---|---|---|
| 00.OPEN1 | One primary sense of "agree"? | 84 (91.REV11) | overlap generates the thin senses under uniform encodings; attitudes stay several; F-S adds a second bearer |
| 08.OPEN6 | Do unity, love and covenant need T_N? | 86 (91.REV9) | covenant T_S (argued); unity neutral; love splits; T_N(good) vs T_N(obl) |
| 08.OPEN7 | An immutable core? | 81.PHIL3 | an injective preserved core suffices; origin is circular |
| 12.OPEN4 | Interventions on one will | 80 | three readings; only the whole group is a difference-maker within the possible |
| 14.OPEN2 | Shared act types? | 87 | not foundational for agreement; type-sameness needs a fixed identification |
| 14.OPEN3 | Persistence without index? | 81 (83.REV1) | primitive for attribution, idle for agreement |
| 20.OPEN1 | Is a will a set? | 82 (83.REV6–7) | yes for conditional wills via the graph enrichment; wills about wills open (extensible) |
| 22.OPEN2 | Patterns vs linking will | 86, 89 | sequential: patterns suffice; simultaneous: collective covenant; individual duties from a protocol |
| 25.OPEN1 | Is P6 derivable? | 81 | no theory-wide; yes under unique-matching criteria |
| 25.OPEN2 | Direction of fit by laws | 82 | yes, with an information law and an action law |
| 25.OPEN3 | Hyperintensional content | 85 (91.REV12) | not for agreement of wills (given A7); an optional description layer for agreement-that |
| 26.OPEN1 | Is directedness primitive? | 87, 90 | under T_S, an addressee; under T_N, a direction datum; one bond field for both |
| 63.OPEN1 | Reconceiving | 85 | no new material; one new update law (awareness growth) |
| 67.OPEN2 | Entitlement without promise | 87, 90 | a direction datum; standalone entitlement re-expressible except orphan claims |

## Still open, classified

| Label | Question | Class |
|---|---|---|
| 80.OPEN1 | mechanisms as structural equations | E |
| 81.OPEN1 | fission and fusion: what replaces breach? | E (extends P6 beyond bijections) |
| 82.OPEN1 | wills about wills: type-space hierarchies | E (the one known limit of set-wills; 82.THM4) |
| 84.OPEN1 | a stronger honesty criterion than uniformity | E |
| 85.OPEN1 | reconceiving prompted by the specific surprise | E |
| 85.OPEN2 | which weak logic for the description layer | fork, deferred until needed |
| 86.Q1–Q2, 87.Q1–Q3 | the user's forks | investigated (88–92); kept as supported variations |
| 88.OPEN1 | joint-will irreducibility | answered relative to the record (92.THM8) |
| 89.OPEN1 | acceptance as commitment | a fork, kept (92.CEX4) |
| 89.OPEN2 | exit | answered (92.THM5–6) |
| 90.OPEN1 | semantics of powers | answered (92) |
| 90.OPEN2 | collective duties reduced to members' conditional duties | E |
| 92.OPEN1 | voting rules, scope and delegation in the powers model | E |
| 78.OPEN1, 77.OPEN1 | robust realisation via good runs; NoNature equivalence | E |

**93.ARG1 (why none of these is foundational).** Each one either:
- extends a structure already in place (bijections → relations; one level of wills → hierarchies;
  single holders → voting rules); or
- chooses among options the core already allows (which logic; which reading).

None asks whether a new kind of primitive is needed for agreement itself. Three of them do touch a
known limit:
- **82.OPEN1:** wills about wills cannot live on one space (Cantor). This is the clearest frontier.
- **81.OPEN1:** fission strains attribution, not agreement.
- **90.OPEN2:** if collective duties prove irreducible, collectives become bearers. 90.CEX2 already
  allows this; it is not yet shown to be needed.

**93.ARG2 (the shape of the result).** The investigation set out to find the fundamental structures of
agreement. What it found:
- **one core operation**, overlap;
- **several attitudes it applies to**, irreducible to one another: will, belief, evaluation;
- **a small set of primitives**, each shown necessary by an independence result (25, 81, 85, 87,
  92);
- **a normative layer** that can be built on either of two starting points;
- **explicit forks** where the mathematics does not decide.

The audits (47, 56, 64, 74, 83, 91) repeatedly corrected prose that overstated the Lean. The Lean
itself has held: 754 theorems, no sorry, standard axioms only.

*Standing check.*
- The table records the kind of each answer.
- Where an audit revised an answer, the REV is cited.
- "Answered" includes "both readings kept".
- The classifications into E or fork are mine, argued, not proved.

*[REV 94.REV4: the closure is withdrawn. The consolidation challenge found two unasked foundational
questions (outcome space; binding norm), and three answers here rest on foundational conditions. See 94.]*

*[REV 98.REV1: the headline "agreement is overlap; overlap is the root sense" should read "**joint
consistency** is the root of the thin senses, conditional on 84.OPEN1; thick forms are conjunctions".]*

*[REV 102: the T_S summary relies on the binding rule: `ts_reachable_iff` (⇐) fails when no one may bind
themselves (97, `witnesses_need_rule`).]*
