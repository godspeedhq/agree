# Research log — conventions

This directory is the running log of the AGREE investigation. One file per stage,
numbered sequentially (`00-…`, `01-…`, …). Files are append-only in spirit:
earlier conclusions are **never silently rewritten**. When understanding changes,
the later file records a revision (tag `[REV]`) that names the original claim
by its identifier, says what changed and why. The earlier file may receive a
one-line forward pointer ("revised in 03, R3.1") but its original text stays.

## Status tags

Every substantive statement carries one tag.

| Tag | Meaning |
|---|---|
| `[DEF]` | Definition. A choice of meaning; neither true nor false, only useful or not. |
| `[ASM]` | Assumption adopted for the current stage of work; may be dropped later. |
| `[AX]` | Axiom: an assumption proposed as fundamental to the theory. (None yet.) |
| `[THM]` | Proven statement, with proof given, *relative to the stated definitions and assumptions*. |
| `[CEX]` | Counterexample: a concrete model showing an implication fails. |
| `[ARG]` | Informal argument: persuasive reasoning that is not a proof. |
| `[CONJ]` | Conjecture: suspected, not established. |
| `[REJ]` | Rejected hypothesis, with the reason it was rejected. Kept on record. |
| `[OPEN]` | Unresolved question. |
| `[PHIL]` | Philosophical observation or interpretation. **Not a mathematical claim.** |
| `[LING]` | Linguistic observation about the text (wording, grammar, parsing), stated without interpretation. (From stage 04.) |
| `[REF✓]` | Literature reference checked against a source. |
| `[REF?]` | Literature reference from recollection, not yet checked. |
| `[REV]` | Revision of an earlier entry (must cite the entry's identifier). |

In implication tables, ✔ marks a proven implication and ✘ one refuted by a counterexample.

Identifiers have the form `<stage>.<tag><n>`, e.g. `01.THM3`, so later notes can
refer back precisely.

## Ground rules (from the project brief)

- The theological inspiration informs the questions; it does not constrain the conclusions.
- No significance is attached to the number three unless the mathematics supplies one.
- A proof establishes a claim relative to its definitions. Whether the definitions
  capture the intended concept is a separate, always-open question, recorded as `[PHIL]` or `[OPEN]`.
- Negative results and rejected lines of investigation are recorded, not deleted.
- Lean formalisation comes much later.

## Index

**Start here:** [SYNTHESIS.md](SYNTHESIS.md) (what the log establishes, stages 00–101) and
[CORE.md](CORE.md) (the candidate foundational core), both written at stage 102 and revised after
the adversarial audit ([consolidation/audit-102.md](consolidation/audit-102.md)).

- [00 — Foundations: what must be true for "agree" to mean anything](00-foundations.md)
- [01 — Sameness, compatibility, co-determination; differentiated unity](01-sameness-compatibility-codetermination.md)
- [02 — Where possibility lives: "one will" vs "compatible wills"](02-locus-of-possibility.md)
- [03 — Textual verification and context](03-textual-verification.md)
- [04 — Wider Scripture, original language, and what they challenge](04-wider-text-and-language.md)
- [05 — Time, commitment and knowledge](05-time-commitment-knowledge.md)
- [06 — Authority's restraint, self-giving re-examined, dimensions of perfect agreement](06-authority-selfgiving-perfection.md)
- [07 — Breach and restoration](07-breach-and-restoration.md)
- [08 — Audit of the foundations](08-foundations-audit.md)
- [09 — Agreement without a leader](09-agreement-without-a-leader.md)
- [10 — Direction, rank, authority, leadership; distinguishing; must there be a decision?](10-direction-rank-authority-decision.md)
- [11 — Levels of joint agreement; mutual support; many participants](11-levels-of-joint-agreement-and-many-parties.md)
- [12 — One will](12-one-will.md)
- [13 — Perfection, breach and restoration, revisited](13-perfection-breach-restoration-revisited.md)
- [14 — The branching structure: definitions and reductions](14-branching-structure.md)
- [15 — Re-deriving stages 01–07 in the branching structure](15-rederivation-in-the-tree.md)
- [16 — Genuine joint agreement, tested](16-genuine-joint-agreement-tested.md)
- [17 — Shared and individual wills together; membership; overlapping wholes](17-shared-and-individual-wills.md)
- [18 — Second audit: the core after stages 09–17](18-second-audit.md)
- [19 — The joint-content fork](19-the-joint-content-fork.md)
- [20 — Will and evaluation: is one enough?](20-will-and-evaluation.md)
- [21 — Kinds of freedom, and the possibility of disagreement](21-kinds-of-freedom.md)
- [22 — "One will": the three choices, each followed independently](22-one-will-three-choices.md)
- [23 — Agreement, unity, identity, coexistence](23-agreement-unity-identity-coexistence.md)
- [24 — Third audit, and what the Lean prototype found](24-third-audit-and-lean.md)
- [25 — Are the primitives irreducible?](25-irreducible-primitives.md)
- [26 — Leadership, authority and coordination, re-examined](26-roles-authority-coordination.md)
- [27 — Knowledge, evidence and testimony](27-knowledge-evidence-testimony.md)
- [28 — Local and collective agreement](28-local-and-collective.md)
- [29 — Preference, capability, admissibility, obligation, choice](29-preference-capability-admissibility-obligation.md)
- [30 — Five kinds of possibility; necessary alignment and identity](30-possibility-necessity-identity.md)
- [31 — Adversarial audit](31-adversarial-audit.md)
- [32 — The branching tree in Lean](32-the-tree-in-lean.md)
- [33 — Common knowledge: where it comes from](33-common-knowledge.md)
- [34 — The five freedoms: independence shown in full](34-five-freedoms-independence.md)
- [35 — Intentions conditioned on belief](35-belief-conditioned-intentions.md)
- [36 — Fourth audit: stages 32–35](36-fourth-audit.md)
- [37 — Roles re-examined: selection, facilitation and execution](37-roles-reexamined.md)
- [38 — Carrying out a plan whatever nature does](38-robust-realisation.md)
- [39 — Sweep of models described only in words](39-sweep-of-word-models.md)
- [40 — Symmetry rules out leadership by deference too](40-symmetry-and-deference.md)
- [41 — Every cyclic pattern can be locally consistent with no joint outcome](41-cyclic-patterns.md)
- [42 — Yes-or-no wills suffice](42-yes-or-no-suffices.md)
- [43 — Genuine joint agreement without common knowledge, built](43-the-repaired-table.md)
- [44 — The senses of "disagreement was possible", rebuilt by level](44-senses-by-level.md)
- [45 — The readings of "meaningful agreement", rebuilt](45-meaningful-rebuilt.md)
- [46 — The messengers: agreement over an unreliable channel, proved](46-the-messengers.md)
- [47 — Fifth audit (stages 39–45)](47-fifth-audit.md)
- [48 — Direction, rank, authority and leadership, built](48-direction-rank-authority-built.md)
- [49 — "I'll go if I'm fairly sure you will": a sharp threshold](49-fairly-sure.md)
- [50 — Infinite chains: local agreement and plans still add up](50-infinite-chains.md)
- [51 — Two decisions by the user](51-two-decisions.md)
- [52 — The perfections of stage 06, built](52-perfections-built.md)
- [53 — Carrying out, originating and authorising, built](53-source-built.md)
- [54 — The levels of joint agreement, built; the rebuild completed](54-levels-built.md)
- [55 — A leader inside a partial symmetry](55-leader-in-a-partial-symmetry.md)
- [56 — Sixth audit (stages 46, 48–54)](56-sixth-audit.md)
- [57 — Synthesis: what stages 00–56 establish](57-synthesis.md) (superseded as a starting point by [SYNTHESIS.md](SYNTHESIS.md) and [CORE.md](CORE.md))
- [58 — Commitment over time, built](58-commitment-over-time.md)
- [59 — Scripture revisited in the light of the results](59-scripture-revisited.md)
- [60 — Trust, reliance, obligation and breach](60-trust-reliance-breach.md)
- [61 — The cyclic-pattern embedding, built](61-cyclic-embedding-built.md)
- [62 — Limit moments](62-limit-moments.md)
- [63 — Trust from a history of interactions](63-trust-from-history.md)
- [64 — Seventh audit (stages 58–62)](64-seventh-audit.md)
- [65 — Rings of conditional covenants](65-rings-of-covenants.md)
- [66 — Networks of conditional covenants](66-networks-of-covenants.md)
- [67 — Obligations not created by commitment (T_N alongside T_S)](67-t-n-alongside-t-s.md)
- [68 — The layers of the theory, and checking that they compose](68-layers-of-the-theory.md)
- [69 — Knowing a person, and relationships with no first moment](69-persons-and-no-first-moment.md)
- [70 — Threshold networks of covenants, and reputation](70-thresholds-and-reputation.md)
- [71 — Maximal chains in Lean, and busy choosers characterised](71-busy-choosers-characterised.md)
- [72 — When many obligations can all be met](72-families-of-obligations.md)
- [73 — Indwelling, love, grounds, and learning a disposition](73-indwelling-love-grounds-learning.md)
- [74 — Eighth audit (stages 63–72)](74-eighth-audit.md)
- [75 — Can obligations be defined from attitudes? (reductive T_N)](75-reductive-t-n.md)
- [76 — Exactly where an even-handed rule is impossible](76-where-neutrality-fails.md)
- [77 — One theory of the branching tree](77-one-tree.md)
- [78 — When some branching is nature's: escaping busy choosers](78-escaping-busy-choosers.md)
- [79 — What remains foundational: a census of open questions](79-what-remains-foundational.md)
- [80 — Can one change a will that cannot differ?](80-interventions-on-one-will.md)
- [81 — Is "the same party over time" a primitive?](81-persistence.md)
- [82 — Is a will always a set?](82-is-a-will-a-set.md)
- [83 — Ninth audit (stages 73–82)](83-ninth-audit.md)
- [84 — Is there one primary sense of "agree"?](84-one-primary-sense.md)
- [85 — Coming to see a new possibility; contents finer than possibilities](85-reconceiving-and-fine-content.md)
- [86 — Are patterns in acts enough for covenant? Do unity, love and covenant need T_N?](86-patterns-links-and-t-n.md)
- [87 — Must act types be shared? Is "owed to" a primitive?](87-act-types-and-direction.md)
- [88 — One will held jointly, or the overlap of many? Both, in one structure](88-joint-and-individual-wills.md)
- [89 — Covenants that bind a relationship; binding without acceptance](89-collective-covenant-and-binding.md)
- [90 — Entitlement, direction and invalid promises (Hohfeld)](90-hohfeld-direction-invalid-promises.md)
- [91 — Tenth audit (stages 83–90)](91-tenth-audit.md)
- [92 — What powers do: promising, accepting, leaving, and choosing a joint will](92-powers-exit-and-choice.md)
- [93 — The foundational census, closed](93-census-closed.md)
- [94 — Consolidation review](94-consolidation-review.md) (reports in [consolidation/](consolidation/))
- [95 — Wills with degrees; commitment as a will about one's own will](95-degrees-and-commitment-levels.md)
- [96 — Giving, reciprocal purpose, abiding, and delegation](96-giving-purpose-abiding-delegation.md)
- [97 — Why a promise binds: the binding norm made explicit](97-the-binding-norm.md)
- [98 — Joint consistency as the root; richer agreement in layers](98-joint-consistency-and-layers.md) (report in [consolidation/layers.md](consolidation/layers.md))
- [99 — Does graded agreement need a common scale? Will vs evaluation from the act law](99-scales-and-the-role-of-will.md) (report in [consolidation/scales.md](consolidation/scales.md))
- [100 — The outcome space and its grain](100-the-outcome-space.md) (report in [consolidation/outcome-space.md](consolidation/outcome-space.md))
- [101 — Commitment as attitude and as bond](101-attitude-and-bond.md) (report in [consolidation/attitude-bond.md](consolidation/attitude-bond.md))
- [102 — Synthesis and candidate core (draft)](102-synthesis-and-core-draft.md): [SYNTHESIS.md](SYNTHESIS.md), [CORE.md](CORE.md)
- [103 — Adversarial audit of the synthesis; repairs; provisional release 0.1.0](103-audit-repairs-and-release.md) (audit in [consolidation/audit-102.md](consolidation/audit-102.md); [RELEASE.md](../RELEASE.md))
- [104 — Three strong agreements, ordinal and cardinal, and the source of a common scale](104-strong-agreement-and-scales.md)
- [105 — Three readings, relative incomparability, and grain relative to purpose](105-readings-and-purpose.md)
- [106 — Validity, sincerity and the preferred model of promising](106-validity-and-sincerity.md)
- [107 — Changing parties: joining, leaving, absence, ending, splitting, merging, role change](107-changing-parties.md)
- [108 — Classification of every remaining question; re-synthesis after 104–107](108-classification-and-resynthesis.md): [SYNTHESIS.md](SYNTHESIS.md) §11, [CORE.md](CORE.md) (changes marked [108])
- [109 — Audit of 108; repairs; ability and coercion from agency; the changing-parties matrix](109-audit-repairs-agency-matrix.md) (audit in [consolidation/audit-108.md](consolidation/audit-108.md); [consolidation/open-classification.md](consolidation/open-classification.md))
- [110 — Verification audit of 109; final repairs; release 1.0.0 (provisional)](110-verification-audit-and-release.md) (audit in [consolidation/audit-109.md](consolidation/audit-109.md); [RELEASE.md](../RELEASE.md))
- [Dependency map](DEPENDENCIES.md) — primitives, assumptions, derived notions, results, imports, machine-checked, conjectures, open questions

**From stage 09:** agreement is defined jointly and anonymously for n parties by default. Following
a leader is treated as a special case, not as the definition. **Refined in stage 10:** neither
symmetry nor asymmetry is foundational; the theory must represent both without privileging either.

See also the [glossary of terms and notation](GLOSSARY.md). Each stage now begins with a plain-language summary.

## Scripture policy (from stage 04)

KJV is the primary English text; Greek (MorphGNT SBLGNT) and Hebrew (OSHB/WLC) are consulted
where wording matters. Full chapter context and passages that challenge emerging readings are
included. Scholarship may clarify language and history but its interpretations are never
assumptions of this investigation.

**Refined in stage 08:** the primary inspiration is the relationship of the Father, Son and Holy
Spirit. Other scriptural relationships serve only as illustrations, tests or counterexamples and do
not set foundations.
