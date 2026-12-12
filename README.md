# agree

An investigation into the fundamental nature of agreement. It seeks the irreducible mathematical
foundations of agreement through first-principles reasoning, with formal verification in Lean 4 to
follow.

## The question

What does it mean for distinct entities to agree? The aim is the smallest sufficient set of
independent principles from which agreement, and related notions, can be built. Those notions are
unity, distinction, authority, commitment, covenant, disagreement, breach and restoration. The
investigation also asks which of these are fundamental and which are derived. A derived property may
still be important.

## Inspiration, not axioms

The questions are inspired by how Scripture presents the relationship of the Father, the Son and the
Holy Spirit. The mathematics must stand on its own:
- Scripture prompts questions and tests interpretations. It is never an axiom.
- This is not a theological proof and does not seek one.
- No significance is attached to any number, including three, unless the mathematics forces it.
- Neither symmetry nor asymmetry, nor any particular interpretation, is assumed in advance.

## Method

- **Incremental.** Each stage is a numbered note in [`notes/`](notes/README.md). Every claim is
  tagged as a definition, assumption, theorem, counterexample, conjecture, rejected hypothesis, open
  question or philosophical observation.
- **History preserved.** Earlier conclusions are never silently rewritten. Revisions cite the entry
  they revise, and rejected ideas stay on record. Git records the history of the understanding, not
  the validity of the conclusions.
- **Established mathematics first.** Existing theory is used where it suffices (branching-time logic
  of agency, social choice, consensus models, discernibility, Helly's theorem). References are marked
  as verified or unverified.
- **Readable.** Each stage opens with a plain-language summary, and terms are collected in the
  [glossary](notes/GLOSSARY.md).
- **Formal verification later.** Formalisation in Lean 4 begins once the foundations are stable,
  with no `sorry` and no unjustified axioms. A first prototype is in [lean/](lean/README.md).

## Status

The research log has reached stage 108 (provisional release 0.1.0 at stage 103, see [RELEASE.md](RELEASE.md); stages 104–107 are bounded investigations after the user's decisions on that release). For an overview, start with the [synthesis](notes/SYNTHESIS.md)
and the [candidate core](notes/CORE.md) (stage 102, revised after an adversarial audit). The older
[synthesis of stages 00–56](notes/57-synthesis.md) is kept as part of the log.
- Stage 08 audited the foundations.
- Stages 09–17 rebuilt agreement as a joint relation among any number of parties, in a tree of
  possible histories, with leadership and authority as derived special cases. They also examined what
  "one will" can mean mathematically.
- Stage 18 is a second audit: [the current core, competing formulations and open
  questions](notes/18-second-audit.md).
- Stage 19 reduced the choice between individual and shared will to three independent choices. Stage
  22 keeps all three open and states exactly when they make a difference.
- Stage 20 showed that will and evaluation are both needed.
- Stages 21 and 23 separate the kinds of freedom, and the relations of agreement, unity, identity and
  coexistence, by their properties.
- Stage 24 is a third audit, together with a first Lean 4 prototype ([lean/](lean/README.md)). The
  prototype machine-checks a small set of results and corrected three of them.
- Stages 25–31 strengthen the foundations rather than extend them. They cover: which primitives are
  irreducible (25); leadership, authority and the other roles (26); knowledge, evidence and testimony
  (27); local versus collective agreement, with the database theorem's real assumptions (28);
  preference, capability, admissibility and obligation (29); five kinds of possibility, and necessary
  alignment versus identity (30); and an adversarial audit (31).
- A [dependency map](notes/DEPENDENCIES.md) records what rests on what. Lean is now used continuously:
  61 machine-checked theorems, each listed with its plain-language meaning in
  [lean/README.md](lean/README.md).
