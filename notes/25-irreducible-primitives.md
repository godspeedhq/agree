# 25 — Are the primitives irreducible?

*Stage 25. Date: 2026-12-10. Opens the "strengthening the foundations" phase requested by the user.*

## Plain-language summary

The user asked whether the structures accumulated so far are genuinely fundamental. For each one: why
is it needed, can it be derived from the others, what can no longer be said without it, and is some of
its complexity an artefact of how we chose to write things down. The user also warned against assuming
a single foundation, and against artificial simplicity.

**Method.** We use an established technique, **Padoa's method** (Padoa 1900; justified in general by
Beth's definability theorem, 1953; **[REF? — being verified]**). Suppose notion N could be defined from ingredients A. Then any two
situations that look the same in A would look the same in N. So to show that N **cannot** be defined
from A, it is enough to exhibit **one pair** of situations that agree on A and differ on N. This makes
necessity a matter of counterexample rather than intuition. The method is machine-checked in its
simple form (`padoa`, `not_definable_of_pair`).

**Findings.**

1. **No single foundation was found, and there is a reason why.** The ingredients do different
   *jobs*: time and branching, choice, knowledge, will, evaluation. Pairs of models show that no one of
   them can be defined from the rest (THM1).
2. **But many of them are made of the same material.** Knowledge, belief, will and evaluation can all
   be written as sets of possible histories, or as nested families of such sets. What distinguishes
   them is the **laws** each obeys, not the material:
   - knowledge must contain the actual history;
   - a will need not (that is what a breach is);
   - an evaluation is a nested chain of sets;
   - knowledge only ever sharpens over time, while a will can be enlarged.

   So the honest description is **one material, several roles, each role fixed by its laws** (THM3).
   This is irreducible complexity, but less of it than a list of primitives suggests.
3. **Some complexity was an artefact of representation.** Stage 14 added "act types" to choice
   partitions. In the concurrent-game representation used in computer science, choices are *labelled*
   actions from the start, and act types come for free. The total content is the same; only the
   packaging differs (THM4).
4. **Irreducibility is relative to the questions asked.** A primitive is necessary only relative to a
   list of notions we want to express. Remove "testimony" from the questions and knowledge may become
   dispensable. This dependence is stated rather than hidden (THM2, ARG1).
5. **A warning from the adversarial check:** treating propositions as sets of histories makes all
   necessary truths the same proposition. Then anyone who "agrees that 2 + 2 = 4" automatically
   "agrees" with every theorem of mathematics. That is a vacuous result produced by the representation,
   not a discovery (THM6). It is recorded as a limit of the current semantics.

---

## 1. The candidates

From 18 §2, with the additions since: P1 tree of moments (time and branching); P2 agents, choice
partitions and act types; P3 indistinguishability ~ᵢ; P4 individual attitudes, now in two roles (20):
will Lᵢ (admissibility) and evaluation uᵢ (preference); P4ˢ shared wills (only in some interpretations,
22); P5 semantics (propositions); P6 persistence of agents; P7 objective good (T_N only).

The target notions, the things we want to be able to express, are those of stages 00–24: agreement
(09 sense and 23 sense), selection, coordination, authority, commitment, breach, restoration, the five
freedoms, genuine joint agreement J1–J6, knowledge conditions, unity.

## 2. Necessity by separating pairs

**25.DEF1 (separating pair).** For a set A of ingredients and a notion N, an **A-pair for N** is two
models that coincide on every ingredient in A and differ on N.

**25.THM1 (each ingredient is needed for some target notion) [general; Padoa pairs].** For each row,
the pair shown agrees on all the *other* ingredients and differs on the target notion. So the target
notion is not definable without the ingredient.

| Removed | Pair | Notion lost |
|---|---|---|
| P1, branching (keep linear time) | a contingent and a necessary agreement have the same single history | every modal distinction: F-act, practical and agentive possibility (23.DEF4), necessity of agreement (23.THM6) |
| P1, time (keep a single moment) | a kept promise and a broken one are both one-moment models | commitment, breach, restoration, persistence of agreement |
| P2, choice | same tree; in model 1 the branch is i's choice, in model 2 it is nature's | difference-making by acts, execution, responsibility, dstit (14.DEF7) |
| P2, act types (keep partitions) | same tree and partitions, but "the same act" at two moments is identified differently | promise-keeping across moments, "doing it again" (14.REV3) |
| P3, ~ᵢ | same tree, choices and attitudes; in one model j can tell i's will, in the other cannot | J4 awareness, testimony, epistemic possibility (23.DEF4), the Halpern–Moses result (16.THM3) |
| P4, will | same evaluation, two wills (`will_not_from_evaluation`) | admissibility, costly restraint (20.THM1, `restraint_not_threshold`) |
| P4, evaluation | same will, two opposite evaluations (`evaluation_not_from_will`) | the cost of restraint; preference |
| P4ˢ | under I3–I6, same individual we-attitudes with or without a shared W, when T-DW is present (22.THM4) | breach vs error classification. *Not needed under I1–I2* |
| P5 | same attitudes on outcomes; "agree that φ" with different φ-assignments | agreement-*that*, as against agreement on what to do |
| P6 | two models with the same moment-by-moment labels but different cross-moment identifications of agents | "the same party" kept its word; identity over time |

*Proof.* Each pair is constructed from the earlier stage cited. For P4 the pairs are machine-checked. The
rest are small finite models of the kind built in 14–21. ∎

**25.THM2 (relativity of necessity) [general].** Each row of THM1 is necessity **relative to a target
notion**. If the target list is cut down, ingredients can become dispensable. *Example:* if J4
(awareness) and testimony are removed from the targets, no row needs P3.

**25.ARG1.** This is not a weakness but the shape of the answer. "Irreducible" means "irreducible for
these questions". The user's questions include knowledge, testimony, restraint and freedom, so every
row is live.

## 3. One material, several roles

**25.THM3 (common material, distinct laws) [general; parts machine-checked].**
- (a) Knowledge cells, belief sets and wills are all subsets of a space of histories, or of outcomes.
- (b) An evaluation is equivalent to its chain of threshold sets: "y is at least as good as x" holds
  iff y belongs to every threshold set that contains x (`le_iff_thresholds`, 20.THM4).
- (c) The roles are separated by laws, not by material:
  - **factivity:** the actual history lies in every known set. Knowledge has it; will and belief
    lack it;
  - **monotone refinement under perfect recall:** knowledge sharpens and never coarsens. Will may
    enlarge (12 change rules);
  - **nestedness:** evaluation is a chain. A single will is one set, not a chain;
  - **direction of fit:** a mismatch between will and world is a breach of the world's conformity to
    the will (07, 13). A mismatch between belief and world is an error in the belief (19.THM2).
- (d) Consequently there is no translation of wills into knowledge that preserves the laws: a breach
  model has the actual history outside the will, and factivity forbids that for knowledge.

**25.PHIL1.** "Direction of fit" is a philosophical notion (Anscombe; Searle) **[REF?]**. Mathematically
it shows up only as which side is classified as faulty when the two diverge. That classification is
22.THM4's DW-will vs DW-belief, so the philosophical distinction has a precise mathematical trace.

## 4. Complexity from representation

*(25.THM4 literature support corrected: a one-way embedding, not inter-translatability; 28.REV3.)*

**25.THM4 (choice partitions with act types ≈ labelled actions) [informal argument; recognised].** In
concurrent game structures (used for ATL), each agent at each state has a set of **action labels**, and
a transition function maps label profiles to successors. Stit models with act types (14.DEF4) carry the
same information: a label is an act type, and a cell is the set of histories through a labelled choice.
Inter-translations between strategic stit and ATL are in the literature (Broersen, Herzig & Troquard
**[REF? — being verified, see 25.REF]**).

*Consequence.* Stage 14's "act types added to partitions" is not a new layer of complexity. It is the
price of starting from partitions. Starting from labels, the cell is derived. The **content** (who can
do what, and when the same act recurs) is the same either way.

**25.THM5 (IA as product; the general case as a relation) [general].** At a single moment, the
choice structure of two agents is, up to nature's further branching, a relation R ⊆ C₁ × C₂ whose two
projections are onto. IA (14.DEF3) holds iff R = C₁ × C₂ (14.THM1).
- The strategic **game form** of game theory is exactly the IA case.
- The stit representation is more general because it also covers linked options (14.THM3, 23.THM6
  G3).

This generality is needed: linked options are one of the three grounds of necessary agreement (23).

## 5. A vacuity produced by the representation

**25.THM6 (coarse propositions trivialise agreement on necessary truths) [general].** Suppose
propositions are sets of histories, and "i accepts φ" is closed under logical consequence: accepting φ
and φ ⊆ ψ gives accepting ψ. Then every party accepts the universal set H. So all parties "agree that
ψ" for every necessarily true ψ, whatever they actually think.
*Proof.* Every acceptance set is contained in H, and closure under consequence gives acceptance of H.
Every necessary truth denotes H. ∎

**25.ARG2 (assessment).** This is the logical omniscience problem of epistemic logic **[REF? — standard;
e.g. Fagin, Halpern, Moses & Vardi 1995]**. It is not a finding about agreement. It does show that
**agreement-that** under coarse semantics is uninformative on necessary matters. If the investigation
needs agreement about necessary truths (mathematics, definitions) to be informative, P5 needs a
finer, hyperintensional semantics. Agreement on **what to do** (wills over outcomes) is unaffected.

## 6. The answer to "a small stable core?"

Not yet, and the reason is now precise.
- There are **at least five irreducible roles**: time and branching, choice, knowledge, will and
  evaluation. They are carried on **one material**, sets and chains of sets of histories.
- Two further ingredients, **persistence** and **semantics**, are needed for some target notions, and
  their present forms have known limitations: identity by index, and coarseness.
- Shared wills are needed only under some interpretations.

The **number of roles** is backed by separating pairs (THM1). The **sameness of material** is backed by
THM3. This is the form of the core the evidence currently supports. It is not declared stable.

## 7. Revisions

- **25.REV1 (of 14.REV3):** act types are a representational cost of partitions, not an extra layer of
  content (THM4).
- **25.REV2 (of 18 §2):** P4 is two roles on one material, not "one of two" ingredients. Stage 20
  already decided that both roles are needed; 18 §2 still listed them as alternatives. That entry is
  superseded.

## 8. Open questions

- **25.OPEN1** *([REV] answered in 81: primitive for attribution, idle for agreement.)* Is persistence (P6) derivable from act types plus memory, as "the agent that remembers
  having done that"? Or is it irreducible? A separating pair would decide this.
- **25.OPEN2** *([REV] answered in 82: yes, with two laws, information and action.)* Can direction of fit be expressed *only* through update laws (what changes when world
  and attitude diverge)? If so, roles would be fully characterised by dynamics.
- **25.OPEN3** *([REV] answered in 85: never needed for agreement of wills, given A7; needed for
  knowledge-involving agreement-that on necessary matters, via an optional description layer.)* Does a hyperintensional P5 add a new primitive, or can it be built from the existing
  material (for example, propositions as sets of *impossible* as well as possible histories)?

## 25.REF (verification log)

The Broersen–Herzig–Troquard reference, and the Padoa/Beth statements, are being checked against
original sources; see stage 26's reference log for the outcome.

*[REV 95.THM2: under graded wills, THM3(c)'s material clause ("one set, not a chain") fails; will and
evaluation are then separated only by role laws (act law; common scale).]*
