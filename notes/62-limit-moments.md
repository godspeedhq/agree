# 62 — Limit moments (32.OPEN3)

*Stage 62. Date: 2026-12-10. User's plan, step 4. A research agent did this work; an independent
referee checked it adversarially; it is reconciled here. Items marked ✓L are machine-checked; all
others are proofs on paper, refereed.*

## Plain-language summary

So far the branching tree had either finite histories (32) or histories with one step after another
forever (50). Now allow a moment **after** infinitely many steps: a "limit moment".

**The question (32.OPEN3):** can limit moments create branching that no one chooses, even when no
chance move was put in?

**The answer: yes, in one situation** *(proved on paper and refereed, for well-ordered histories;
64.REV4)*. That situation is when two histories go on together
through infinitely many steps and then part with **no last moment in common**. Then the rule "no one
can choose between histories that haven't yet parted" (NC) forbids every agent from separating them,
so the split is made by no one. This is exactly the kind of "nature" stage 32 found makes planning
fragile. For well-ordered histories where every infinite run has a single limit after it, nothing changes
(62.COR1). In dense time other failures remain, as with the busy chooser below.

*Example.* Two travellers walk together along an endless path and arrive at one of two towns that
lie "beyond" the path. There was never a last fork where anyone chose the town. If each town has its own
arrangements, plans that work in one town may fail in the other, and no one could have steered.

**Two further findings:**
- If every history is well-ordered (each moment has a next one, and limits come after runs),
  independence of choices at every moment still guarantees that every combination of plans can be
  carried out. This extends 50 past the first infinity.
- Without well-ordering it can fail. Picture a "busy chooser" who makes infinitely many choices,
  crowding toward the start, and follows a self-referential plan: "choose yes iff every
  earlier choice was no". No history carries it out. This is like Yablo's paradox.

---

## 1. Definitions (14.DEF1 setting)

**62.DEF1.**
- A **limit moment** ℓ: a moment whose past ↓ℓ is non-empty with no maximum.
- A **limit split**: distinct histories h, h′ whose common part h ∩ h′ has **no maximum**. The common
  part is never empty, by the root and downward closure.
- **Local NoNature**: at every moment, distinct immediate successors are separated by some agent's
  cells (32's notion).
- **Global NoNature**: any two distinct histories are separated at some common moment by some agent.

## 2. Results

**62.THM1 (`nc_inseparable`, `not_undivided_at_max`) [general].**
- If h, h′ are a limit split, then NC forces every agent's cells to agree on h and h′ at every common
  moment.
- If h ∩ h′ has a maximum m, NC permits separating them at m: "undivided at m" is an equivalence
  relation (paper; not in `Limits.lean`).
- So limit splits are exactly the branchings NC hands to no one. ✓L (both halves of the local facts)

**62.THM2 [general].**
- (a) `no_limit_split_of_lub`: if h ∩ h′ has a least upper bound, it has a maximum, so there is no
  limit split. ✓L
- (b) A limit split exists iff some downward-closed non-empty chain D with no maximum has two
  incomparable upper bounds with no upper bound of D below both. *(Paper; the converse uses Zorn's
  lemma.)*

**62.CEX1 (limit rescue, no explicit nature) [model; paper].** *([REV] ✓L in 71.THM6.)*
- *Construction:*
  - a chain r₀ < r₁ < … with two incomparable limits ℓₐ and ℓ_b;
  - at ℓₐ two agents choose independently, giving four endings;
  - at ℓ_b their cells coincide, giving two endings.
- *Checks:*
  - it is a tree (14.DEF1), with six histories;
  - NC holds, trivially at each rₙ;
  - local NoNature holds;
  - every profile is realised, through ℓₐ (14.DEF5 asks only about moments on the history);
  - IA fails at ℓ_b, and mismatched profiles are not robustly realised.
- So 32.THM2 does **not** carry over with local NoNature.
- *Caveat (referee):* calling the ℓₐ/ℓ_b split "nature" extends 32's definition; it is a definition,
  not a theorem. It is well motivated by THM1: no agent can control it.

**62.LEM1 [general; paper].** *([REV] ✓L in 71.THM1.)* If every history is well-ordered, there is a global least moment.
*Proof:* take a history h (Zorn) and its least element r. For any x, a common lower bound c of x and
r lies in h by downward closure, so c = r ≤ x.

**62.THM3 [general; paper, uses choice].** *([REV] ✓L and strengthened in 71.THM2.)* If every history is well-ordered and IA holds at every
moment, every profile is realised. *Proof:* transfinite recursion from the root of LEM1.
- *Successor step:* by IA, a history h lies in the joint cell; step to the next moment of h. By NC,
  every history through it stays in the prescribed cells.
- *Limit step:* take the least element ℓ of h ∖ D for any history h ⊇ D. Then ↓ℓ = D.
- *Termination:* a Hartogs bound.

It holds **robustly**, in the sense that every initial segment that obeys the profile extends to a
realising history, whatever history in the joint cell and whatever limit is taken. (38.DEF1 is
defined only for discrete trees; this is its stated extension.) This generalises 50.THM2(a) past ω.

**62.THM4 [general; paper].** *([REV] ✓L in 71.THM4.)* Under global NoNature, if every profile is realised, then IA holds at
every moment.
*Proof:*
- Suppose IA fails at m for a selection k. Prescribe k at m, and below m the one cell containing H_m.
- A realising history h that misses m meets a history through m in a common part with a maximum m′,
  since by THM1 a limit split would contradict global NoNature.
- Below m′, the two are undivided, so **by NC** they share all cells. So the separation global
  NoNature requires is at m′ itself, and it puts h outside σ. *(Referee's repair: this step rests on
  NC, not THM1.)*
- So h passes through m and lies in ⋂k = ∅, a contradiction.

Global NoNature implies local NoNature and no limit splits. The converse needs moments to have
immediate successors, e.g. well-ordered histories. In dense time local NoNature can be vacuous
(64.REV4). So THM4 says: **for well-ordered histories without limit splits, 32.THM2 survives.**

**62.COR1.** For well-ordered histories with global NoNature: every profile realised ⇔ every profile
robustly realised ⇔ IA at every moment. This is the exact analogue of 32.THM2 / 38.THM1. The **only**
new obstacle limits bring is the limit split, and that is precisely uncontrolled branching.

**62.CEX2 (busy chooser) [model; core ✓L].**
- *Construction:*
  - moments at times in [0, 1], with a **root at 0** (the referee's repair: without it, 14.DEF1's
    common root fails);
  - at time tₙ = 2^{-(n+1)} one agent chooses xₙ;
  - histories ↔ sequences x ∈ 2^ℕ;
  - NC forces the cells at choice points; IA holds trivially, with one agent.
- *The strategy:* "xₙ = yes iff every earlier choice (every m > n) was no".
- *Result:* no history realises it (`busy_chooser`: ¬∃x, ∀n, xₙ ↔ ∀m > n, ¬xₘ). ✓L for the
  combinatorial core; the tree's conformity to 14.DEF1 is checked on paper.
- Histories here are not well-ordered, so THM3's hypothesis is needed. No conflict with 50, which
  covers ω-histories.

## 3. Status

- **32.OPEN3 answered.** Limit moments produce uncontrollable branching **exactly when limit splits
  exist** (THM1–2). Then realisation can hold while IA fails (CEX1). Without them, and with
  well-ordered histories, nothing changes (COR1).
- **14.OPEN1:** now answered for all well-ordered histories (THM3). The failure for non-well-ordered
  ones is shown by CEX2.
- **Literature:**
  - REF✓ (Xu's manuscript) for the standard definitions of tree, NC and IA.
  - Belnap–Perloff–Xu, *Facing the Future*, Ch. 9 on "busy choosers": REF? (seen through a secondary
    source only).
  - Whether *Facing the Future* has a postulate excluding limit splits: REF?.

**62.OPEN1.** *([REV] answered under global NoNature in 71.THM5; open without it, 71.OPEN1.)* Which non-well-ordered trees satisfy "IA everywhere ⇒ every profile realised"? Is "no
busy choosers" (every chain of choice points has a minimum after any moment) sufficient? (CONJ.)

**62.OPEN2.** *([REV] done in 71.)* Formalise maximal chains in Lean (32.OPEN1) so that CEX1 and THM3 can be machine-checked.
