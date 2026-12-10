# 14 — The branching structure: definitions and reductions

*Stage 14. Date: 2026-12-10.*

## Plain-language summary

Stage 08 conjectured that six different "spaces of possibility" used so far are really one picture:
a **tree of possible histories** in which each agent's choices are marked. Every result since then has
leaned on that conjecture without checking it. This stage states the picture precisely and checks the
reductions one by one.

What the picture is. Think of time as a tree growing upward. Each point is a **moment**. A **history**
is one complete path through the tree. At each moment, each agent has some **choices**: each choice
is a bundle of the histories that remain open if the agent picks it. Agents choose at the same moment;
nature may also branch.

What was found:

1. **All six reduce, with one honest addition.** The tree, plus agents' choices, plus labels for
   *what kind* of act each choice is, plus each agent's will and knowledge at each moment, recovers
   every earlier notion. The labels are the addition. Without them, "the same act at two different
   moments" cannot be said.

2. **Stage 01's assumption that every response is fixed is removed.** Stage 01's world is the special
   case where every agent's plan has already been chosen. Stage 02's "space of possible responses" is
   the set of plans that could be carried out together.

3. **"Independence of agents" now has an exact meaning, and an exact role.** It says: whatever each
   agent chooses at a moment, the combination is possible. *At one moment*, this is exactly stage 02's
   "independent possibilities". Across time, it guarantees that any combination of plans can be carried
   out together (in trees of finite height). It is what makes "had she chosen otherwise, with everyone
   else as they were" always meaningful, which is why the counterfactual sense of "source" needed it.

4. **Linked possibility (stage 02's β) is the failure of independence**, and can be represented in
   the same tree. So the old fork between "independent" and "linked" foundations is a switch inside one
   framework, not two frameworks.

5. **A question from stage 11 is answered.** Can someone be committed to an outcome that depends on
   another person's free choice? Not as a *guarantee*: no single agent can guarantee what depends on
   another (a theorem). Yes as a commitment to a **plan**: doing one's part, and stepping in to help
   where one can. *Example:* I cannot promise that we will finish the duet; I can promise to sing my
   part and to cover for you if you falter.

---

## 1. The structure

References: Belnap, Perloff & Xu, *Facing the Future* (2001) **[REF✓]** (08); the two conditions below as
stated in secondary sources (Wikipedia "STIT logic"; Springer chapters on stit; Xu, "socsit" notes)
**[REF✓]**. Horty, *Agency and Deontic Logic* (2001) **[REF✓]** (08) for strategies and group agency
(content stated here from memory of the standard framework: **[REF?]** for exact formulations).

**14.DEF1 (tree of moments).** A non-empty set Mom of *moments* with a strict partial order < ("earlier
than") such that:
- (no backward branching) for each m, the moments earlier than m form a chain;
- (common root) any two moments have a common earlier-or-equal moment.

A **history** is a maximal chain. Hₘ is the set of histories through m.

Two histories h, h′ ∈ Hₘ are **undivided at m** if they share some moment later than m.

**14.DEF2 (agents and choice).** A finite set N of agents. For each i and m, **Choiceᵢᵐ** is a
partition of Hₘ into *choice cells*. Choiceᵢᵐ(h) is the cell containing h. Condition:
- **(NC) No choice between undivided histories:** if h, h′ are undivided at m, then for every i,
  Choiceᵢᵐ(h) = Choiceᵢᵐ(h′).

Branching that no agent controls is *nature*. It may be treated as one more agent or left implicit.

**14.DEF3 (independence of agents, IA).** At moment m: for every selection of one cell Kᵢ ∈ Choiceᵢᵐ per
agent, ⋂ᵢ Kᵢ ≠ ∅.

**14.DEF4 (act types).** For each agent i, a set Sᵢ of *act types* and a labelling τᵢ assigning a type
to each of i's cells (at every moment). Two cells at different moments "are the same act" iff they
have the same type. *This is not in bare stit; it corresponds to action types (Horty & Pacuit, "Action
types in stit semantics", Review of Symbolic Logic 10 (2017) **[REF✓]** for existence and aim).*

**14.DEF5 (strategy; realisation).** A *strategy* for i on a set M₀ of moments assigns to each m ∈ M₀
a cell σᵢ(m) ∈ Choiceᵢᵐ. A profile (σᵢ)ᵢ is *realised* by history h if h ∈ σᵢ(m) for every i and every
m ∈ M₀ on h.

**14.DEF6 (attitudes on moments).** For each agent i and moment m:
- a **will** Willᵢ(m) ⊆ X, for a fixed outcome space X (outcomes are sets of histories, or act-type
  profiles, depending on the matter);
- optionally an **evaluation** uᵢ,ₘ (F-E vs F-W, 08 §11 unchanged);
- an **indistinguishability** relation ~ᵢ on moments (what i cannot tell apart). Under the usual
  *uniformity* condition, i has the same available act types at moments it cannot tell apart (Horty &
  Pacuit's uniformity condition **[REF✓]** for its existence; exact form **[REF?]**).

DEF1–DEF3 are P1–P2 of 08 §12; DEF6 contains P3–P4; DEF4 is **new** (§2, row 1).

---

## 2. The six reductions (08.ARG1, 08.OPEN1)

| Earlier notion | Reduction | Status |
|---|---|---|
| **Ω, scenarios** (01) and **response functions** sᵢ : Ω → Sᵢ | Ω := a set M₀ of moments; sᵢ := τᵢ ∘ σᵢ for a strategy σᵢ. 01's determinism (H1) = one fixed strategy per agent | **holds, given act types (DEF4)**. Without τᵢ, cells at different moments cannot be compared, so kernels are undefined |
| **W, worlds**, and readings ⟦x⟧ (01) | W := histories (or moment–history pairs); ⟦x⟧ := the set of histories on which x's content holds | **holds**. The readings are P5 (semantics), unchanged |
| **P, joint possibility space** (02) | P := the set of realisable strategy profiles, mapped through the τᵢ | **holds**; product structure analysed in THM1–2 |
| **Next / Cap** (05–06) | Capᵢ(m) := {Willᵢ(m′) : m′ an immediate successor of m}; Nextᵢ(m) := those reachable by histories inside i's committed cells (§4) | **holds, given will labels on moments** (DEF6) and discrete time |
| **𝓛ₜ, wills an agent considers possible** (05) | 𝓛ᵢ(m) := {Willⱼ(m′) : m′ ~ᵢ m} | **holds, given ~ᵢ** (P3) |
| **Capability** ("can bring about φ") | i can see to φ at m iff some cell of i at m is contained in ‖φ‖ (the histories where φ holds) | **holds**: standard stit "can" |

**14.ARG1 (verdict on 08.ARG1).** The conjecture is **confirmed with one amendment**. The six notions
reduce to the tree, choices, attitudes and knowledge, **plus act types**. Act types are a genuine
addition to P1–P3 but not a new kind of primitive: they are a labelling, needed for any statement of
the form "the same act at different moments". Without them, 01's kernels and 02's "same response" are
not expressible. **08 §12 is amended: P2 includes act types.**

---

## 3. Independence of agents: exact content

**14.THM1 (IA at a moment = 02's independence at that moment) [general].** At a moment m, the map
h ↦ (Choiceᵢᵐ(h))ᵢ from Hₘ to ∏ᵢ Choiceᵢᵐ is onto **iff** IA holds at m. So the set of jointly realisable
cell-profiles at m is a product (02.DEF2) iff IA holds at m.
*Proof:* onto means every profile of cells is hit by some history, i.e. every selection has non-empty
intersection. ∎

**14.THM2 (IA everywhere ⇒ all strategy combinations realisable) [general, discrete finite-height
trees].** Suppose every non-maximal moment has immediate successors, every history is finite, and IA
holds at every moment. Then every profile of strategies (on all moments) is realised by some history.
So the realisable profiles form a product of the individual strategy sets.
*Proof.* Start at the root m₀. By IA, ⋂ᵢ σᵢ(m₀) contains some history; let m₁ be its immediate successor
of m₀. By NC, every history through m₁ lies in σᵢ(m₀) for every i (they are undivided at m₀). Repeat at
m₁, m₂, … . The chain ends at a maximal moment after finitely many steps; the history through it lies
in σᵢ(mₖ) for every i and k. ∎

**14.CEX1 (the converse fails across time).** IA may fail at a moment that every strategy profile can
avoid. Then all profiles are still realisable, though IA fails somewhere.
*Model:* root m₀ with one agent choice leading to m₁ or m₂; at m₂ a second agent's cells are
correlated with the first's (IA fails at m₂). Strategies choosing m₁ at m₀ are realised regardless.
Profiles choosing m₂ meet the failure. So the precise equivalence is THM1, at each moment.

> **[REV] 32.REV1.** This model does not support its claim: a profile choosing m₂ and mismatched
> cells there is realised by no history, as its last sentence concedes. Machine-checked in 32: without
> branching by nature the converse of THM2 **holds** (32.THM2); with nature it fails (32.CEX1). The
> exact condition is viability (32.THM1). THM2 itself is confirmed (`allRealisable_of_iaAll`).

**14.THM3 (linked possibility is failure of IA) [general].** 02's option β (necessary sameness with
alternatives) at a moment m is representable in the tree iff IA fails at m.
*Proof.* By 02.THM2–3, necessary sameness with alternatives forces a non-product possibility space.
By THM1, at m that is exactly failure of IA. Conversely, a failure of IA gives a non-product space at
m, in which necessary sameness can be imposed by choosing the labels τᵢ to match on the realisable
profiles. ∎

**14.REV1 (of 08 §11 fork "Possibility", and 08.OPEN2).** The fork F-γ / F-β is not a choice between two
frameworks. It is a **condition (IA) that may hold at some moments and fail at others** within one
tree. Combined with 12.REV2 (acts independent, wills linked), there are now three distinct places
where "linkage" can live:
- in the choice structure (failure of IA);
- in the will labels (shared will, 12);
- in neither (full independence).

**What IA does not mean.** IA does not say agents' *choices* are uncorrelated in fact. It says every
combination is *possible*. Agents may reliably coordinate (by convention, deference, shared will) while
IA holds; what IA rules out is coordination by **impossibility** of mismatch.

---

## 4. Source and commitment in the tree

**14.DEF7 (execution; standard deliberative stit).** i *sees to it that* φ at (m, h) if
Choiceᵢᵐ(h) ⊆ ‖φ‖ and Hₘ ⊄ ‖φ‖ (φ is guaranteed by i's choice and was not already settled).

**14.DEF8 (but-for source).** i is a *but-for source* of φ at (m, h) if φ holds on h and some other cell
K of i at m has K ∩ ⋂_{j≠i} Choiceⱼᵐ(h) containing a history where φ fails.

**14.THM4 (but-for source is always defined under IA) [general].** If IA holds at m, then for every
alternative cell K of i, the set K ∩ ⋂_{j≠i} Choiceⱼᵐ(h) is non-empty: "had i chosen K, with every other
agent choosing as it did" always picks out possible histories. If IA fails at m, there can be an
alternative K for which this set is empty, and the counterfactual is undefined.
*Proof:* the first is IA applied to the selection (K, Choiceⱼᵐ(h))_{j≠i}. For the second, take a
failing selection. ∎

This is 04.THM2 in the tree, and makes precise 08 §5.2's claim that execution and origin are derivable
**only** given independence. Origin across time ("the general's order") is but-for source at an
earlier moment.

**14.DEF9 (commitment, 08 §5.3, in the tree).** i's commitment at m is a set Kᵢ of i's strategies from m
onward. i is *faithful* on h if h is consistent with some strategy in Kᵢ. Nextᵢ (§2) is computed within
Kᵢ. This removes the remaining informality of 08.REV3.

**14.THM5 (no one can guarantee what depends on another) [general, IA].** Suppose at m some cell Kⱼ of
another agent j satisfies Kⱼ ∩ ‖φ‖ = ∅ (j can prevent φ). Then **no** cell of i is contained in ‖φ‖:
i cannot guarantee φ.
*Proof:* by IA, every cell of i meets Kⱼ (with the other agents' cells chosen arbitrarily), and that
intersection lies outside ‖φ‖. ∎

> **[REV] 32.REV2.** Needs at least one history through m (true in 14.DEF1's trees). Machine-checked
> as `no_guarantee_against`.

**14.THM6 (group agency) [general].** Under IA, a group G ⊆ N has as choice cells the non-empty
intersections ⋂_{i∈G} Kᵢ. G can guarantee φ at m iff some combination of its members' cells lies in
‖φ‖ ∩ Hₘ.
*Proof:* by IA these intersections partition Hₘ. ∎

**14.ARG2 (answer to 11.OPEN1).** "Commitment to the joint outcome" (11.DEF1 K3c) **cannot** coherently
mean that i guarantees x, when x depends on others (THM5). It can coherently mean:
- (K3c′) i is committed to a strategy that is **i's component of a group strategy guaranteeing x**
  (THM6), **including** contingent enabling acts where a co-participant falters and i can compensate.

On this reading 11.THM2 (outcome-commitment yields role-support) holds by construction: the enabling
acts are part of the committed strategy. And it marks exactly when it fails: when no group strategy
including i's possible acts can compensate for j's faltering.

**14.REV2 (of 11.DEF1 K3c and 11.THM2).** K3c is restated as K3c′. 11.THM2's proviso "within i's capability
and scope" is now precise: it holds iff the faltering is compensable by some strategy of i within the
group strategy (THM6).

---

## 5. What the tree does **not** supply

Recorded so that reductions are not over-claimed:
- **Wills and evaluations** (P4) are labels on moments, not derived from the tree.
- **Semantics** of statements (P5) for agreement-*that*.
- **Act types** (DEF4): a labelling.
- **Persistence** of agents across moments (P6): the tree indexes agents by i ∈ N at every moment,
  which is 01.ASM1 (identity by index) again. Whether that can be replaced by continuity is still
  08.OPEN7.
- **Shared wills** (12): a label W on moments for a group, with participation maps. Nothing in the
  tree forces or forbids it.

## 6. Revisions

- **14.REV1**: 08 §11 possibility fork becomes a condition (IA) within one framework.
- **14.REV2**: 11.DEF1 K3c restated as commitment to one's component of a group strategy.
- **14.REV3 (of 08 §12 P2)**: act types added to P2.
- **14.REV4 (of 08.OPEN1)**: answered: the six reductions hold, with act types (§2).

## 7. Open questions

- *(Answered for ω-histories in 50.THM2; for well-ordered histories in 62.THM3, on paper, refereed;
  fails with limit splits (62.CEX1) and for busy choosers (62.CEX2).)* **14.OPEN1** *(Sharpened in 32 §5 and 32.OPEN3.)* THM2 assumes finite height and discrete time. For infinite histories, does dependent
  choice suffice, or can realisability fail at the limit?
- **14.OPEN2** *([REV] answered in 87: not foundational for agreement; type-sameness needs a fixed
  cross-agent identification.)* Act types: must they be shared between agents (so that "the same act by two agents" makes
  sense, needed for 01's sameness), or only within each agent?
- **14.OPEN3** *([REV] 81.)* Can persistence (P6) be given in the tree without identity by index, e.g. by continuity
  of attitude labels along histories?
