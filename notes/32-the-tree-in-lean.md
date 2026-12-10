# 32 — The branching tree in Lean

*Stage 32. Date: 2026-12-10.*

## Plain-language summary

Stage 31 named the largest gap in the machine checking: nothing that depends on time or branching was
checked. Every checked result used only wills, knowledge and evaluations. This stage formalises the
tree of stage 14 (`lean/Agree/Tree.lean`, 18 theorems) and checks what the stage 14–15 results claim.

What was found:

1. **One counterexample in stage 14 was wrong.** 14.CEX1 claimed that independence of agents can fail
   at some moment while every combination of plans is still possible. Its own model refutes the
   claim: plans that lead into the failing moment and pick mismatched choices there cannot be carried
   out. *Example:* two singers can each choose a key at the start; if one choice leads to a room
   where their keys are forced to match, the plan "go to that room and sing in different keys" is
   impossible.

2. **The exact condition was found, and it turns on nature.** "Every combination of plans can be
   carried out" holds exactly when every combination of choices at a moment has *some* continuation
   from which the same is true again. When every branching is someone's choice, this is the same as
   independence at every moment. So the converse that 14.CEX1 tried to refute is in fact **true**.
   When there is branching that no agent controls ("nature"), it can fail: nature can keep every plan
   possible by steering away from the moments where independence fails.
   *Example:* if the weather decides whether the singers enter the forcing room, every plan is
   possible, because good weather keeps them out. But the agents cannot count on the weather.

3. **Two theorems needed a non-empty case**, as earlier ones did (24.REV4, 27):
   - 14.THM5 ("no one can guarantee what another can prevent") needs at least one history through
     the moment;
   - 15.THM1 needs each agent to have at least one plan.

   Both conditions always hold in stage 14's trees, so these are boundaries of the representation,
   not errors in the notes.

4. **Group agency exceeds its members**, now checked on the smallest model. Two independent agents
   can together guarantee "both chose yes", and neither can alone.

5. **The safety net had a hole.** The script that certifies "no sorry, standard axioms only" paired
   results with theorem names by position, and skipped theorems inside nested namespaces. With the
   new file it reported "79 theorems; 0 with sorry" while it had checked only 63. The earlier reports
   were correct, because every theorem then sat in one namespace. The script now matches results by
   full name and fails on any missing theorem.

---

## 1. What was formalised, and how

**32.DEF1 (one moment).** H is the set of histories through a moment. For each agent i, a choice map
chᵢ : H → Cᵢ sends a history to the cell containing it. A partition of H is the kernel of such a map,
so this loses nothing. IA is **surjectivity** of h ↦ (chᵢ h)ᵢ.

**32.DEF2 (discrete trees with finite histories).** An inductive type `DTree`:
- a node lists its immediate successors S;
- each agent's cells are given by a map cᵢ : S → Cᵢ;
- each successor has a subtree.

A history is a successor followed by a history of its subtree. A strategy (14.DEF5) picks a cell at
every node, including nodes the strategy itself never reaches. A history *realises* a profile of
strategies if it lies in every prescribed cell along its path.

**32.ASM1 (scope of the representation).** `DTree` captures exactly the trees of 14.DEF1 that are
discrete and in which every history is finite. Branching may be infinite, and height unbounded; the
inductive type only forbids infinite paths.
- The correspondence with 14.DEF1's order-theoretic trees (moments, maximal chains) is **argued, not
  proved**. Undivided at m means passing through the same immediate successor, which needs
  discreteness.
- Continuous or dense time and infinite histories are not covered (14.OPEN1, §5).

**NC by construction.** In `DTree` choices are attached to immediate successors, so NC (14.DEF2) holds
automatically.

**32.THM0 (`nc_iff_factors`) [general].** At one moment, with next : H → S sending a history to its
immediate successor, NC holds **iff** every choice map factors through next. This uses 01.THM1
(`factorisation`) and needs every agent to have at least one cell. *So attaching choices to
successors is no restriction in discrete trees.* ✓L

## 2. Results checked

| Informal | Lean | Outcome |
|---|---|---|
| 14.THM1 (IA ⇔ product at a moment) | `ia_iff` | confirmed. Close to the definition |
| 14.DEF2 NC in discrete trees | `nc_iff_factors` | confirmed (32.THM0) |
| 14.THM4 (but-for source defined under IA) | `butFor_defined` | confirmed |
| 14.THM4, second half | `butFor_undefined_without_ia` | confirmed on the smallest model |
| 14.THM5 (no guarantee against a preventer) | `no_guarantee_against` | confirmed, **with at least one history** (32.REV2) |
| 14.THM6 (group agency) | `group_ia`, `group_exceeds_members` | confirmed; superadditivity exhibited (32.THM3) |
| 15.THM1 (necessary co-determination) | `necessary_codetermination` | confirmed, **with non-empty strategy sets** (32.REV2) |
| 15.THM2 (necessary agreement = non-interference) | `necessary_iff_noninterfering` | confirmed. **A restatement of surjectivity** (31 §5 table) |
| 14.THM2 (IA everywhere ⇒ all profiles realisable) | `allRealisable_of_iaAll` | confirmed, for all `DTree`s |
| 14.CEX1 (the converse fails) | `viable_iff_iaAll_of_noNature`, `natureRescue_viable_not_iaAll` | **model wrong; claim true only with nature** (32.REV1) |

## 3. The converse of 14.THM2

**32.DEF3 (viable).** A leaf is viable. A node is viable if for every selection k of one cell per
agent there is a successor s with cᵢ(s) = kᵢ for all i, whose subtree is viable.

**32.THM1 (`viable_iff_allRealisable`) [general, discrete trees with finite histories].** In a tree
where every agent has at least one cell at every node, **every profile of strategies is realised by
some history iff the tree is viable.**
*Proof.* (⇐) Induction: at a node, take k as the profile's first cells, a successor s given by
viability, and a realising history in the subtree (induction hypothesis).
(⇒) Suppose some k has no successor s in its fibre with a viable subtree. By the induction
hypothesis, each such subtree has a profile that no history realises. Choose one for each s in
the fibre, and anything elsewhere (strategies exist because cells exist). Combined with k at the
root, this profile is realised by no history. ∎ ✓L (uses choice, to pick the failing profiles)

Viability is local, in the sense that it quantifies over selections of cells at one node, not over
strategies. That is why it counts as a characterisation and not a restatement.

**32.THM2 (`viable_iff_iaAll_of_noNature`) [general].** If at every node distinct successors are
separated by some agent's cells (no branching by nature), then **viable ⇔ IA at every node.** So,
without nature, every profile is realisable **iff** IA holds at every node: the converse of 14.THM2
holds.
*Proof.* (⇐) is 14.THM2. (⇒) At a node, viability gives surjectivity. For any successor s, apply
viability to s's own cells: the successor found has the same cells, so by injectivity it is s itself.
Hence s's subtree is viable, and IA holds there by induction. ∎ ✓L (constructive)

**32.CEX1 (`natureRescue`) [model].** Two agents each choose a bit at the root; nature adds a third
bit. If nature says *yes*, the history enters a moment where the agents' cells are perfectly
correlated (IA fails). The tree is viable, so every profile is realised, and IA fails at a moment.
Nature rescues every profile by taking the other branch. ✓L

**32.REV1 (of 14.CEX1).** 14.CEX1 is **withdrawn as a model**.
- **Its model:** the agent's choice at m₀ leads to m₁ or m₂, and IA fails at m₂ between that agent's
  later cells and a second agent's. A profile that chooses m₂ and then mismatched cells at m₂ is
  realised by no history. Its own last sentence ("profiles choosing m₂ meet the failure") says so,
  and contradicts its claim.
- **Its claim:** "the converse fails across time" is **true only when there is branching by
  nature** (32.CEX1), and **false without it** (32.THM2).
- **What survives of 14's conclusion:** "the precise equivalence is THM1, at each moment" holds as
  written. Its stated reason, the counterexample, is replaced by 32.THM1–2.

**32.ARG1 (what the nature case means).** "Every profile is realised by *some* history" quantifies
existentially over nature. When nature rescues a profile, the plan is **logically** possible but not
**agentively** possible in the sense of 30.DEF1: the agents cannot bring it about, because it succeeds
only if nature cooperates.
- If nature is counted as one more agent whose strategy is part of the profile (as 14.DEF2 allows),
  NoNature holds, and IA at every node is necessary again.
- So 14.THM2's two sides correspond to two of the five possibilities of 30:
  - IA at every moment matches **alternative action**;
  - "some history realises every profile" matches **logical possibility of the combination**.

  They coincide exactly when nothing branches outside the agents' choices.

> **[REV] 36.REV1.** The nature case is 30's row "alternative outcome without alternative action"; IA
> at every node is alternative action (agentive, 23.DEF4).

**Bearing on earlier stages.** 14.THM2 is used only in 15 (15.THM1's product assumption, and 15 §4's
restatement of 02.THM2–3), and only in the direction now machine-checked. 14.CEX1 is not used by
any later result (searched: notes 15–31). No later result changes.

## 4. Boundaries and smaller results

**32.REV2 (non-empty cases).**
- **14.THM5** (`no_guarantee_against`) needs at least one history through the moment. With none,
  every cell vacuously guarantees everything (`guarantee_vacuous_without_histories`).
- **15.THM1** (`necessary_codetermination`) needs both strategy sets non-empty. If one agent has no
  strategies, every profile is co-determined vacuously while the other's strategies may have different
  kernels (`necessary_codetermination_needs_nonempty`).

In 14.DEF1's trees every moment lies on some history (a maximal chain through it exists, by Zorn's
lemma: **[REF?]** for the standard statement; this is the usual Hausdorff maximality argument). Cells
partition non-empty sets and are themselves non-empty, so strategies exist. Both conditions therefore
hold in the intended structures. They are **artefacts of the representation**, in the same class as
24.REV4, and are recorded so that the theorems are not cited outside their range.

**32.THM3 (`group_exceeds_members`) [model].** Two independent agents, each choosing a bit. Let φ be
"both chose 1". Neither agent has a cell inside φ, but the pair's joint cell (1, 1) lies inside φ.
This is the smallest instance of 14.THM6: **group agency is not the sum of individual agency.** It
is the act-level counterpart of 27.THM4 (distributed knowledge exceeds every member's).

## 5. What is still not formalised

- **14.DEF1 itself** (an order with no backward branching, histories as maximal chains), and its
  equivalence with `DTree` in the discrete, finite-history case (32.ASM1).
- **Infinite histories (14.OPEN1).** *Sketch, not a proof:* in a discrete tree of height ω, viability
  should become a **greatest** fixed point. A realising history would then be built step by step, by
  dependent choice. Limit moments add a branching that NC hands to nature, so the nature case
  (32.ARG1) becomes unavoidable. 14.OPEN1 stays open, sharpened by this.
- Act types (14.DEF4), attitudes on moments (14.DEF6), commitment as a set of strategies (14.DEF9),
  instants (15 §4), restoration (15.THM3–4).
- dstit as a defined operator (only guarantees are defined; dstit adds "not already settled", which
  no checked theorem uses).

## 6. Audit of this stage (31's checklist)

- **Restated theorems.** `ia_iff` and `necessary_iff_noninterfering` are near-restatements of the
  definition of IA. They are kept because 14.THM1 and 15.THM2 are cited as results; the 31 §5 table
  gains 15.THM2.
- **Vacuity.** The two non-empty boundaries (32.REV2) were found by asking what happens with no
  histories or no strategies. Both are vacuous cases, now excluded explicitly.
- **Hidden assumptions.** Discreteness (32.ASM1) was implicit in 14.THM2 ("immediate successors").
  It is now an explicit assumption.
- **Failed attempt (kept as history).** 14.CEX1, a counterexample whose model did not support its
  claim. It was written to show a converse fails, and the converse in fact holds in the case the model
  described.
- **Tooling failure (kept as history).** `axiom_report.py` paired results with names by position and
  missed nested namespaces, so its "0 with sorry" covered only 63 of 79 theorems. It was fixed to
  qualify names, match results by name, and fail on any missing result or Lean error. Rerun: 79
  theorems, all found, 0 with sorry or non-standard axioms, 0 errors.

## 7. Revisions

- **32.REV1**: 14.CEX1 withdrawn as a model; the converse of 14.THM2 holds without nature
  (32.THM2) and fails with it (32.CEX1).
- **32.REV2**: 14.THM5 and 15.THM1 restricted to non-empty cases. These are representation artefacts.
- **32.REV3 (of 31 §5)**: 15.THM2 is added to the restated-theorems table.
- **32.REV4 (of the tooling)**: the axiom report now matches by name.

## 8. Open questions

- **32.OPEN1** Formalise 14.DEF1 and prove that `DTree` is equivalent to its discrete, finite-history
  trees.
- *(Answered in 38.THM1.)* **32.OPEN2** Is there a **robust** realisability, one that holds whatever nature does, and does IA
  at every node characterise it exactly when nature is present? (Conjecture: yes, if robust means
  that every history that follows the profile's cells stays inside them. Not checked.)
- **32.OPEN3** *([REV] answered in 62, on paper and refereed: limit moments produce uncontrolled branching exactly
when limit splits exist; calling that branching "nature" extends 32's definition)* With limit moments (14.OPEN1), does NC force the nature case, and so separate
  alternative action from logical possibility even in trees with no explicit nature?
