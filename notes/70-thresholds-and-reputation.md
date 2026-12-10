# 70 — Threshold networks of covenants, and reputation (66.OPEN1, 63.OPEN2)

*Stage 70. Date: 2026-12-10. Structural mathematics on the normative side, as the user asked after
66. Work by an independent research agent; I scrutinised it, added a missing witness (2 of 3), and
reconciled it with 60, 63 and 66. Lean: `Threshold.lean`, `Reputation.lean` (layer 2, optional
extensions).*

## Plain-language summary

**Threshold networks.** Stage 66 handled promises of the form "I'm bound if **all** of them keep
theirs". Now allow "I'm bound if **at least k** of them keep theirs":
- k = 1 is "if any of them keeps";
- k = all is stage 66.

Each party still acts exactly as bound.

1. **Everyone keeping is consistent** exactly when nobody needs more supporters than they have
   (70.THM1). A person who needs 3 of 2 is never bound, and that failure can spread.
2. **The forced performers** are those in no **collapsible group**: a group of conditional members
   who, if all of them fail, are each released even though everyone outside keeps (70.THM2). This is
   the right generalisation of 66's "self-supporting group".
3. **The most that can be kept** is the union of all **sustaining groups**: groups whose members each
   have enough supporters inside the group (70.THM3).
4. **"If any keeps" vs "if all keep".**
   - With "if any", you are forced to keep if **one** chain of dependence leads to an unconditional
     member (70.THM5).
   - With "if all", **every** chain must. *[REV 74.REV11: argued, and only for parties with non-empty
     conditions; a conditional party with no dependencies is forced vacuously.]*
5. **The two classical processes are the two ends of one map.**
   - Least consistent state: start from the unconditional members and add whoever is now bound. This
     is the cascade of threshold models (bootstrap percolation).
   - Greatest consistent state: start from everyone and strip whoever is not supported. When
     dependence is mutual and there is no unconditional member, this is the **k-core** of graph
     theory.

**Reputation.** Suppose there is no obligation at all, only self-interest. Party i gains g once by
breaching, and party j stops relying on i after a breach.
- Keeping is in i's interest exactly when the gain is no more than the discounted value of j's
  continued reliance: **g ≤ δ·r/(1−δ)** (70.THM6).
- **A tension with stage 63.** The more brittle j's trust (one breach ends it), the stronger the
  deterrent. Trust that forgives quickly (63's tolerant kind) is more resilient but deters less
  (70.THM7). *[REV 74.REV10: the link to 63 is argued. Reputation.lean does not formalise j's rule;
  the grim payoff is stipulated (mechanical j), and THM7's Lean is an identity plus monotonicity.]*
- Reputation cannot hold the **last** round (70.THM8), and it cannot enforce what j cannot observe
  (70.THM9).
- **Trustworthy without entitlement:** a shop that keeps quality for repeat custom, with no promise,
  is trustworthy in 60's sense. Under T_S, its customers are not **entitled** to rely on it (60.DEF1).
- **Entitlement without trustworthiness:** a promise can entitle j while reputation fails to make i
  keep it.

---

## 1. Threshold networks (66.OPEN1)

**70.DEF1.** Parties V (any set, infinite allowed). Each v has:
- a **finite** dependency set pred(v);
- a threshold k_v ∈ ℕ;
- a flag uncond(v).

Derived notions:
- **Step:** T(X) = {v : uncond v ∨ k_v ≤ |pred v ∩ X|}. T is monotone, so least and greatest fixed
  points exist (Knaster–Tarski).
- A **consistent state** is a fixed point of T.
- **Collapsible group S:** non-empty, all conditional, each v ∈ S with |pred v ∖ S| < k_v.
- **Sustaining group C:** each v ∈ C is unconditional or has |pred v ∩ C| ≥ k_v.

**Free:** pred, k, uncond. **Derived:** everything else. **Behavioural assumption:** each acts
exactly as bound.

**70.THM1 (`univ_consistent_iff`) [general].** "Everyone performs" is consistent iff every
conditional v has k_v ≤ |pred v|. ✓L

**70.THM2 (`mem_lfp_iff`) [general].** v is in the least consistent state iff v lies in no
collapsible group. ✓L

**70.THM3 (`mem_gfp_iff`) [general].** v is in the greatest consistent state iff v lies in some
sustaining group. ✓L

**70.THM4 (`unique_iff`, `determinate_iff`) [general].**
- There is exactly one consistent state iff no party lies both in a sustaining group and in a
  collapsible group.
- If every conditional v has k_v ≤ |pred v|: "everyone" is the only consistent state iff no
  collapsible group exists. This generalises 66.THM1. ✓L
*Weight.* THM2–4 are general facts about monotone maps on subsets. The threshold content lies in the
**local counting** definitions of collapsible and sustaining groups.

**70.THM5 (`conj_step`, `conj_collapsible`, `disj_collapsible`, `disj_lfp`) [general].** ✓L
- **Conjunctive** (k_v = |pred v|): T is 66's `bindStep`, and collapsible ⇔ 66's self-supporting.
- **Disjunctive** (k = 1):
  - collapsible ⇔ a non-empty, all-conditional group containing every dependency of its members;
  - the forced performers are exactly the parties linked by a **finite chain** of dependencies to an
    unconditional party.

**70.LEM1 (`lfp_eq_iUnion`) [general].** With finite dependency sets, the least state is reached by
iterating T from ∅ in ω steps (the cascade). ✓L
*Scope.* 66 allowed infinite dependency sets; there transfinite iteration may be needed. That is
argued only, with no counterexample built.

**70.CEX1 (witnesses, ✓L).**
- `two_of_two`: 0 unconditional; 1 depends on {0, 2} and 2 on {0, 1}; threshold 2. {0} and everyone
  are both consistent, and {1, 2} is collapsible.
- `two_of_three`: 0 unconditional; 1, 2, 3 each depend on the other three; threshold 2. The
  threshold is **strictly between** 1 and |pred|. "Only 0" and "everyone" are both consistent, and
  {1, 2, 3} is collapsible.
- `one_of_two_unique`: same graph as `two_of_two`, threshold 1. Only "everyone" is consistent.
- `triangle`: mutual triangle, k = 2, no unconditional party. "No one" and "everyone" are both
  consistent (the triangle is its own 2-core).
- `path_only_empty`: path 0–1–2, k = 2. Only "no one" is consistent: the ends need more than they
  have, and their failure cascades.

**70.ARG1 (literature).**
- For mutual dependence, uniform k and no unconditional parties, a sustaining group is a vertex set
  in which everyone has ≥ k neighbours inside it. So the greatest fixed point is the union of
  k-cores. Wikipedia "Degeneracy (graph theory)" defines the k-core (REF✓ agent-read, secondary; 74.REV12).
- Wikipedia "Bootstrap percolation" describes the pruning (k-core) form (REF✓, secondary).
- Wikipedia "Threshold model" gives thresholds as "the number or proportion of others who must make
  one decision before a given actor does so" (REF✓, secondary).
- Originals not read: Granovetter 1978, Chalupa–Leath–Reich 1979, Seidman 1983 (REF?).
- The identification "lfp = activation cascade, gfp = k-core pruning, as two extreme consistent
  states of one map" is ours, and argued.

## 2. Reputation (63.OPEN2)

**70.DEF2.** Two parties, rounds 0, 1, 2, …, discount 0 ≤ δ < 1.
- When relied on, i gets r for performing or r + g for breaching. When not relied on, i gets 0.
- **j's rule is fixed:** j relies while j expects performance, using 63's beliefs. j is not a
  strategic player; there is no equilibrium analysis.
- There is no obligation in the model.

**Free:** r, g, δ, j's rule. **Derived:** the payoffs of each plan and the deterrence condition.

**70.THM6 (`perform_minus_breach`, `self_enforcing_iff`) [general].** Grim case (63.COR1: only
"perfect" and "unreliable" kinds, so one breach ends reliance). ✓L
- Performing forever minus "first breach at round T" equals δ^T(δr/(1−δ) − g).
- So performing beats every breach plan iff **g ≤ δ·r/(1−δ)**.
- Witness: δ = 1/2, r = 1 deters g = 1 and not g = 2.

**70.THM7 (`window_gain`, `lost_mono`) [general; link argued].**
- If a breach costs m rounds of withdrawn reliance before j's confidence recovers, the breach is
  deterred iff g ≤ Σ_{s=1}^{m} δ^s r. The right side increases with m. ✓L (identity and
  monotonicity)
- The link from 63's odds to m is argued, not ✓L:
  - a near-perfect "reliable" kind makes m large (63.THM2);
  - a tolerant kind makes m finite (63.THM3).
- **The brittleness that makes trust fragile (63) is what deters breach.**
- *Caveat:* if j observes nothing while not relying, confidence never recovers and the case
  collapses to grim.

**70.THM8 (`endgame`) [general].** With a finite horizon, g > 0 and δ > 0, breaching in the last
round beats performing throughout. ✓L The full unravelling with a strategic j (the chain-store
paradox, Selten 1978) is not modelled. Selten via Wikipedia, REF✓ secondary; Kreps–Wilson and
Milgrom–Roberts 1982, REF?.

**70.THM9 (`unobserved`) [general, trivial].** If j cannot tell breach from performance, the breach
gains exactly g. Reputation enforces nothing unobserved. This composes with 60.THM2 and 60.THM3:
you can be released, and others can breach, without anyone knowing. ✓L

**70.ARG2 (60's distinctions).**
- **Trustworthy without entitlement:** i performs for reputation with no promise. Under T_S, j is
  not entitled and so not justified, though j's expectation is true.
- **Justified without trustworthy:** i promised (j entitled and justified), but reputation does not
  bind: δ·value < g, the last round, or an unobserved breach.
- **Not knowledge:** knowing i's incentives is evidence correlated with i's choice. Under 60.THM1's
  hypothesis, it is not knowledge of the choice.
- **Proposed refinement (70.DEF3, not yet adopted):**
  - **kept because bound:** performs in every history where obligated, whatever is observed;
  - **kept because watched:** performs only where the breach would be observed.

  These have the same performance on observed histories and differ on unobserved ones. 60's
  "trustworthy" (performance on the actual history) does not separate them.

**70.DOUBT1.** j's kinds in 63 are non-strategic. A strategic i who performs while watched pools with
the "perfect" kind and makes the record less informative. This is not modelled.

## 3. From two parties to many; local vs collective

**70.ARG3.**
- **Networks:**
  - collapsible and sustaining groups are **locally checkable**: each member's condition counts only
    its own dependencies;
  - their **existence** is global. In a ring (65.THM3), whether anyone is forced depends on an
    unconditional member at any distance;
  - so **no fixed radius of local inspection determines determinacy** (argued from 65, with no new
    Lean counterexample);
  - **two parties** give only all-or-nothing (65). Intermediate consistent states first appear at
    **three** (`two_of_two`'s {0}). *[REV 74.REV7: false as stated. With 0 unconditional and 1
    depending on itself, {0} and {0,1} are both consistent. The claim needs "no self-dependence and
    k_v ≤ |pred v|" and is then argued, not ✓L.]*
- **Reputation:**
  - if breaches are seen only by the injured party, pairwise conditions decide everything;
  - if they are seen by all n reliers, the condition becomes g ≤ δ·n·r/(1−δ) (`public_scales`, an
    instance of THM6). So **collective deterrence exceeds every pairwise condition: the local does
    not determine the collective** when observation is shared. *[REV 74.REV8: overstated. This is
    THM6 with r replaced by n·r: public observation **multiplies** the deterrent, computed from the
    pairwise data and n. It is not the hypergraph phenomenon of 28/41/61, and the "common pattern"
    below is [PHIL].]*
- **The common pattern:** in both topics, local data are certificates, and the collective property
  depends on how they connect. This is the hypergraph lesson of 28, 41 and 61 in the normative
  layer.

## 4. Open

- **70.OPEN1.** Infinite dependency sets with thresholds: the transfinite cascade, and a
  counterexample to ω-convergence.
- **70.OPEN2.** Strategic reliers and strategic performers together. What happens to 63's
  learning-vs-reconceiving distinction when j knows i is strategic?
- **70.OPEN3.** Adopt or reject 70.DEF3 (bound vs watched) as a refinement of 60's trustworthiness.
