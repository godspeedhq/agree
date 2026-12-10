# 71 — Maximal chains in Lean, and busy choosers characterised (62.OPEN1, 62.OPEN2)

*Stage 71. Date: 2026-12-10. Structural mathematics, as the user asked after 66. Work by an
independent research agent; I scrutinised the definitions against 14.DEF1–5 before admitting it.
Lean: `Chains.lean` (layer 1, derived).*

## Plain-language summary

Stage 62 asked when "each group of choosers can jointly do anything" (IA, independence of agents)
guarantees that **every plan for everyone is carried out by some history**. It answered this on
paper, for histories with no infinite descent. Two results are now machine-checked:

1. **62's main theorem**, in a stronger form. Any partial run that has obeyed the plan so far
   extends to a full history that carries out the plan (71.THM2). The proof needs no step-by-step
   transfinite construction: Zorn's lemma is enough.
2. **The exact condition, answering 62.OPEN1.** Suppose:
   - every split between histories is somebody's choice (global NoNature);
   - histories that have not yet parted offer the same options (NC).

   Then **every plan is carried out ⇔ IA holds at every moment and there is no busy chooser**
   (71.THM5).
   - A **busy chooser** is an infinite run of choice points crowding down toward a moment, with no
     first one.
   - Equivalently, no busy chooser means every descending chain of choice points has a least element
     (71.THM3).

Stage 62's limit-split example is now built in Lean too. Two "limit" moments sit above the same
infinite run. One gives independent choices and the other doesn't, and every plan is still carried
out (71.THM6).

**What remains open.** Without global NoNature, "no busy chooser" is not necessary. Nature can
offer an escape route around the busy region (71.CEX1). The exact condition then is open.

---

## 1. Definitions (✓L, any partial order)

**71.DEF1.**
- `NoBackBranch`: the moments below any moment form a chain.
- `CommonRoot`: any two moments have a common lower bound.
- `IsTree`: both of the above (14.DEF1).
- `IsHistory h`: h is a maximal chain.

**71.DEF2 (choice structure).** Agents ι, value types C i m, and ch i m h : C i m, the cell of agent
i at m containing history h. The cells are the fibres of ch i m.
- **Free:** the order, ι, C, ch.
- **Derived:** histories, cells, choice points, NC, IA, realisation.
- *Encoding caveat:* IA quantifies over all of C i m, so it also says that every value is a real
  cell (no "phantom" cells).

**71.DEF3.**
- `NC` (14.DEF2): histories through m that share a later moment have the same cells at m.
- `IA ch m` (14.DEF3): every selection of one cell per agent at m is met by a history through m.
- `Realises ch σ h` (14.DEF5, with plans at every moment): h's cells agree with σ at every moment of
  h.
- `ChoicePoint m`: some agent has two distinct cells at m.
- `NoBusy`: every non-empty final segment U of a history has an element below which U contains no
  choice point. This is vacuous for a U with a least element, so it constrains only final segments
  with no first moment.
- `GlobalNoNature`: any two distinct histories are separated by some agent at some common moment.
- `Good σ`: down-closed chains that have obeyed σ so far, i.e. partial runs.

## 2. Results (✓L)

**71.THM1 (`history_down`, `lem1` = 62.LEM1) [general].**
- Under NoBackBranch, histories are downward closed.
- In a non-empty tree in which every history is well-founded, there is a global least moment.

**71.THM2 (`realised_robust`, `thm3` = 62.THM3, strengthened) [general].**
- *Hyp:* NoBackBranch, NC, IA at every moment, NoBusy.
- *Concl:* every good partial run extends to a history realising σ.
- Well-ordered histories have no busy choosers (`noBusy_of_wo`). So 62.THM3 follows: every profile is
  realised, robustly. *Proof:* Zorn's lemma on good partial runs, extended across any gap by NoBusy.
- Common root is not used, so the theorem holds for forests.

**71.THM3 (`noBusy_iff`) [general, no hypotheses].** NoBusy ⇔ every non-empty chain of choice points
has a least element. So 62.OPEN1's qualifier "above any moment" is redundant.

**71.THM4 (`noBusy_of_realised`, `ia_of_realised` = 62.THM4) [general].**
- Under NoBackBranch, NC and GlobalNoNature: if every profile is realised, there is no busy chooser.
  - *Proof idea:* let σ pick a cell off h's at each choice point of a busy segment. A history
    realising σ cannot enter the segment, yet must be separated from h somewhere, and only outside
    the segment, where σ agrees with h.
- Under GlobalNoNature alone: if every profile is realised, IA holds everywhere. This proof is
  simpler than 62's and does not use NC.

**71.THM5 (`characterisation`, answers 62.OPEN1) [general].** Under NoBackBranch, NC and
GlobalNoNature: **every profile is realised ⇔ IA at every moment ∧ NoBusy.**

**71.THM6 (62.CEX1 built: `Mom`) [model].**
- Moments: r n for n ∈ ℕ; two limits la and lb above all of them; four endings above la; two endings
  above lb.
- Proved: `isTree`; well-founded (`wf`); six of the down-sets are histories (`Ha_hist`, `Hb_hist`);
  `two_limits`; `limit_split` (the intersection of an la-history and an lb-history has no maximum).
- With choice structure ch1:
  - NC (`nc1`); IA at la (`ia1_la`); IA **fails** at lb (`not_ia1_lb`);
  - yet every profile is realised (`cex1_realised`);
  - but not robustly: ↓lb is a good run that no history realising a profile mismatched at lb extends
    (`cex1_not_robust`).
- **Non-vacuity of THM2** (variant ch2, same tree): NC, IA everywhere, and genuine choice points at
  both la and lb (`nc2`, `ia2`, `cp2_la`, `cp2_lb`). `variant_realised` applies `thm3`.
- *Not proved:* that these six are **all** the histories. Nothing claimed depends on it except 62's
  phrase "six histories".

**71.CEX1 (paper) [model].** NoBusy is not necessary without GlobalNoNature.
- At moment 0, nature splits (no agent's cells differ) into branch A, carrying 62.CEX2's busy
  chooser, and branch B, a single history with trivial cells.
- IA holds everywhere, and every profile is realised through B, while NoBusy fails.

## 3. Reconciliation with 62

- 62.LEM1, 62.THM3, 62.THM4 and 62.CEX1 are now ✓L. 62.THM3's paper proof (transfinite recursion and
  a Hartogs bound) is superseded by the Zorn argument.
- **"Robust" (62's wording):** 62 says "whatever history in the joint cell and whatever limit". 71
  formalises it as "every good partial run extends". These are close but not proved equivalent
  (71.DOUBT1).
- **62.CEX2's busy chooser** satisfies the hypotheses of THM4 on paper. Its core is ✓L
  (`busy_chooser`); the full tree is not built in Lean.

**71.ARG1 (literature).**
- A zbMATH review, read via MaRDI, of "Busy choice sequences, refraining formulas and modalities"
  (*Studia Logica*, 1995) defines busy choice sequences as "sequences of infinitely many non-vacuous
  choices made in a finite time" (REF✓ for the definition; authorship REF?: MaRDI says Yanyan Li,
  search results say Ming Xu).
- Search snippets suggest Belnap–Perloff (1993) postulate that every bounded sequence of non-vacuous
  choices has a **last** member. That condition is on ascending (Zeno-type) sequences (REF?, not
  read). Ours is on **descending** chains needing a **least** member, and it is the one this
  realisation question needs. Ascending busy sequences are harmless here, since well-ordered
  histories permit them.
- Belnap–Perloff–Xu, *Facing the Future* (2001), Ch. 9: not read (REF?).

## 4. Standing check (64.ARG1)

- **Free:** the order, ι, C, ch, σ.
- **Derived:** histories, cells, choice points, Good, NoBusy.
- Hypotheses are restated with each theorem above.
- **Non-vacuity:** THM2 via ch2 (all hypotheses hold, with real choice points and a limit split).
  CEX1's IA failure is a theorem, and lb lies on histories.

## 5. Open

- **71.OPEN1.** *([REV] answered for robust realisation in 78.THM3; plain version 78.OPEN1.)* The exact condition without GlobalNoNature. Conjecture: every profile is realised iff
  each busy final segment can be escaped by nature, with consistent cells below the escape.
- **71.OPEN2 (68.OPEN2).** *([REV] answered in 77.)* Bridge `Tree.lean`'s inductive trees to `Chains.lean`'s partial-order
  trees, so that 32's and 71's theorems read as one theory.
- **71.DOUBT1.** Prove 62's "robust" wording equivalent to "every good run extends", or record the
  difference.
