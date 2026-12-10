# 78 — When some branching is nature's: escaping busy choosers (71.OPEN1)

*Stage 78. Date: 2026-12-10. Structural mathematics of the tree. Work by an independent research
agent; I scrutinised it before admitting it. Lean: `Escape.lean` (layer 1, derived).*

## Plain-language summary

Stage 71 found the exact condition for "every plan is carried out" when **every** split between
histories is someone's choice: choices independent at each moment, and no busy chooser. When some
splits are **nature's**, that condition is too strong. Nature can offer a way around a busy region.

**This stage answers the robust question exactly.** The robust question asks: can **every partial run
that has obeyed the plan so far** be continued to a history that carries it out? It is answered for
any tree with no backward branching and NC, with or without nature:

> **Robust realisation ⇔ independent choices at every moment ∧ every run can escape.** (78.THM3)

"Can escape" (**escapability**) means: wherever a history continues past a partial run, some history
through that run, making the same choice at its last moment, leaves the run through a stretch with
no choices. It never enters a region where choices crowd down with no first one.

**The new argument.** Why is escapability necessary? Suppose some run cannot escape. Then every way
on is busy. Build a self-referential plan, like stage 62's busy chooser:

> At each choice point, pick option A unless some earlier choice above the run already picked its A.

Every busy continuation violates this plan, because some first A-choice would be needed and there is
none. So the plan has no realiser through that run (78.THM2).

**What it adds to 71.**
- When every split is someone's choice, escapability reduces to "no busy chooser", which recovers
  71.THM5 (78.COR1).
- A built example shows escapability is **strictly weaker**. It is a tree with a genuine busy chooser,
  independence everywhere, and a nature branch around it. There, every run can be continued, yet
  there is a busy chooser (78.CEX1).

**Still open: plain realisation** ("every plan is carried out by some history", with no partial-run
requirement). A sufficient condition is proved (a "viability family", 78.THM4). Whether it is also
necessary seems to need a determinacy theorem for long games on trees, and that is not settled
(78.OPEN1).

---

**78.DEF1.**
- `Robust`: for every profile σ, every good run (71.DEF3) extends to a history realising σ.
- `Escapes D h'`: some n ∈ h' ∖ D has no choice point of h' ∖ D strictly below it.
- `Esc`: for every history h and proper down-closed D ⊊ h, some history h' ⊇ D, with h's cells at
  the top of D (if D has one), escapes D.
  - It is stated without profiles.
  - It quantifies over histories and initial segments, so it is not local.
- `ViableFamily V`: a family of runs that is closed under unions of chains, and for each D ∈ V and
  each selection at D's top, some history with that selection either ends at D or leaves D through a
  quiet gap (non-choice points where IA holds) to some n with ↓n ∈ V.

*Hypotheses throughout:* NoBackBranch and NC only.

**78.THM1 (`esc_of_noBusy`, `robust_of_esc`) [general].** NoBusy ⇒ Esc (immediate). IA everywhere ∧
Esc ⇒ Robust. 71.THM2 is the special case. ✓L

**78.THM2 (`ia_of_robust`, `esc_of_robust`) [general].** Robust ⇒ IA everywhere, and Robust ⇒ Esc.
✓L The second is the new argument: the self-referential (Yablo-type) profile above.

**78.THM3 (`robust_iff`, `robust_iff_runs_viable`) [general].** Robust ⇔ IA everywhere ∧ Esc ⇔ the
family of all runs is viable. ✓L

**78.COR1 (`noBusy_of_esc`) [general].** Under GlobalNoNature, IA ∧ Esc ⇒ NoBusy. So THM3 reduces to
71.THM5 there. ✓L

**78.CEX1 (`Bz.witness`) [model].** A tree with:
- a descending chain of genuine choice points (a busy chooser);
- independence at every moment;
- a nature split at the root.

It is Robust, but not NoBusy and not GlobalNoNature, and it is not well-founded. ✓L
71.CEX1, which was on paper, is now built.

**78.THM4 (`realised_of_viable`, `all_realised_of_viable`) [general].** If V is a viability family
containing ∅, every profile is realised. ✓L (71's Zorn argument, restricted to V.)

**78.ARG1 (where this leaves the tree).** For **robust** realisation the picture is complete and
profile-free:
- **finite trees:** IA everywhere (32, 38);
- **well-ordered histories:** IA everywhere (71.THM2);
- **every split chosen:** IA ∧ no busy chooser (71.THM5);
- **general:** IA ∧ escapability (78.THM3).

Plain realisation differs from robust where IA fails but nature compensates (32's `natureRescue`,
62.CEX1). Its exact condition in general is open.

*Standing check.*
- **Immediate:** `esc_of_noBusy`, `robust_iff_runs_viable`, `noBusy_of_esc`.
- **Reuses 71:** `realised_of_viable`.
- **New:** `esc_of_robust`.
- **Non-vacuity:** CEX1, every chain element a genuine choice point (`cp`).
- 71.DOUBT1 (62's wording of "robust" vs good runs) is untouched.

**78.OPEN1.**
- Is a viability family **necessary** for plain realisation?
- On paper: ∀σ∃h is "the plan-setter has no winning strategy" in a transfinite game, and a viability
  family is a winning strategy for the history-chooser. Necessity seems to need determinacy for such
  games on partial-order trees.
- Possibly false. Possibly independent of the profile-free language.
- This is classed as extensible (79), not foundational: no core result depends on it.
