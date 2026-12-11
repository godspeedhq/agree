# 86 — Are patterns in acts enough for covenant? Do unity, love and covenant need T_N? (22.OPEN2, 08.OPEN6)

*Stage 86. Date: 2026-12-10. Two optional-layer items from the census (79). Work by an independent
research agent; I scrutinised it before admitting it. Lean: `UnityLink.lean` (layer 2). All models
are two-party and Bool-valued.*

## Plain-language summary

**1. Can a covenant be just a pattern in what people do (22.OPEN2)?** Take "we'll match": Ann and Ben
each wear red or blue, and the covenant is that they wear the same colour. On the narrow readings
I1–I2, unity is only an overlap of separate wills, each about the person's own act. Can such wills
carry the covenant and its breach? It depends on **who sees what before acting**.
- **If Ben chooses first and Ann sees it, yes.** Ann can commit to a policy, "copy Ben", which is
  about her own act. Breach is then definable from what each would do in every situation, plus the
  record of commitment (86.THM3). What actually happened on the day is not enough: an Ann who always
  wears red and an Ann who copies Ben look the same if Ben wore red.
- **If they choose at the same time, no.**
  - Neither can commit to "we match" using a will about their own act alone (86.THM2).
  - A mismatch is then a failure of coordination, not a breach by anyone.
  - Readings that call it a breach need a linking will that no pattern of acts reveals (86.CEX1).
  - Even when they promised "we'll match" aloud, a mismatch names no breacher: either one changing
    alone would have kept the promise (86.CEX2).
- **Either way**, breach needs the record of commitments, not just behaviour (86.CEX3).

So the "linking will" (T-JC) is needed **relative to the information structure**: for simultaneous
choices, not for sequential ones.

**2. Do unity, love and covenant need obligations not made by commitment (T_N) (08.OPEN6)?**
- **Covenant: T_S suffices.** *[REV 91.REV9: argued; 86.THM4 is tautological.]* Its existence, endurance, breach and network determinacy are all T_S.
  A T_N network behaves exactly like a T_S network in which each independent obligation is replaced
  by an unconditional promise (86.THM4). T_N changes only how a breach is **classified**. Breaking a
  promise in order to meet an independent obligation counts as "breach" in one sense and not in
  another, and only under the priority reading of 67 (86.CEX4).
- **Unity: neutral.** Overlap, one will, and difference-making mention no obligation. Whether a shared
  will **binds** before anyone accepts it would need T_N. That is recorded as a question, not decided.
- **Love: it splits.**
  - Love as regard for the other's **will** (73) needs no obligation at all.
  - Love as aiming at the other's **good**, where that differs from their will, needs a standard of
    good supplied from outside (86.CEX5). It can conflict with regard for their will (86.THM5).
  - That standard is 08's sense of T_N ("objective good"), not 67's ("independent obligation"). The
    log has used "T_N" for both. They are now named apart: **T_N(good)** and **T_N(obl)**.

---

**86.DEF1.**
- J = Bool × Bool (A's act, B's act).
- `diag` is "we match". `roleWill RA` is A's I1 will over J.
- A model `UModel` has a pattern `pat : H → J`, role wills, a joint will `link` and a `committed`
  flag. `Breach M h := committed ∧ pat h ∉ link`.
- Sequential play: `play s b = (s b, b)`, where s is A's strategy. `seqBreach c p := c ∧ ∃ b, (p b).1 ≠ b`.
- `BreachC` (T_S: promised, content unmet); `BreachV` (`Valid` in 67's priority reading, content
  unmet).

*Free:* pat, role wills, link, committed, the standard g. *Derived:* every breach and regard notion.

**86.THM1 (`diag_not_rect`, `rect_in_diag_subsingleton`) [general on J; immediate, 12.THM4].** ✓L

**86.THM2 (`no_role_commitment_to_link`, `role_commitment_possible`, `cond_not_rect`) [J].** ✓L
- With simultaneous acts, no non-empty I1 will is committed to `diag`.
- Rectangular contents can be committed to, which is the (f) witness.
- 66's conditional content is not a rectangle either, so under strict I1 66's dependency graph is not
  part of anyone's will.

**86.THM3 (`copy_rect_links`, `strategy_from_full_pattern`, `copy_hidden_on_path`, `seqBreach_iff`,
`seqBreach_can_fail_and_hold`) [J].** ✓L
- In sequential play, committing to `copy` is a rectangle in strategy space and links the outcomes.
- The full pattern determines the strategy; the realised path does not.
- seqBreach c (play s) ↔ c ∧ s ≠ copy, and it can both fail and hold.

**86.CEX1 (`padoa_link_breach`) [model; by construction, link free].** ✓L Two models agree on the
whole pattern, the role wills, the commitment record and the projections of the joint will. They
differ on breach at the mismatched history. This is the move of 84's `shared_padoa`, applied to
breach.

**86.CEX2 (`mismatch_symmetric`) [model].** At a mismatch of "we match", changing either act alone
satisfies the promise. ✓L So the act record names no breacher.

**86.CEX3 (`covenant_not_from_acts`) [model; by construction, variant of 58.CEX2].** Same acts, one
will trajectory non-narrowing, the other narrowing. ✓L

**86.THM4 (`tn_network_ts_equivalent`) [general; immediate].** *[REV 91.REV9: tautological, proved
by `Iff.rfl` for every property; T_S/T_N never enters. "Covenant: T_S" is argued, not proved.]* Replacing independent obligations by
unconditional promises preserves consistent states. ✓L

**86.THM5 (`breach_ts`, `regard_conflict`, `regard_agree`) [general; regard_conflict is a model].**
✓L
- Under T_S, BreachV ↔ BreachC ∧ keepable.
- Regard for the will (id) and regard for a standard g = not cannot both hold.
- They both hold when g = will.

**86.CEX4 (`breach_splits`) [model].** Under T_N(obl) with priority, a promise broken to meet an
independent obligation is a T_S breach but not a breach of a valid commitment. The T_S counterpart
is a breach in both senses. ✓L

**86.CEX5 (`good_not_from_will`) [model; by construction].** With the same will and the same
evaluation, regard for "the good" depends on g. ✓L By 75, a determinate g computed from attitudes
is not neutral.

**86.PHIL1 (verdict on 22.OPEN2).**
- **Patterns suffice for covenant and breach under I1** when choices are sequential, given the full
  pattern and the commitment record.
- **They do not suffice for simultaneous choices.** There, calling a mismatch a breach needs a
  linking will (T-JC), and even then it names no breacher.
- T-JC's trigger is therefore relative to information.
- Persistence (81) is still needed to attribute breach across time.

**86.PHIL2 (verdict on 08.OPEN6).**
- **Covenant:** T_S. T_N(obl) only reclassifies breach.
- **Unity:** neutral.
- **Love:** T_S for regard for the will; T_N(good) for aiming at the good beyond the will.
- An obligation **to** love, without a committing act, needs T_N(obl) (67.THM1).

**86.ARG1 (two T_Ns).** 08.ARG6 defined T_N as objective good. 67 used independent obligation.
These are different components:
- B-CEX5's g is a standard of good with no obligation attached;
- 67's `indep` is an obligation with no claim of goodness.

Both remain separately identifiable, as the user asked for T_S and T_N, and neither is chosen.
*[This sharpens 67 and 75; pointers added there.]*

**Questions recorded (decisions for the user, not made here):**
- **86.Q1.** Under I1–I2, does a promise whose uttered content links the parties ("we match") count
  as a covenant, although no one can be committed to that content in 60's sense? If yes, breach is
  definable but unattributable. If no, simultaneous linking covenants do not exist under I1–I2.
- **86.Q2.** Can a shared will bind before anyone accepts it? This decides whether unity under I4
  needs T_N(obl).

*Standing check.*
- **Immediate:** THM1, THM4, `breach_ts`.
- **By construction:** CEX1, CEX3, CEX5.
- **Substance:** THM2, THM3, CEX2, CEX4.
- **(f):** each breach and regard criterion has holding and failing witnesses.
- **Scope:** all models are Bool, two-party. Strategies as own acts is a modelling choice.
  `committed` is a single flag, so per-party attribution is not modelled.

*[REV 89: 86.Q1 and 86.Q2 investigated conditionally. A linking covenant binds the pair; individual
duties come from an adopted protocol; binding without acceptance of the particular obligation
arises under T_S via prior acceptance of a procedure (89.PHIL1–2).]*
