# 92 — What powers do: promising, accepting, leaving, and choosing a joint will

*Stage 92. Date: 2026-12-11. This stage answers 90.OPEN1 (powers have no semantics), 89.OPEN2
(exit), 89.OPEN1 (is accepting a decision a commitment?) and 88.OPEN1 (when is a joint will
irreducible?), together with the gap found in 91.REV1 (no dynamic route to a linking joint will).
Work by an independent research agent; I scrutinised it before admitting it. Lean: `Powers.lean`
(layer 2). Its copies of 88's `ov`/`Wof` and 86's `IsRect` are proved equal to the originals
(`ov_eq_jointWill`, `wof_eq_jointWill`, `isRect_iff_unityLink`).*

## Plain-language summary

**A power is an ability to change who owes what.** The normative state at each time records three
things:
- who owes what to whom;
- who may impose duties on whom;
- who cannot leave.

An act changes that state, but only if the actor holds the power to do it.
- **Promising** is a power everyone holds over themselves. It creates a duty owed to the person
  promised.
- **Accepting a procedure** gives the procedure a power over you. Only you can give it.
- **A procedure's decision** creates duties for those who accepted it.
- **Withdrawing** ends that power, unless you were entrenched (unable to leave).

**The two theories become two starting points.**
- **T_S** (all obligations come from one's own acts): start from a state with **no duties and no
  powers over others**. Then every duty that ever arises traces back to an act of the person who
  bears it (92.THM1–2).
  - "No duties at the start" is **not enough**. One unconferred power over someone, such as a natural
    authority, would let duties arise that the bearer never chose (92.CEX2).
- **T_N** (some obligations do not come from one's acts): start from a state that already contains
  duties. Those duties persist, and no act can reach them (92.THM3, CEX1).

Both remain separately identifiable.

**No one else can take away your protection.** If a procedure has no power over you, nothing anyone
else does can give it one. Only your own acceptance can (92.THM4).

**Leaving (89.OPEN2).**
- Withdrawing is **prospective**. From the next moment, no new decision binds you, and every duty
  already imposed stays (92.THM5).
- "Undoing the past" in the strong sense cannot be expressed by any act, because the state at a time
  depends only on earlier acts (92.THM6).
- What can be expressed is **annulment**: a present act that cancels past decisions from now on. It
  leaves the record intact, including any earlier breach (92.CEX3).
- Being entrenched means being unable to leave. That links to 17.THM3's choice of whether exit is
  unilateral.

**Is accepting a decision a commitment (89.OPEN1)?** The acts and attitudes do not settle it, so both
readings are kept. They differ only when the procedure's decision is later annulled:
- if accepting was committing, the person is still bound by their own act;
- if not, the duty goes (92.CEX4).

The second reading respects 58's separation of will from commitment.

**Choosing a joint will (88.OPEN1, 91.REV1).** Let the group's joint will be revised by someone's
**choice** within what everyone currently accepts, rather than simply reset to it.
- If the chooser's choice is fixed by their will, nothing new appears (92.THM7).
- If the choice is **free**, the joint will cannot be worked out from the wills and the revision
  record (92.THM8). It can be once the record of choices is included. So "irreducible" depends on
  what counts as the record.
- **This is the first dynamic route to a linking joint will.** Each member's will is only about their
  own act, yet a chooser may select "we match" from what everyone accepts. The joint will then links,
  which the simple reset could never do (92.CEX5). Linking enters **through the choice**: through the
  exercise of a power over joint outcomes, not through any individual will (92.THM9).

---

**92.DEF1.**
- `Src`: self | proc p | indep.
- `Bond`: bearer, owedTo, content, src.
- The state `St` has: `duty` (bonds); `pow` (p may impose on x); `ent` (x is entrenched under p);
  `acc` (attitudes, not normative).
- Acts: promise, accept, decide, revoke, annul, acceptDec, noop.
- `Can s a`: the actor holds the power. Self-powers are always held. `decide` needs the power.
  Revoke and annul need non-entrenchment.
- `eff ac`: the effect, where `ac` switches 89.OPEN1.
- `run`: R_{t+1} = step(R_t, h t). `empty`: no duties, powers or attitudes.
- `Traced`: a bond traces to an act of its bearer.
- `Wsel L c ch`: at a revision, W := overlap ∩ ch t.

*Free:* R_0, h, ac, ch. *Derived:* R_t, Traced, W.

**92.THM1 (`ts_traced`) [general, induction].** From `empty`, every power traces to its subject's
acceptance, and every duty to an act of its bearer. ✓L *Relative to this act repertoire*: an act
needing no conferral (a decree) would break it.

**92.THM2 (`ts_reachable_iff`) [general].** A bond is reachable from `empty` iff its source is not
`indep`. ✓L

**92.THM3 (`indep_persists`) [by construction].** No act touches `indep` bonds. ✓L

**92.CEX1 (`tn_padoa`) [model].** Same history, different R_0. The T_N bond is present at every time
and unreachable from `empty`. ✓L

**92.CEX2 (`tn_natural_power`) [model; (f) for THM1].** An R_0 with no duties but an unconferred
power yields an untraced duty. ✓L

**92.THM4 (`immunity_preserved`, `revoke_only_own`, `entrenched_no_exit`) [general; last
immediate].** ✓L
- Only x's own acceptance gives p power over x.
- x's withdrawal touches only p's power over x.
- Entrenchment disables exit.

**92.THM5 (`prospective_exit`, `revoke_keeps_duties`, `revoke_removes`) [general; second
immediate].** Suppose x withdraws at t, is not entrenched, and does not re-accept. Then from t+1, p's
outputs binding x are exactly those at t. ✓L

**92.THM6 (`run_local`) [general].** R_s depends only on the acts before s. ✓L

**92.CEX3 (`exit_padoa`) [model].** The histories agree up to 2, so R_2 is equal. At 3, revoke keeps
the bond and annul removes it. ✓L

**92.CEX4 (`acceptance_padoa`, `ac_only_duty`, `accDec_idle`) [model; last immediate].** ✓L
- Same powers, entrenchments and attitudes at every time.
- After annulment, the committing reading still binds through x's own act; the non-committing reading
  does not.

**92.THM7 (`wsel_univ`, `wsel_own_will`) [general].** Selecting everything, or selecting the
chooser's own will, gives 88's `Wof`. ✓L This is the (f) witness for THM8.

**92.THM8 (`wsel_irreducible`, `wsel_local`) [model, close to by construction; general].** ✓L
- Under free selection, W at 1 is not a function of the wills and the revision record.
- It is a function of these plus the choice record.

**92.THM9 (`wsel_rect`) [general].** Rectangular wills and rectangular selections give a rectangular
W. ✓L

**92.CEX5 (`wsel_linking`) [model].** Full role wills and a diagonal selection give W = diag, which
is not a rectangle. On the same data, `Wof` gives a rectangle. ✓L *Caveat:* with narrower role wills
R_A × R_B, the diagonal is cut back to diag ∩ (R_A × R_B), which may be a rectangle. Linking needs
room inside the overlap.

**92.PHIL1 (verdicts).**
- **90.OPEN1:** powers have an operational meaning, R_{t+1} = eff(R_t, a) when the power is held.
- **T_S and T_N:** T_S is reachability from an R_0 with no duties **and no powers over others**; T_N
  is a richer R_0. Both are kept.
- **89.OPEN2:** exit is prospective and keeps past outputs. Strong retroactivity is not definable.
  Annulment is a present act referring to the past.
- **89.OPEN1:** a further datum about which acts are exercises of power. Both readings are kept.
- **88.OPEN1:** the joint will is irreducible iff choice is underdetermined by will (a free act, P2),
  and only relative to a record that excludes choices.
- **91.REV1:** a dynamic linking F-S exists, via a power over joint outcomes. This partly restores
  88's claim, now with the mechanism identified. *[Pointers added at 88 and 91.]*

*Standing check.*
- **Immediate (check (g)):** `revoke_keeps_duties`, `accDec_idle`, `entrenched_no_exit`. The
  distinctions they bear (prospective vs annul, committing vs not) appear only in CEX3 and CEX4,
  which compute over several steps.
- **By construction:** THM3, and THM8 nearly so.
- **Substance:** THM1, THM2, THM4, THM5, THM6, THM9, `ac_only_duty`.
- **Doubts:**
  - THM1 depends on the act repertoire;
  - there are no second-order powers (delegation);
  - bonds have no breach semantics, and `decide` has no scope;
  - procedures are single holders, not voting rules;
  - only the annuller's own bonds can be annulled;
  - forgiveness and restoration are not modelled: revocation and annulment never touch breach records.

**92.OPEN1.** Integrate 89's voting rules and scope with `decide`, and add delegation (powers to
confer powers).

*[REV 96: received powers cannot be passed on (96.THM6); delegation added by levelled powers
(96.THM9, CEX6).]*

*[REV 97: 92's law silently gives everyone the self-binding power (97.THM0); with it removed nothing binds
(97.THM2). T_S = clean start holds for every rule (97.THM4).]*
