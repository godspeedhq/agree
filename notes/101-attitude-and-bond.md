# 101 — Commitment as attitude and as bond: two coexisting properties

*Stage 101. Date: 2026-12-11. This stage carries out the user's bounded instruction on 95.Q2:
- keep both models, investigating attitude and bond as possibly independent, coexisting properties;
- distinguish six notions, assuming no two equivalent;
- study binding without sincerity, separating it from coercion, incapacity, misunderstanding and the
  absence of a genuine undertaking;
- ask whether requiring sincerity lets private disposition decide another's entitlement;
- cover five time cases;
- derive the attitude from higher-order will and the bond from normative power.

The user's stated inclination is that a valid promise binds without sincerity; both models are kept.
Forgiveness is not entered. Work by an independent research agent; I scrutinised it before admitting
it. Its report is kept verbatim in [consolidation/attitude-bond.md](consolidation/attitude-bond.md).
Lean: `AttitudeBond.lean`.*

## Plain-language summary

**Six notions, kept apart (101.THM1):**
1. willing an outcome;
2. intending to keep a promise;
3. willing to keep that intention;
4. validly making the promise;
5. being bound;
6. fulfilling the obligation.

Every combination occurs except where there is a genuine dependency:
- fulfilling the *obligation* needs being bound; the outcome itself can happen without any
  obligation;
- from a clean start, being bound traces to an earlier valid promise;
- a valid promise by someone with the power binds.

A bond can also exist with no promise at all, but only in the T_N case.

**Three models of binding (101.DEF1).**
- **ext**: the bond depends only on the valid act.
- **sinc**: it also needs the intention at the moment of the promise.
- **cont**: it also lapses when the intention lapses.

**What requiring sincerity does (101.THM2–4).** Under **ext**, the promisee's claim depends only on
the public record of what was done, whether it was valid, and what happened. Nobody's private
attitude affects it. Under **sinc**, two situations identical in everything but the promiser's inner
state at the moment of promising give the promisee different claims. The promiser can **prevent**
the promisee's entitlement by private disposition alone.

The effect is limited:
- under sinc, once the bond exists, a later change of heart **cannot end it**;
- only **cont** lets a private change of mind extinguish another's entitlement.

**Insincerity is not a defect of the act (101.THM5).**
- An insincere promise is the same *act* as a sincere one, with a different attitude.
- A coerced promise is a different *act* (invalid), with the same attitude.
- ext binds the first but not the second; sinc binds neither.
- Precisely: **sinc is ext with sincerity counted as one more validity condition of the act**
  (`sinc_eq_ext_fold`). The two models differ only in **which facts count as public**.

**Over time (101.THM6).** Under ext, the inner commitment and the bond vary completely independently
(from a clean start). The user's five cases:

| case | ext | sinc | cont |
|---|---|---|---|
| (a) intention before the promise | yes | yes | yes |
| (b) a bond with no intention ever | yes | no | no |
| (c) the intention lost while the bond persists | yes | yes | no |
| (d) the intention arising after the bond | yes | no | no |
| (e) the bond ends (release, fulfilment, permitted revocation) while the intention remains | yes | yes | yes |

Any law linking attitude and bond *is* one of these models, so the link needs no further
foundational structure. Choosing a law is a normative choice, and its exact cost is the table above.
Without a permission to revoke, the promiser cannot get out by any act or attitude.

**No commitment primitive is needed (101.THM7).**
- The attitude is a will about one's own will (95).
- The bond is the valid use of the power to bind oneself (97). It coincides with 97's run on the
  record of valid acts.
- "Sincerely bound" is a definable combination. It does not persist on its own, though under sinc
  every bond starts sincere.

**What is new.** One piece of free data that 92 and 97 lacked: a **validity record** for acts
(capacity, uncoerced, understood, genuine). Also new: release by the promisee, and fulfilment as a way
a bond ends.

---

**101.DEF1.**
- Attitudes: L (first-order), K (`Will2`, second-order), M (third-order).
- Records: acts (promise, release, revoke), validity (capacity, uncoerced, understood, genuine),
  outcomes.
- Normative settings: E (97's self-binding rule), `pre` (an initial bond; true is the T_N case), `rv`
  (revocation permitted).
- Modes: ext, sinc, cont.
- The six notions: `WillsOut`, `Intends`, `Maintains`, `Undertakes`, `Bound`/`Acquires`, `Fulfils`.

*Free:* attitudes, records, validity, E, pre, rv, mode. *Derived:* Bound, claims, composites.

**101.THM1 (`six_realise`, `bound_traces`, `acquires_needs`, `undertakes_binds`, `fulfils_bound`,
`outcome_without_obligation`, `tn_bound_without_undertaking`) [models; general; several immediate].**
All 64 patterns are checked; 48 occur when the rule is absent at the relevant time. ✓L

**101.THM2 (`ext_attitude_invariant` [by definition], `ext_claim_of_record`).** ✓L

**101.THM3 (`sinc_private_padoa`, `sinc_claim_not_blind` [close to definitional]).** ✓L

**101.THM4 (`bound_congr`, `no_private_extinction`, `cont_private_extinction`) [general].** Under sinc,
privacy is confined to the moment of the act. ✓L

**101.THM5 (`defect_vs_insincerity`, `defect_blocks`, `sinc_eq_ext_fold`) [model; general].** ✓L

**101.THM6 (`traj_iff`, `scenarios`, `terminate_with_intent`, `promiser_cannot_exit`) [general;
models].** ✓L Exact characterisation of the possible (intention, bond) histories in each mode.

**101.THM7 (`intends_iff` [immediate], `intends_faithful_wills`, `bridge_ext`, `bridge_sinc`,
`claim_iff_bound`, `sinBound_not_abides`, `sinc_sincere_origin`).** ✓L

**101.PHIL1 (verdict).**
- Attitude and bond are independent, coexisting properties.
- Requiring sincerity changes **which facts are public**, not how bonds behave. Under sinc a promiser
  can, by private disposition, **prevent** another's entitlement, but not extinguish it once formed.
  Only cont allows that.
- All three are kept as a fork. The user's inclination corresponds to ext.
- No commitment primitive: the attitude comes from P4a reflexively, the bond from 97's power.

**101.REV1.** REV markers are added at:
- 13.DEF2: "committed" is ambiguous between the attitude and the bond;
- 60.REV1: its formula describes the *sincere* covenant;
- 95.Q2: now a choice among ext, sinc and cont.

**Questions recorded for the user (all three modes kept meanwhile).**
- **101.Q1.** Adopt ext (insincere promises bind), or keep sinc and cont as live alternatives?
- **101.Q2.** Are understanding and genuineness read objectively, so that they are public? If they are
  private, ext inherits the same kind of privacy as sinc.
- **101.Q3.** If sincerity is required, does it attach to the present intention or to the resolve to
  persist?
- **101.Q4.** Should the validity record be investigated for derivation from freedom (21, 34) and
  knowledge (27, 33), or kept as free data?
*[REV at 106 (label corrected by 109.REV10): Q1–Q4 decided after 103. Q1: ext preferred, sinc and cont kept, preference not a mathematical necessity (106.THM1). Q2: understanding, genuineness and sincerity distinguished; actual validity separated from knowledge and assessment (106.THM2–3). Q3: present intention vs resolve kept apart (106.THM4). Q4: understanding derives from knowledge; capacity derives only as ability (as power it is idle); coercion and genuineness stay independent (106.THM5).]* *[REV 109.REV9: the Q4 summary above is wrong. Read: capacity read as power is redundant with E (106.THM5a); read as ability it is a real condition (106.THM5b; re-examined in 109); understanding admits a reading as knowledge, set by construction (109.REV2); coercion and genuineness stay free data.]*

*Standing check.*
- **By definition or construction:** `intends_iff`, `claim_iff_bound`, `undertakes_binds`,
  `fulfils_bound`, `defect_blocks`, `ext_attitude_invariant`, nearly `acquires_needs`. The witnesses
  in `six_realise` and the Padoa pairs are built to fit.
- **Substantive:** `bound_congr`, `no_private_extinction`, `sinc_eq_ext_fold`, the bridges, `traj_iff`.
- **(f):** each criterion fails somewhere.
- **Doubts:**
  - whether an intention really is a second-order will (not yet linked to choice);
  - breach and due dates are not modelled;
  - one act per time;
  - capacity may duplicate E;
  - the bridge to 97 covers only creation and persistence (92 has no release);
  - all models are over Bool;
  - the resolve-to-persist variant (M) is argued only.

*[REV 102: reconciliation of 29.THM3, 95.PHIL2 and THM7. Commitment's content is not definable from
first-order wills (29.THM3); it is free attitude data at the second level (K, within P4a reflexively,
95.PHIL2); so "no commitment primitive" means no new *kind* of primitive, not no new data.]*

*[REV 103 (audit-102 A2): THM1 and THM7 are proved for ext and sinc only. `bridge_ext` and `bridge_sinc`
assume no initial bond (`¬ N.pre`) and no extinguishing events, and `six_realise`,
`no_private_extinction` and `promiser_cannot_exit` assume m ≠ cont. Under cont, "no commitment
primitive" is argued, not proved. cont stays a kept fork. The validity record belongs to component C.]*
