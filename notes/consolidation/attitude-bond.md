*Consolidation report (stage 101), written by an independent agent and kept verbatim as evidence; see notes/101-attitude-and-bond.md.*

# Attitude and bond: commitment as two coexisting properties

Scratch investigation (after stage 98). Lean: `AttitudeBond.lean` (namespace `Agree.AttitudeBond`;
imports `WillOrders`, `BindingNorm`, `Hohfeld`, `Abide`). It has 46 theorems, no gaps and no new
axioms. `#print axioms` was checked on all 46: each shows only propext, Classical.choice and
Quot.sound, a subset of them, or none. No repo file was modified.

## Plain-language summary

- **The six notions are independent of one another.** They are:
  1. willing the outcome;
  2. intending to fulfil the promise;
  3. willing to keep that intention;
  4. making a valid promise;
  5. being bound;
  6. fulfilling the obligation.

  At a single time, every combination of the six occurs, with one exception: fulfilling needs being
  bound (THM20). Two further links are genuine dependencies, not coincidences:
  - from a clean start, every bond goes back to an earlier valid promise (THM3, THM4);
  - when the power to bind oneself is held, a valid promise binds: on its own under M_ext, and
    together with the intention under M_sinc (THM5).
- **Three normative modes are kept.**
  - **M_ext:** the bond depends only on the valid act.
  - **M_sinc:** the bond also needs the intention at the moment of the act.
  - **M_cont:** the bond also lapses when the intention lapses.

  For each mode, the exact set of possible (intention, bond) histories is now known (THM22):
  - M_ext: any pair, provided the bond starts absent;
  - M_sinc: the intention must be present at each moment a bond begins;
  - M_cont: the intention must be present one step before every moment the bond holds.
- **Binding without sincerity.**
  - Under M_ext, the promisee's claim depends only on the record of acts, validity and outcomes.
    It is unaffected by any attitude of anyone (THM11, THM12).
  - Under M_sinc, the claim depends on a fact private to the promiser. No observation that misses
    the promiser's second-order will can determine it (THM21). The promiser can **prevent** the
    claim by a private disposition alone, with no act (CEX2).
  - Under M_sinc, the promiser **cannot** later **extinguish** the bond by changing their mind
    (THM13). Only M_cont allows that (CEX4).
- **What separates M_ext from M_sinc is where a condition is recorded, not how bonds behave.**
  M_sinc is exactly M_ext with sincerity treated as one more validity condition of the act
  (THM18). The difference between the modes therefore lies wholly in which facts are public.
- **No commitment primitive is needed.**
  - The attitude is a second-order will (95).
  - The bond is a valid exercise of the self-binding power. It equals 97's `runR` duty on the
    filtered act record (THM19).
  - The relation between the two is a composite ("sincerely bound") or a choice of mode, not a
    new primitive.
  - What is new is a **validity record** for acts (capacity, freedom from coercion, understanding,
    genuineness). It is free data, and whether it can be derived is open.

---

## 1. Definitions (AB.DEF1)

Time is ℕ. Agents are ι, outcomes X, and a content is φ : Set X.

**A world** (`World`) has six components:
- `L i t : Set X`, the first-order will;
- `K i t : Will2 X`, the second-order will (95);
- `M i t : Set (Will2 X)`, the third-order will;
- `h : ℕ → PAct`, the act at each time: noop, `promise x y φ`, `release y x φ` (by the
  promisee), or `revoke x y φ` (by the promiser);
- `vd : ℕ → Validity`, the validity of that act: `cap`, `free` (uncoerced), `und` (understood),
  `gen` (genuine undertaking). `ok` means all four hold;
- `out : ℕ → Option X`, the outcome record.

**Normative data** (`Norm`):
- `E : ℕ → Set ι`, 97's self-binding rule;
- `pre`, a bond present at the start (T_N if true);
- `rv`, whether revocation is permitted.

**Mode:** `ext` / `sinc` / `cont`.

**The six notions** (promiser x, promisee y, content φ):

| # | Notion | Lean | Definition |
|---|---|---|---|
| (i) | willing the outcome | `WillsOut` | `L x t ⊆ φ` |
| (ii) | intending to fulfil (commitment as attitude) | `Intends` | `K x t ⊆ within φ` |
| (iii) | willing to keep the intention | `Maintains` | `M x t ⊆ {K' ∣ K' ⊆ within φ}` |
| (iv) | valid undertaking | `Undertakes` | `h t = promise x y φ ∧ (vd t).ok` |
| (v) | the bond | `Bound m N w x y φ t` | recursive, below |
| (v′) | acquiring the bond | `Acquires` | ¬Bound t ∧ Bound (t+1) |
| (vi) | fulfilling the obligation | `Fulfils` | Bound t ∧ `OutIn φ t` |

**The bond (commitment as bond).** It is defined recursively:
- `Bound 0 = pre`;
- `Bound (t+1) = Creates t ∨ (Bound t ∧ ¬Ext t ∧ ¬Lapse t)`.

Its parts are:
- `Creates m t := Undertakes t ∧ x ∈ E t ∧ (m ≠ ext → Intends t)`;
- `Ext t` (the bond ends) is any of: a valid release by the promisee; a valid revocation where
  `rv` holds; or a φ-outcome;
- `Lapse m t := m = cont ∧ ¬Intends t`.

**Derived notions:**
- the claim, via `frameAt`, a Hohfeld frame (90);
- `SinBound := Bound ∧ Intends`;
- the fold (`fold`), which moves sincerity into the `gen` field;
- the projection (`proj`), which sends valid promises to 92's `Act.promise` and everything else
  to no act.

*Free:* L, K, M, h, vd, out, E, pre, rv and the mode. *Derived:* everything else.

## 2. Results

### Derivability and dependencies

**AB.THM1 (`intends_iff` [immediate, Iff.rfl]; `intends_faithful_wills` [one line]).**
- Commitment as attitude is membership in 95's `within` family.
- Intention plus faithfulness (no level conflict, `L x t ∈ K x t`) gives willing the outcome.
- Neither alone does: THM20 realises (ii) without (i) and (i) without (ii).

**AB.THM2 (`claim_iff_bound`) [immediate].** The claim is correlative to the bond, as in 90.

**AB.THM3 (`acquires_needs`) [general; near-immediate].** In every mode and from any start,
acquiring the bond at t requires all of the following at t:
- a valid undertaking;
- the actor holds E;
- outside `ext`, the intention.

**AB.THM4 (`bound_traces`) [general, induction].** From a clean start (¬pre), every bond was
created earlier. This is (v) ⇒ an earlier (iv) under T_S.

**AB.THM5 (`undertakes_binds`) [immediate].** A valid undertaking by a holder of E binds at t+1
in `ext`, and together with the intention in the other modes.

**AB.THM6 (`fulfils_bound`) [immediate].** Fulfilling presupposes the bond.

**AB.CEX1 (`outcome_without_obligation`, `tn_bound_without_undertaking`) [model].**
- A φ-outcome can occur with no bond and no fulfilment.
- With pre = True (T_N), the bond holds at every time with no undertaking ever.

**AB.THM7 (`defect_blocks`) [immediate].** Any single validity defect blocks creation in every
mode.

**AB.THM8 (`ext_terminates`) [general, small].** An extinguishing event at t, with no new
creation at t, ends the bond.

### Six-way independence

**AB.THM20 (`six_realise`, `w6_bound2`; corollary `six_free`) [model, uniform over all 64
patterns].**
- **Setting:** `ext` or `sinc`, with the rule at time 1 equal to `E1`. Notions (i)–(iv) are read
  at time 1, and (v)–(vi) at time 2.
- **Claim:** every Boolean pattern b1…b6 is realised exactly, provided
  - b6 ⇒ b5; and
  - (b4 ∧ false ∈ E1 ∧ (m ≠ ext → b2)) ⇒ b5.
- **With E1 = ∅:** only b6 ⇒ b5 remains (`six_free`). So 48 of the 64 patterns occur, and every
  pair of notions shows all four combinations except the pair ((v), (vi)).
- **With E1 = univ (92's default rule):**
  - under `ext`, (iv) ⇒ (v) is a genuine law;
  - under `sinc`, (iv) ∧ (ii) ⇒ (v) is.

  THM5 shows these laws are necessary.
- **Standing check:**
  - Each criterion fails somewhere, so check (f) is passed.
  - The pattern is built into the witness, so the existence half is by construction.
  - The content is the uniformity over all patterns, together with THM3–5 as the matching
    necessity results.

### Binding without sincerity

**AB.THM10 (`bound_congr`) [general].** The bond at t depends only on:
- the act, validity and outcome records;
- the promiser's K at times **before** t.

It never depends on L, on M, on other agents' attitudes, or on later attitudes. So (i) and (iii)
play no normative role in any of the three modes.

**AB.THM11 / THM12 (`ext_attitude_invariant`, `ext_claim_of_record`) [general; by
construction of the mode].** Under `ext`:
- the bond is invariant under every change of every attitude;
- the claim is a function of the triple (h, vd, out).

**AB.CEX2 (`sinc_private_padoa`) [model].** Two worlds agree on:
- acts, validity and outcomes;
- L and M;
- the promisee's K;
- the promiser's K at every time except the act time 0.

Under `sinc`, the promisee has a claim at every t ≥ 1 in one world and at no time in the other.
Under `ext` the claims coincide. The promiser **prevents** the entitlement by a private
disposition, with no act.

**AB.THM21 (`sinc_claim_not_blind`) [general over observation maps].**
- **Hypothesis:** an observation map `obs` that cannot see the promiser's second-order will
  (`obs {w with K := K'} = obs w`). It may see everything else.
- **Claim:** under `sinc`, no `F` satisfies Claim ↔ F (obs w).

**AB.THM13 (`no_private_extinction`) [general].** In `ext` and `sinc`: once the bond holds at t,
changing the promiser's attitudes at t or later, with the acts unchanged, cannot end it before an
extinguishing event. M_sinc's privacy is therefore confined to the moment of the act.

**AB.THM14 (`promiser_cannot_exit`) [general].** Without permission to revoke, only the
promisee's release or fulfilment ends the bond. No act or attitude of the promiser does.

**AB.CEX3 (`defect_vs_insincerity`) [model].** Insincerity is not a validity defect.
- The insincere world shares the act and validity record with the sincere world and differs in K.
- The coerced world (`free` = false) shares the attitudes and differs in vd.
- `ext` binds the insincere promiser and not the coerced one. `sinc` binds neither.

**AB.THM18 (`sinc_eq_ext_fold`) [general, substantive].** For every world and every t:

  Bound_sinc w t ↔ Bound_ext (fold w) t.

M_sinc is M_ext with sincerity treated as part of "genuine undertaking". The way bonds are built
cannot tell a condition on the attitude from a condition on the act. Only the information
structure (THM21) separates them.

**AB.CEX4 (`cont_private_extinction`) [model].** Under `cont`, a change of disposition at
time 1, with no act, **extinguishes** an existing claim. Under `sinc`, the same pair of worlds
keeps the claim.

**AB.THM15 (`cont_needs_intent`) [general].** Under `cont`, Bound (t+1) ⇒ Intends t.

### Over time

**AB.THM16 / THM17 (`sinc_onset_intent`, `sinc_sincere_origin`) [general].** Under `sinc`:
- the intention is present at every onset of the bond;
- from a clean start, every bond began with a sincere undertaking.

**AB.THM22 (`traj_iff`) [general over trajectories, substantive; both directions].** Take any
a, b : ℕ → Bool. Some world and rule with ¬pre realise "Intends t ↔ a t" and "Bound t ↔ b t"
for all t **iff** b 0 = false and `Cm m a b` holds, where:
- for `ext`, `Cm` is True;
- for `sinc`, it is: whenever b t = false and b (t+1) = true, then a t = true;
- for `cont`, it is: whenever b (t+1) = true, then a t = true.

**AB.THM23 (`scenarios`) [model, via THM22].**

| Scenario | ext | sinc | cont |
|---|---|---|---|
| (a) intention before the promise | ✓ | ✓ | ✓ |
| (b) bond with no intention ever | ✓ | ✗ | ✗ |
| (c) intention lost, bond persists | ✓ | ✓ | ✗ (beyond one step) |
| (d) intention arises after the bond | ✓ | ✗ | ✗ |
| (e) promisee releases, intention remains | ✓ | ✓ | ✓ |

**AB.CEX5 (`terminate_with_intent`) [model].** With the intention constant, in all modes:
- fulfilment ends the bond;
- revocation ends it where `rv` holds;
- the same revocation act leaves the bond intact where `rv` fails.

**AB.CEX6 (`sinBound_not_abides`) [model].**
- Under `sinc`, "sincerely bound" holds at 1 and fails at 2, while the bond abides (`Abides`, 96).
- Under `ext`, a bond can abide with the composite never holding.

### Bridge to 92/97

**AB.THM19 (`bridge_ext`, `bridge_sinc`) [general].**
- **Hypotheses:** a clean start and no extinguishing events.
- **`ext`:** Bound_ext t ↔ ⟨x, y, φ, self⟩ ∈ (runR false E empty (proj w) t).duty.
- **`sinc`:** the same holds with `proj (fold w)`. The sincerity law is an attitude-dependent
  filter on which acts count as exercises of the power, like 97's `blk`.
- **Limit:** 92/97 have no release or discharge acts, so the bridge covers only creation and
  persistence.

## 3. Verdicts

1. **Six notions: independent, with three genuine dependencies.**
   - (vi) ⇒ (v);
   - (v) from a clean start ⇒ an earlier (iv) (THM4), and acquisition ⇒ (iv) at that very moment
     (THM3);
   - given the power: (iv) ⇒ (v) in `ext`, and (iv) ∧ (ii) ⇒ (v) in `sinc`.

   Apart from these, every combination occurs (THM20). The outcome occurs without the obligation
   (CEX1).

2. **Binding without sincerity: both models are kept, and their consequences are established.**
   - **M_ext:**
     - the claim is a function of the public act record;
     - attitude and bond are fully independent over time;
     - the promiser cannot escape by a disposition.
   - **M_sinc:**
     - the claim depends on a private fact at the moment of the act (THM21);
     - the promiser can prevent a claim by a disposition alone (CEX2), but cannot extinguish it
       later (THM13);
     - every bond begins sincere;
     - it equals M_ext with sincerity folded into the validity conditions of the act (THM18).
   - **M_cont:**
     - the claim can be extinguished by a disposition (CEX4);
     - the bond tracks the attitude with a one-step lag.

   Insincerity is a defect of the attitude (in K), separate from the act's validity defects
   (in vd) (CEX3).

3. **Over time: independent under M_ext.** Each candidate law linking attitude and bond **is** a
   mode:
   - "sincere at the moment of the act" is M_sinc;
   - "sincere throughout" is M_cont.

   No further foundational structure is required. Adopting a linking law is a normative choice,
   and THM22 gives its exact cost.

4. **Derivability: no commitment primitive is needed.**
   - The attitude is `Will2` (95.THM4).
   - The bond is a valid exercise of E (97), with release, revocation and fulfilment added as
     ways the bond ends.
   - "Sincerely bound" is a definable composite.
   - **Remaining free data:** the validity record vd (new to the project), the mode, and `rv`.

## 4. Philosophical forks (documented, not decided)

- **F1. Which mode: M_ext, M_sinc or M_cont?** The user's inclination is M_ext.
  - The argument for M_ext from THM21: under M_sinc the promisee could never know they have a
    claim, and the promiser holds a private option to escape that cannot be detected.
  - M_cont makes the bond nearly idle for reliance.
  - This is an **ARG**, not a theorem: "a claim should be ascertainable by its holder" is a
    premise.
- **F2. Is the validity record public?** THM12 makes the M_ext claim a function of (h, vd, out).
  But understanding and genuineness are arguably mental. If `und` or `gen` is private, M_ext
  inherits a privacy dependence of the same kind as M_sinc's (THM18 shows the two are formally
  alike).
  - M_ext's public character therefore needs validity read **objectively**, for example "would
    reasonably be taken as an undertaking". This is a real fork, open.
- **F3. Sincerity as the present intention (K) or as a resolve to persist (M)?** M_sinc uses K.
  A variant using `Maintains` gives the same theorems with M in place of K (argued, not
  formalised).
- **F4. Genuine undertaking versus sincerity.** Genuineness means intending to **bind oneself**:
  the promise is meant as a promise, not as a joke or a line in a play. Sincerity means intending
  to **perform** the content. The insincere promiser has the first and not the second. THM18
  shows the formalism can merge them; keeping them apart is a philosophical decision.

## 5. Standing checks

**(a) Free versus derived.**
- **Free:** L, K, M, h, vd, out, E, pre, rv, the mode.
- **Derived:** the six notions, Bound, Claim, SinBound, fold, proj.
- **New relative to the log:**
  - the validity record `vd`. It is not a commitment primitive. It is act-level data that 92/97
    lacked (90's "Clear" concerns content against higher obligations, a different matter);
  - third-order wills M. These are P4a, applied once more.
  - release by the promisee, and fulfilment as a way the bond ends.

**(d)/(g) Immediate or by construction.**
- **Immediate:** THM1, THM2, THM5, THM6, THM7, and THM3 (nearly).
- **By construction:** THM11/12 (M_ext is defined without attitudes), and the witnesses in
  THM20, CEX2, CEX3, CEX4 and CEX5.
- **Substantive:** THM10, THM13, THM18, THM19, THM21 (general over observation maps) and THM22
  (both directions).
- The intended distinction appears in each statement: CEX2 holds everything fixed except the
  promiser's K at the moment of the act.

**(f) Each criterion can fail somewhere.**
- In THM20, each of the six notions is false in some pattern.
- In CEX3, each record varies.

**Self-challenge.**
- **THM21 is close to definitional.** M_sinc reads K, and the observation map is blind to K. The
  non-trivial content lies elsewhere:
  - privacy is confined to the act moment (THM10, THM13);
  - the modes differ only in their information structure (THM18).
- **THM20's two-time reading** puts (i)–(iv) at t and (v)–(vi) at t+1. A same-time reading makes
  (v′) and (vi) incompatible by definition, which is an artefact.
- **No breach is modelled.** There are no due dates, and fulfilment is one-shot.
- **One act per time.**
- **"Capacity" (vd.cap) and holding E may overlap.** 97 might treat capacity as a condition for
  holding the power.

## 6. Doubts

- **Is intention a second-order will?** It is not yet linked to choice structure (P2), so "the
  intention to do it oneself" is not captured.
- **Is vd derivable?** Freedom from coercion might come from 21/34 (freedoms) and understanding
  from 27/33 (knowledge). **AB.OPEN1.**
- **The bridge excludes termination**, because 92 has no release act.
- **Every model uses Bool.** Only the general theorems are general.

## 7. Suggested revision pointers (not applied)

- **13.DEF2:** "committed" is ambiguous between the attitude (95's Violation) and the bond.
  Breach of the bond needs due-time structure.
- **60.REV1:** "covenant = commitment + direction + disclosure" describes the **sincere** covenant.
  Under M_ext a covenant (bond) exists without commitment (attitude).
- **95.Q2:** now a choice among ext, sinc and cont, with consequences established.

## 8. Questions for the user

- **Q1.** Is M_ext adopted, accepting that insincere promises bind? Or is M_sinc or M_cont kept
  as a live alternative?
- **Q2.** Are the validity conditions (understanding, genuineness) to be read objectively, i.e.
  as public? This is what makes M_ext's claim publicly ascertainable (F2).
- **Q3.** Should sincerity, if required, attach to the present intention or to the resolve to
  persist (F3)?
- **Q4.** Should the validity record be investigated for derivation from freedom and knowledge
  (AB.OPEN1), or kept as free act-level data?
