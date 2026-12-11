# 97 — Why a promise binds: the binding norm made explicit

*Stage 97. Date: 2026-12-11. This stage answers 94.F2, the binding norm found by the consolidation
challenge. The user's instruction was: make the norm explicit, investigate whether it is irreducible
rather than assume it, keep T_S and T_N, formulate T_S without a first moment, investigate grounding,
and keep mathematical necessity distinct from philosophical necessity. Work by an independent research
agent; I scrutinised it before admitting it. Lean: `BindingNorm.lean` (integration layer: it imports
`Unify`).*

## Plain-language summary

**Four things are now kept apart (97.THM1, CEX3, CEX4):**
1. **having** the power to bind oneself;
2. **using** it, by making a promise;
3. **the obligation** that results;
4. **where the power's legitimacy comes from.**

An obligation needs both the power and its use. Having the power without using it binds no one.
Making a promise without the power binds no one either. This holds with everything else identical:
same acts, same attitudes, same powers over others.

**Stage 92 had quietly built the power in.** Its rules gave everyone the power to promise at all times
(97.THM0). Remove that rule and nothing ever binds anyone, from an empty start (97.THM2–3).

**Does that collapse T_S into T_N? No (97.THM4).** The difference between the two theories was
mis-stated. It concerns **obligations**, not **rules**.
- An unchosen *rule* that lets each person bind **themselves** is compatible with T_S: every
  obligation it produces still comes from the bearer's own act.
- What T_S excludes is unchosen *obligations*, and unchosen powers to bind **others** (97.CEX1–2).

So the fork is really two questions:
- **Which obligations exist without being created?** This is T_N proper.
- **Which enabling rules exist without being created?** T_S needs at least one, and it must be
  self-directed.

**T_S without a first moment (97.THM5).** T_S can be stated as "**every obligation was, at some
earlier time, absent, and came into being by its bearer's promise**". This needs a beginning for each
**obligation**, not for the **relationship**.
- A relationship that has always existed, with obligations at every time, can satisfy it, as long as
  each obligation started somewhere (97.CEX7).
- An obligation present at **all** times is exactly the T_N case (97.THM6).
- The tempting weaker version, "for every obligation there was some earlier promise", is vacuous. It
  can hold or fail on identical states depending only on how the act record is described (97.CEX6).
  The backward regress is vicious for that version and excluded by the strong one.

**Can the power to promise be grounded in something else? (97.THM7–9, CEX9–10).**
- **Conferral** ("someone gave me the power") moves the question up one level, to whoever had the
  power to confer.
- **Convention** ("we all adopted the practice") works only through a bridge rule saying "once
  everyone has adopted it, everyone holds the power". That rule is not derivable from the acts and
  attitudes. If adoption itself needs the power, it is circular and nothing ever happens.
- So every route ends in **one explicit unconferred element**: a power at the start (of some order),
  or a bridge in the rules. It is now kept explicitly. No ultimate justification is attempted.

**What kind of necessity this is (97.PHIL2).** "Without some unconferred element nothing binds"
holds in models where **every change in obligations is the use of a power someone holds**. A theory
on which a promise binds by its very nature rejects that law. So this is a mathematical necessity
**within the model**, not a philosophical necessity.

---

**97.DEF1.**
- `CanR E s a`, `stepR`, `runR ac E R0 h`: 92's law with the self-binding rule `E : ℕ → Set ι` (who
  may bind themselves at t) made explicit. `blk E a` turns a blocked self-binding act into noop.
- `TSR`: T_S read on the attempted history.
- On ℤ:
  - `ZTraj E R h`: R(t+1) = stepR (E t) (R t) (h t) for all t ∈ ℤ.
  - `TSweak`: every duty is self-sourced, with some earlier promise of its content.
  - `Originates h R t b s`: b is absent at s, h s is the bearer's promise, and b is present on (s, t].
  - `TSorig`: every duty has an originating act.
  - `ObWF`: each duty was absent at some earlier time.
- **Grounding model** `GSt`/`GAct`/`grun cv adN`:
  - `conf` (second-order power) and `sp` (holders of the first-order power);
  - `ad` (adoption attitudes);
  - acts: promise, grant, adopt;
  - `cv` (the bridge) and `adN` (the circular reading).

*Free:* E, R0, h, conf, cv, adN. *Derived:* runs, TS notions, origination.

**97.THM0 (`runR_univ`) [by construction].** 92's law is `runR` with E = univ. ✓L

**97.THM1 (`self_duty_needs_both`) [general].** From a duty-free start with ac = false, a self-duty
at t requires an earlier promise of it by a holder of E. ✓L

**97.CEX3 (`rule_padoa`) [model; nearly by construction].** Same start, history, powers and
attitudes. With the rule the promise binds; without it, never. ✓L

**97.CEX4 (`power_without_act`) [immediate].** ✓L

**97.THM2 (`runR_inert`), 97.THM3 (`generative_iff`) [general].** With E empty throughout, nothing
arises from empty. A duty is reachable iff E is somewhere non-empty (K non-empty). ✓L

**97.THM4 (`tsR_iff_clean`) [general].** For **every** rule E: T_S holds for all histories iff
R0 has no duties and no powers. E does not enter the criterion. ✓L

**97.CEX1 (`rule_not_obligation`), 97.CEX2 (`natural_power_any_rule`) [model].** Under the same
unconferred rule, the empty start is T_S and a start with a duty is not. An unconferred power over
another breaks T_S under every E. ✓L

**97.THM5 (`tsorig_iff`, `originates_holder`) [general, substantive].** On any ℤ-trajectory, TSorig ⇔
ObWF ∧ every duty self-sourced. The originating actor holds E then. ✓L

**97.THM6 (`beginningless_not_orig`) [immediate].** ✓L

**97.CEX5 (`z_coherent`), 97.CEX7 (`old_relationship`) [models on ℤ].** Coherent; the second has no
duty-free beginning. ✓L

**97.CEX6 (`regress_idle`) [model].** The constant state is a trajectory for "promise at every time"
and for "never act". TSweak differs between them; TSorig and ObWF fail. ✓L

**97.CEX8 (`tn_on_Z`) [immediate].** ✓L

**97.THM7 (`g_inert`, `no_bootstrap`) [general; second immediate].** With no conferring power and no
first-order power, and either no bridge or the circular one, no one ever holds the power. ✓L

**97.CEX9 (`bridge_padoa`) [model].** Same acts, attitudes and second-order powers. The non-circular
bridge yields a duty; no bridge or the circular one never does. ✓L

**97.CEX10 (`grant_derives`) [model].** ✓L

**97.THM8 (`g_duty_source`), 97.THM9 (`g_power_source`) [general].** ✓L
- A duty always traces to the bearer's promise made while holding the power.
- A power not held at the start traces to a grant, or to the bridge firing.

**97.PHIL1 (verdict).**
- The binding power is **not derivable from acts and attitudes** (CEX3, CEX9). It is derivable from
  other normative structure (conferral, bridge), but every route ends in one unconferred element, now
  explicit.
- T_S needs a self-directed unconferred **rule**. It excludes unconferred **obligations** and
  unconferred powers over others.
- T_S without a first moment is coherent, given well-foundedness per obligation.

**97.PHIL2.** These necessities hold within models where every normative change exercises a held
power. That is a modelling law, which a theory of intrinsically binding promises rejects.

**Dependence (the full list is in the agent's record; summary).**
- **Hold under every rule:** `ts_traced`, `ts92_iff_clean`, `indep_persists`, `immunity_preserved`,
  `run_local`, `tn_natural_power`, and Unify's TS implications, exit, revocation and acceptance
  results.
- **Depend on the rule** (each fails when no one may bind themselves; `witnesses_need_rule`):
  `ts_reachable_iff` (⇐), `exit_padoa`, `acceptance_padoa`, `tnPower_reachable`, `vts_reachable_iff`
  (⇐), `vow_reachable`, the binding half of `procedure_padoa`, and `reachability_is_tag`.

*[REV pointers: 67 and 92 (T_S restated as two questions), 69 (T_S on ℤ is coherent per obligation),
94.F2 (answered).]*

*Standing check.*
- **By construction or immediate:** THM0, CEX3 and CEX9 (nearly), CEX4, THM6, CEX8, `no_bootstrap`.
- **Substance:** THM4, THM5, THM7–9.
- **(f):** each criterion holds and fails somewhere.
- **Doubts:**
  - 92's `Traced` treats an unconferred self-power over a procedure as non-T_S, so THM4's line falls
    between self-binding **acts** and **procedure** powers;
  - the ℤ results are discrete and cover promises only; on dense time a "last absence" may not exist;
  - the grounding model has no withdrawal of grants and no third-order power;
  - one E covers promise, accept and acceptDec together;
  - "own act" is still a provenance label not yet linked to the choice structure (challenge item 8).

*[REV 103 (audit-102 A3, A11): the binding rule is needed for obligations that **arise from acts** (all of
T_S; the act-generated part of T_N). T_N's uncreated obligations bind without it
(`indep_persists_anyRule`, the empty rule included). PHIL1's "every route ends in one unconferred
element" holds within PHIL2's modelling law and for the conferral and convention routes modelled; in
Lean it rests on `g_inert` (one grounding model) and on the immediate `no_bootstrap`. THM4: T_S also
excludes uncreated self-procedure powers.]*
