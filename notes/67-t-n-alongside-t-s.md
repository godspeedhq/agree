# 67 — Obligations not created by commitment (T_N alongside T_S)

*Stage 67. Date: 2026-12-10. The user's instruction after 66: examine T_N while keeping T_S as a
separately identifiable model; privilege neither; keep the representation of a normative property
apart from its justification. Forgiveness stays deferred.*

## Plain-language summary

Since stage 08 the log has kept two views apart:
- **T_S:** every obligation comes from a commitment someone made.
- **T_N:** some obligations, or entitlements, exist that no commitment created.

This stage builds one model that contains both. In it, a party's obligations are the commitment-made
ones **plus** a further set of "independent" ones. T_S is exactly the case where that further set is
empty.

**What this does not show.** The model can **represent** independent obligations. It does not show
that any exist, or that they are good, or where they would come from. Writing down a set labelled
"obligations" is not evidence of objective goodness (67.PHIL1).

**What follows:**

1. **Under T_S, every obligation needs the party's own act.** You are bound only if you committed
   (67.THM1). Under T_N, you can be bound without having agreed to anything (67.THM2).
2. **Independent obligations are a genuinely new ingredient, if there are any.** Two situations can
   be identical in everything else (the choices, the promise and its content) and still differ in
   obligations (67.THM2). So they cannot be defined from the rest. *[REV 74.REV2: from acts and promises,
   in this model, by construction. A reductive T_N (§3(a)) could define them from wills or evaluations.]*
   This settles their **status** if
   they exist. It does not settle **whether** they exist.
3. **When a promise conflicts with an independent obligation**, there are two readings, and both are
   modelled:
   - **Dilemma reading:** both stand, and whatever the party does, it fails one of them (67.THM3).
   - **Priority reading:** a promise that conflicts is not valid. Then a person can promise and yet
     not entitle the other to rely on it (67.THM4). Under T_S that cannot happen except when the
     promise cannot be kept. *[REV 74.REV6: under 60.DEF1 even an unkeepable promise entitles. The
     priority reading revises entitlement under T_S as well.]*
4. **Independent obligations settle networks of conditional promises.** An independent obligation
   to perform acts like an unconditional promise in stage 66: it can stop a group from collapsing
   together (67.THM5). *[REV 74.REV5: if parties comply, i.e. act exactly as bound. Under the dilemma
   reading a party may be unable to. THM5 and THM6 are immediate from 66.THM1 and from
   `Set.Nonempty.subset_singleton_iff`.]*
5. **A shared standard forces agreement only if it is determinate.** If everyone must keep within
   one exact outcome, their wills coincide (67.THM6). If the standard leaves room ("choose 0 or 1"),
   compliant parties can still disagree completely (67.CEX1). This is stage 08's anchor point again:
   content must be fixed by something, and a vague shared standard does not fix it.

*Example.* Ann promised Ben to keep a secret. Suppose (T_N) there is also an obligation, which no
one promised, to warn Cara of a danger, and the only way to warn her reveals the secret.
- On the dilemma reading, Ann fails something whatever she does.
- On the priority reading, her promise was never valid on this point, and Ben was never entitled to
  rely on it here, though he may not know that.
- Under T_S there is no obligation to warn Cara unless Ann promised it.

*Standing check (64.ARG1).*
- **Free:** the independent obligations (by design, the point of the model); the acts; the promise
  and its content.
- **Derived:** the total obligations, validity, dilemma, and network consistency.

---

## 1. The model

**67.DEF1 (`NormModel`).** One party i at one moment:
- `acts`: the cells i can choose;
- `promised`: whether i performed a committing act (a promise to j, 60.DEF2);
- `content`: what was promised;
- `indep`: i's **independent** obligations, not created by any act of i.

Derived:
- oblC = {content} if promised, else ∅ (commitment-derived);
- obl = oblC ∪ indep (all obligations).

**T_S** is indep = ∅. **T_N** permits indep ≠ ∅.

**67.DEF2 (two sources, distinguished).** An obligation is **commitment-derived** if it would be
absent had i not made the committing act. It is **independent** if it is present whatever i's
committing acts. The model's two components realise exactly these. *[REV 74.REV3: are **intended** to
realise these. A single `NormModel` has no counterfactual, so nothing in it stops `indep` varying with
`promised`. And "consent" throughout 67 means "a committing act": a coerced promise is a committing act.]*

## 2. Results (✓L, `Obligation.lean`)

**67.THM1 (`ts_obligations`) [general; immediate from definitions, 74.REV5].** Under T_S: obl = oblC, and every obligation requires
`promised`. T_S is recovered exactly, as the special case. ✓L

**67.THM2 (`indep_not_determined`) [model].**
- m₁ and m₂ agree on acts, the committing act and its content, and differ in obligations.
- In m₂, i has an obligation with no committing act.

Two things follow:
- (a) the independent component is **not definable** from the other components (Padoa, 25);
- (b) under T_N, obligation can exist **without consent**. ✓L

*Scope.* The other components here are acts and promises. The rest of the core (information,
preference, will) does not appear in the model at all. So independence from knowledge, recognition
and preference holds **by construction**. Whether a T_N theory should require such links is a
modelling choice (§4).

**67.THM3 (`dilemma`) [general].** If i promised, has an independent obligation ψ, and no available
act guarantees both, then on the dilemma reading every available act violates some obligation. ✓L

**67.THM4 (`valid_ts`, `promise_without_entitlement`) [general; model].** *[REV 87.CEX5: in this
witness the promisor stays bound (content ∈ obl) while not entitling, so correlativity fails under the
priority reading unless it also voids the obligation; 87.Q3.]*
- *Priority reading:* a commitment is valid iff some available act keeps it while meeting every
  independent obligation.
- Under T_S, validity is "promised and keepable".
- Under T_N, there is a model where i promised and the promise is invalid. So i promised without
  entitling j. ✓L

**67.THM5 (`indep_settles`, `all_indep_settles`) [general].** In a network of conditional covenants
(66), treat an independent obligation to perform like an unconditional commitment.
- The network is determinate iff no self-supporting group remains among parties with neither.
- If everyone has such an obligation, "everyone performs" is the only consistent state. ✓L

**67.THM6 (`determinate_standard_forces`) [general].** If every non-empty will complies with a shared
obligation whose content is one outcome, all wills equal that outcome. ✓L
**67.CEX1 (`indeterminate_standard`) [model].** Two wills both comply with "choose 0 or 1" and are
disjoint. ✓L

## 3. The user's questions

**(a) Minimal structure for obligations not from commitment.** One further component: an assignment
of obligations to parties, not generated by their acts (THM2).
- Its necessity, **if** T_N obligations exist, is shown by the Padoa pair.
- Nothing shows they exist (67.PHIL1).
- A **reductive** T_N is also possible: independent obligations **defined** from existing structure
  by a fixed rule, e.g. "do not prevent what all others will" from wills (P4a), or a rule from others'
  evaluations (P4b). That needs no new primitive, only a bridge principle. The **primitive** and
  **reductive** variants are both kept (67.OPEN1).

**(b) T_S as a special case.** Exactly: indep = ∅ (THM1).

**(c) Commitment-derived vs independent.** By counterfactual dependence on i's committing act
(DEF2).

**(d) Obligation without knowledge, recognition, preference or consent.**
- Under T_S, obligation needs consent: a committing act (THM1). It does not need knowledge (60.THM3)
  or preference (20: commitment against preference is restraint).
- Under T_N in this model, all four are absent by construction (THM2 scope).
- A **recognition-dependent T_N**, where an independent obligation exists only if i can know it,
  makes independent obligations measurable for i's information. Then i always knows them (60.THM9).
  This is a variant, not a result about T_N as such.

**(e) Conflicts.** Dilemma (THM3) and priority (THM4) are both modelled, and neither is chosen. They
differ on whether violation is inevitable, and on whether j was entitled.

**(f) Which theorems survive under T_N.**
- **Structural theorems (00–58, 61–62, 66's fixed-point result, 63):** these do not mention
  obligation. *[REV 74.REV4: wrong as stated. 07, 26, 29, 58 and 66 are about commitment or
  obligation. Correct claim: every earlier theorem survives **about commitment-derived obligation**
  (conservativity). Whether one holds for **total** obligation (oblC ∪ indep) must be checked case by
  case; 66 → 67.THM5 is one such check.]* Adding an unconstrained component is a conservative extension, so they survive
  unchanged. *(Argued: the standard fact that a new symbol with no new axioms adds no theorems in the
  old vocabulary. Not machine-checked as a meta-theorem.)*
- **60.THM1, THM2, THM9:** unchanged; they do not depend on the source of obligation.
- **60.DEF1 entitlement:** under T_N it can exist without a promise. 60.THM5's "justified ⇒
  entitled" survives; "entitled ⇒ promised" does not.
- **60.THM3:** survives and extends. Under the priority reading, j's entitlement depends on
  independent obligations j may not observe. j knows its entitlement iff validity is measurable for
  j's information (60.THM9 instance).
- **65, 66:** survive; THM5 extends them.
- **58.THM7–8 (joint keepability ⇔ realisability):** survive for commitments. But T_N adds
  **normative** conflicts (THM3) that arise even when every plan is realisable. These differ from
  58.CEX3's conflict "through the world".
- **29.ARG1 ("ought implies can" not adopted):** under the dilemma reading, ought exceeds can
  whenever THM3's hypothesis holds.

**(g) Can the core accommodate T_N unchanged?** Yes, as an **optional extension**:
- one new component, with no change to any existing structure, and conservative;
- unless **bridge principles** are added (compliance, recognition, priority). Each bridge principle is
  a further assumption, and results using one say so: THM4 uses priority; THM6 uses compliance.

## 4. Representation vs justification

**67.PHIL1.**
- The model shows what follows **if** a party has obligations it did not create. It says nothing
  about **whether** such obligations exist, what grounds them, or whether they track any good.
- In particular, THM6 shows that a **determinate** shared standard plus compliance forces agreement.
  That is a fact about determinate standards. It is not an argument that there is one, nor that
  agreement among the motivating relationships rests on one.
- The anchor list of 09.REV2 already included "a shared standard". 67 makes precise what such an
  anchor must be like (determinate) to do the work. Its existence stays open.

**67.ARG1 (neither view privileged).**
- T_S and T_N are both live, as nested models: T_S is the special case indep = ∅.
- Each theorem above is labelled with the reading it uses (dilemma, priority, compliance,
  recognition).
- No result here prefers either view.

## 5. Open

- **67.OPEN1 (reductive T_N).** *([REV] answered for the anchoring role in 75: a determinate rule is never neutral.)* Which fixed rules from existing structure (wills, evaluations,
  capabilities) yield independent obligations with reasonable properties? Is there an impossibility,
  in the style of 10.THM8, for rules that are neutral, anonymous and always determinate?
- **67.OPEN2 (entitlement without promise).** *([REV] answered in 87.PHIL3.)* Under T_N, what structure gives j an entitlement
  against i that i never granted? Is it the same component as i's independent obligation, read as
  directed (a correlative), or a further one?
- **67.OPEN3 (many parties).** *([REV] answered in 72: it is agreement's local-vs-collective question; scope, not source, decides.)* With many parties, independent obligations to different parties can
  conflict among themselves. Characterise when a family of independent obligations is jointly
  satisfiable (cf. 58.THM7, 41 for the local-vs-collective form).

*[REV 86.ARG1: "T_N" here means independent obligation, T_N(obl). 08.ARG6's T_N is objective good,
T_N(good). They are different components; see 86.]*

*[REV 97.PHIL1: the T_S/T_N fork is two questions: which obligations exist uncreated (T_N proper), and
which enabling rules exist uncreated (T_S needs at least one self-directed rule).]*
