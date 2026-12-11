# 89 — Covenants that bind a relationship; binding without acceptance

*Stage 89. Date: 2026-12-11. These are the user's questions after 87 (86.Q1 and 86.Q2), answered
mathematically. Both forks are kept: the results are conditional, and no fork is chosen. Work by an
independent research agent; I scrutinised it before admitting it. Lean: `Collective.lean` (layer 2).
All models are two-party with Bool acts, except the three-party majority example.*

## Plain-language summary

**(a) Can "we'll match" be a real covenant when neither person can guarantee it alone?**

**Yes, consistently, and the mathematics shows what kind of thing it is.**
- **The covenant binds the pair.** Only the pair together can bring about "we match", and only the
  pair can be committed to it (89.THM1–2). So the covenant binds the **relationship**. Its failure is
  a failure of the relationship, and on its own it names no one to blame (89.CEX2).
- **Individual duties come from adding a way of doing it.** Take a convention ("we both wear red"),
  or a procedure ("Ann says her colour first; she sticks to it; Ben follows"). Then each person has
  duties about their **own** acts: announce, don't deviate, follow. Meeting all of them guarantees the
  match (89.THM6). Every failure is then someone's (89.THM8).
- **The covenant does not fix the procedure.** Several procedures implement the same covenant, and
  the covenant alone forbids no particular act (89.THM4, THM9). Who is to blame for a given mismatch
  depends on which procedure was adopted. Under "both red", Ben in blue is at fault. Under "both
  blue", Ann in red is (89.CEX1).
- **Failure and fault come apart both ways.**
  - The covenant can fail with no one at fault, if the duties were too weak (89.CEX2).
  - Both can break their duties while the covenant is kept: under "both red", both wearing blue still
    matches (89.CEX3).

**(b) Can a shared will bind someone who hasn't accepted it?**

Four things are kept apart: whether an obligation **exists**, whether it is **recognised**, whether
it is **accepted**, and where its **authority** comes from. All eight combinations of existing,
recognised and accepted occur (89.THM10).
- **Others' shared will alone never binds anyone,** under either theory. *[REV 91.REV5: by
  stipulation of which sources count (the `Legit` table omits it), not a finding. Recognition and
  acceptance are not inputs to `Binding`, so THM10's "all eight combinations" cannot fail.]* Pressing it on someone is
  imposition, even when they recognise it (89.THM12).
- **Under T_S** (obligations only from one's own commitments), binding needs some prior act of one's
  own, though not acceptance of **this** obligation (89.THM11). That act can be a promise, joining a
  relationship, or accepting a procedure.
  - Accepting a procedure binds one to its later decisions within its scope, even when one voted
    against them (89.THM14).
  - Decisions outside the scope don't bind (89 `scope_matters`).
  - If instead every decision had to be accepted separately, the procedure would be mere unanimity
    (89.THM13).
- **Under T_N(obl),** an unchosen relationship or membership can also bind, as an independent
  obligation (89.CEX5).
- **Coercion is relative to the theory.** It is pressure with no source the theory counts as
  legitimate. The same enforced independent duty is coercion under T_S and legitimate under T_N
  (89.CEX6).
- **Unity does not need T_N.***[REV 91.REV6–7: conditional on accepting a procedure
  being a committing act (89.OPEN1), which the model stipulates; and given that all accepted. THM15 is
  immediate.]*  Every member is bound by every in-scope decision iff every member
  accepted the procedure (89.THM15).

*[REV 91.REV8: "exactly when" overstated; the Lean does
not connect part (a)'s duties to (b)'s sources; read "for example when", argued.]* The two halves meet. The individual duties of (a) bind individuals under T_S exactly when the
procedure of (a) was accepted: the "procedure" source of (b).

---

**89.DEF1.**
- **Capability.** `CanA φ` / `CanB φ`: one party can secure φ alone. `CanAB φ`: some joint outcome is
  in φ.
- **Commitment by bearer.** `Bearer` = A | B | AB, with commitment as will ⊆ φ. The pair's will is
  `link`.
- **Failure and culpability.** `Fails φ x`: outcome x misses φ. `CulpA D x`: A's act is outside A's
  duty under assignment D.
- **Implementation.** `Implements φ D`: the duties are satisfiable and jointly guarantee φ. `DerivA`:
  the acts some implementation assigns to A.
- **Communication game.** A announces (or stays silent) and acts; B sees the announcement and acts.
  The duties are `Announce`, `Honest` and `Follow`.
- **Sources (`Src`).** promise | procedure | joined | indep | othersWill | force. `Legit T`:
  - under T_S, the sources tracing to the bound party's own committing act;
  - under T_N(obl), those plus `indep`.
- **States.** `Binding` (exists): some present, legitimate source. `Imposed`: others' will or force is
  present and nothing binds. `Rec` records present, recognised and accepted.
- **Procedure.** `Proc` has a rule and a scope. `BoundPrior`: accepted the procedure ∧ the output is
  in scope. `BoundEach`: accepts this output.

*Free:* duties, protocol, link, sources present, recognition, acceptance, procedure rule and scope.
*Derived:* everything else.

**(a)**

**89.THM1 (`diag_collective_not_individual`, `capability_f`).** The pair can realise diag; neither
alone can. ✓L

**89.THM2 (`only_pair_commits`, `pair_commit_f`).** With non-empty role wills, only the pair is
committed to diag. ✓L

**89.THM3 (`implements_diag_conv`) [substance].** Without communication, the implementations of diag
are exactly the conventions "both do v". These treat the parties alike but not the outcomes
(cf. 26.THM5). ✓L

**89.THM4 (`derivA_diag`, `derivA_point`).** ✓L
- The covenant alone requires no particular act (DerivA = univ).
- A point covenant does restrict A's act.

**89.THM5 (`implements_attributable`) [immediate].** If the duties implement φ, every failure has a
culprit. ✓L

**89.CEX1 (`culprit_padoa`) [model].** Same covenant and same outcome; the culprit differs with the
convention. ✓L

**89.CEX2 (`failure_without_culpability`) [model].** If the duties are too weak, the covenant can
fail with no culprit. ✓L

**89.CEX3 (`violation_without_failure`) [model].** Both violate their duties, yet the covenant is
kept. ✓L

**89.THM6 (`duties_guarantee`, `duties_satisfiable`, `announce_needed`, `honest_needed`,
`follow_needed`).** Announce ∧ Honest ∧ Follow guarantees the match. The duties are satisfiable, and
each is necessary. ✓L

**89.THM7 (`announcer_duties_iff`, `follower_duty_iff`) [substance].** ✓L
- A's duties hold iff A secures the match against every follower.
- B's duty holds iff B secures it against every honest announcer.

**89.THM8 (`comm_attributable`).** Under the communication protocol, every failure violates an
individual duty. ✓L

**89.CEX4 (`comm_culprit_padoa`) [model].** The same mismatched outcome arises from A's dishonesty in
one profile and from B's not following in another. ✓L So the outcome alone does not fix the culprit;
the profile does.

**89.THM9 (`comm_every_strategy_completable`, `comm_alt_implementation`).** Even with communication,
the covenant forbids no strategy, and other protocols implement it. ✓L

**(b)**

**89.THM10 (`existence_recognition_acceptance`) [model; by construction].** Under T_S, all 8
combinations of binding, recognised and accepted occur. ✓L

**89.THM11 (`ts_binding_traces`, `ts_le_tn`) [immediate].** ✓L
- T_S binding traces to a prior act of the bound party.
- T_S binding implies T_N binding.

**89.THM12 (`others_will_never_source`, `others_will_imposed`) [by construction].** Others' shared
will is never a source. Present alone, it is imposition under both theories. ✓L

**89.CEX5 (`tn_binds_without_act`) [model].** An independent obligation binds under T_N with no act
of the party, and not under T_S. ✓L

**89.CEX6 (`classification_splits`) [model].** The same enforced duty is coercion under T_S and
legitimate under T_N. ✓L

**89.THM13 (`per_decision_is_unanimity`) [immediate].** Per-decision acceptance makes a procedure
unanimity. ✓L

**89.THM14 (`prior_binds_dissenter`, `scope_matters`, `prior_needs_acceptance`) [model, three
parties].** ✓L
- Under majority rule, the dissenter is bound by prior acceptance.
- Out-of-scope outputs don't bind.
- In-scope outputs bind without acceptance of that output.

**89.THM15 (`unity_iff_all_accepted`, `authority_binds`).** Every member is bound to every in-scope
output iff all accepted the procedure. 26's authority is the procedure "the leader's vote". ✓L

**89.PHIL1 (on 86.Q1, conditional).**
- **Without more,** a linking covenant is a genuine commitment whose bearer is the pair. Its
  capability, failure and responsibility are all **collective**.
- **With an adopted protocol,** it generates individually actionable duties about one's own acts:
  preparation, communication, cooperation, restraint. Responsibility then becomes individually
  attributable relative to the protocol.
- **The protocol is a further datum.** It is not fixed by the covenant.
- The user's inclination is thus consistent and precise: the inability to name a breaker does not
  imply there is no covenant.

**89.PHIL2 (on 86.Q2, conditional).**
- **Binding without acceptance of the particular obligation:**
  - is available under T_S via prior acceptance of a procedure or relationship;
  - is available under T_N(obl) also via unchosen relationships.
- **Never** from others' will alone.
- **Unity of binding:** T_S suffices when all accepted the procedure. T_N is needed only for members
  who never performed any committing act.

**89.PHIL3 (error vs breach, partial).**
- A failure of the covenant is **collective breach** only relative to the pair's commitment.
- An individual act is a **breach of duty** only relative to an adopted protocol.

Stage 88 treats the full four-way distinction.

*Standing check.*
- **Immediate:** THM5, THM11, THM13 and `authority_binds`.
- **By construction:** the `Legit` table, THM10 and THM12. The T_S row restates 67.THM1. The T_N row
  stipulates only that `indep` is legitimate. It says nothing about which independent obligations
  exist.
- **Substance:** THM3, THM6–9, THM14–15, CEX1 and CEX4.
- **(f):** each capability, commitment, culpability, derivability, binding and scope criterion has
  holding and failing witnesses.
- **Scope and doubts:**
  - the protocol is asymmetric (A announces first), and simultaneous announcements would need a
    tie-break, which is a role or convention;
  - acceptance is a flag;
  - exit and withdrawal are not modelled;
  - `joined` and `indep` are labels;
  - whether accepting a decision is itself a committing act is open (89.OPEN1).

**89.OPEN1.** Is accepting a decision a committing act (a T_S source), given 58's separation of will
from commitment?

**89.OPEN2.** Exit and withdrawal from a procedure. When does withdrawal end binding to later
outputs? Does it affect outputs already made?

*[REV 92: 89.OPEN1 and 89.OPEN2 investigated (92.CEX4, 92.THM5–6, CEX3).]*

*[REV 94.REV1: accepting a procedure as committing is now an explicit fork `accP` (Unify.lean);
THM15 is its `accP = true` instance.]*
