# 76 — Exactly where an even-handed rule is impossible (75.OPEN1)

*Stage 76. Date: 2026-12-10. Structural mathematics of rules (09, 17, 75). Lean: `NeutralRules.lean`
(layer 1, derived: no new primitive).*

## Plain-language summary

Stage 75 showed that a rule naming a single required outcome from people's attitudes cannot treat
outcomes even-handedly ("neutrally"). This stage finds **exactly where** the trouble lies.

A **symmetry** of a situation is a relabelling of the outcomes that leaves everyone's will looking
exactly the same. For example, if two people are both indifferent between noon and one o'clock,
swapping noon and one is a symmetry.

**The result (76.THM3).** Take any range of situations that is closed under relabelling. An
even-handed rule naming one outcome exists for that range **exactly when** every situation in it
has at least one outcome that all its symmetries leave in place.
- Where everyone is indifferent between two outcomes, nothing is left in place. So no even-handed
  rule covers that situation. This is 17.THM1 and 75.THM1 again.
- Where every party wills exactly one outcome, the outcome some fixed party wills is always left in
  place. So an even-handed rule exists there (76.EX1). It is "follow party i₀", which is not
  anonymous. With two parties and two outcomes, 10.THM8 shows no rule there is both even-handed and
  anonymous.

**So the asymmetry 75 found unavoidable is needed exactly at the situations whose symmetries move
every outcome. Elsewhere it is not.** This answers 75.OPEN1. "Confined to ties" is right, once "tie"
is read precisely as "a situation whose symmetries leave no outcome in place".

---

**76.DEF1.**
- Relabellings σ of outcomes act on profiles: (σ·P)_i = σ(P_i).
- A domain D of profiles is **closed** if σ·P ∈ D whenever P ∈ D.
- f is **neutral on D** if f(σ·P) = σ(f P) for P ∈ D.
- P **has a fixed outcome** if some x has σx = x for every σ with σ·P = P.

*Free:* D and f. *Derived:* symmetries and orbits.

**76.THM1 (`fixed_of_neutral`, `fixed_of_neutralOn`) [general; immediate].** A rule's value at P,
if it is neutral at P, is fixed by every symmetry of P. ✓L

**76.THM2 (`neutral_exists_of_fixed`) [general].** On a closed domain, if every profile has a fixed
outcome, a rule neutral on the domain exists. ✓L
*Construction:*
- choose a representative of each orbit, and a fixed outcome for it;
- transport that outcome along the relabelling that carries the representative to the profile.

The choice of relabelling does not matter, because two such relabellings differ by a symmetry of the
representative, which fixes the chosen outcome. This uses the axiom of choice.

**76.THM3 (`neutral_exists_iff`) [general].** On a closed domain, a neutral determinate rule exists
iff every profile has a fixed outcome. ✓L (`neutralOn_univ`: on the full domain, this is 09.DEF5's
neutrality.)

**76.COR1 (`indifference_no_fixed`) [general].** With two or more outcomes, the all-indifferent
profile has no fixed outcome. So on any domain containing it there is no neutral determinate rule
(17.THM1 recovered). ✓L

**76.EX1 (`decided_closed`, `decided_neutral_exists`) [general, non-vacuous].** Decided profiles
(each party wills exactly one outcome) form a closed domain, and a neutral rule exists on it. ✓L

**76.ARG1 (relation to 75 and to anchors).**
- 75 said an anchoring standard must contain a preference among outcomes that the attitudes do not
  supply.
- 76 says where that preference **must act**: exactly at profiles whose symmetries leave no outcome
  in place. Everywhere else, an even-handed rule can make the choice.
- This parallels 26.THM5, where a leader's authority is confined to what the parties left open. Here
  the "outcome-asymmetry" of T_N, or the source-asymmetry of T_S, is needed only where the
  attitudes' own symmetries leave the choice open. *[REV 83.REV10: wrong for T_S. 76 concerns
  outcome symmetries only: ({x},{y}) has fixed outcomes yet admits no rule both neutral and anonymous
  (10.THM8), and EX1's rule is itself a party asymmetry. The party (T_S) version needs the joint
  symmetry group (ARG2), argued only. Also "elsewhere it is not" is per domain.]*

**76.ARG2 (scope).**
- The result is about **determinate** rules on profiles of wills.
- Set-valued rules are always possible: `agreementSet` is neutral and anonymous (26.THM2).
- Combining neutrality with anonymity needs the joint symmetry group (relabelling parties and
  outcomes together). Then the same proof gives: a rule both anonymous and neutral on a domain
  closed under both relabellings exists iff each profile's joint symmetries fix some outcome. Argued
  only (the construction is identical), not ✓L. 10.THM8 is the case P = ({x}, {y}), where swapping
  both moves every outcome.

*Standing check.*
- **Immediate:** THM1.
- **Hypotheses:** closed domain; X non-empty; choice.
- **Non-vacuity:** EX1, and COR1 for the obstruction.
