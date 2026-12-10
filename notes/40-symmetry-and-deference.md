# 40 — Symmetry rules out leadership by deference too

*Stage 40. Date: 2026-12-10.*

## Plain-language summary

Stage 09 proved that a rule treating every party alike (anonymous) can have no leader: if one party's
will can make a difference, every party's can. Stage 39 found a second kind of leadership: by
**deference**, where followers' wills are copied from the leader's. That kind lives in the
relationship, not in the rule, and it exists even under the even-handed rule "take what everyone
accepts" (39.THM1(c)). So does stage 09's result fail for it?

**No, in the right form.** Leadership by deference survives an even-handed rule only because the
**dependence** is lopsided: Ben copies Ann, and Ann does not copy Ben. If the pattern of who depends
on whom is itself symmetric between two free parties, and the rule is even-handed, then they make a
difference together or not at all. Neither is a leader. Machine-checked.

So in both kinds of leadership, the leader is **made** by an asymmetry:
- **direct leadership:** asymmetry in the rule (09.THM3);
- **leadership by deference:** asymmetry in the relationships (this stage).

*Example* (corrected in 47.REV1): two friends each have a younger sibling who copies them. The
pattern is symmetric (swap the friends and their siblings), so neither friend leads, even though
each friend's will moves two people. If instead one friend also copies the other, the pattern is
lopsided, and the one copied leads.

---

## 1. Result

Setting (39.DEF1): the free parties F have wills w; a map gen produces the full profile (deferring
parties' wills are computed from those they defer to); f is a rule on profiles.

**40.DEF1 (symmetric dependence).** A permutation σ of the free parties is a *symmetry of the
dependence structure* if relabelling the free wills by σ relabels the generated profile by some
permutation τ of all parties: gen(w ∘ σ) = gen(w) ∘ τ, with **one** τ for every w (as in Lean;
47.REV1).

**40.THM1 (`total_differenceMaker_symm`) [general].** If f is anonymous and σ is a symmetry of the
dependence structure, then i is a total difference-maker ⇒ σ⁻¹(i) is one.
*Proof:* the proof of 09.THM3, with the free wills in place of the profile. Take the witnesses w, w′
for i and compose with σ. They then differ only at σ⁻¹(i), and the generated profiles are relabellings
of the old ones, so anonymity keeps the results different. ∎ ✓L

**40.COR1 (`no_total_leader_of_symmetric`) [general].** If the symmetries reach every free party from
every other, and there are at least two free parties, then no party is the **sole** total
difference-maker. There is no leader by deference. ✓L

## 2. What this shows

**40.ARG1.** 09.THM3 and 40.THM1 together say that, under an anonymous rule, a leader of either kind
requires a **failure of symmetry**: in the rule (direct), or in the dependence structure (by
deference). Leadership is never produced by the agreement set alone. This extends 09's conclusion
("leadership is a failure of anonymity in difference-making") to relationships.

**40.ARG2 (boundaries).**
- **One free party** (39.THM1(c)): Ann is the only free party, so the symmetry condition is vacuous,
  and she is the leader. Asymmetry here is "Ben has no will of his own on this matter".
- **Mutual deference** (each copies the other): no free party at all. Then nothing is a total
  difference-maker, and the content must come from elsewhere. This is 10.THM2 (mutual authority is
  committed sameness, content anchored elsewhere) again.
- **Several followers of one leader**: the followers are not free, so the leader stays sole.
  Symmetry among the followers is irrelevant.

## 3. Audit

- **Restatement?** The proof is 09.THM3's. The content is that the same proof goes through for
  total difference-making, with symmetry of the dependence structure taking the role of the profile's
  symmetry.
- **Hypothesis strength:** "symmetries reach every free party" is transitivity of the symmetry group
  on F. It is stated as a hypothesis, not assumed.

## 4. Revisions

- **40.REV1 (of 39.OPEN1):** answered (THM1, COR1).

## 5. Open questions

- *(Answered yes in 55.THM1.)* **40.OPEN1** With partial symmetry (orbits of the symmetry group), total difference-makers come in
  whole orbits. Can a leader by deference exist inside an orbit of size one while other orbits have
  several members? (Expected yes. A sole leader is exactly a singleton orbit that makes a difference,
  with no other orbit doing so.)
