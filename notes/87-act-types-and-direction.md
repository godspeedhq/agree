# 87 — Must act types be shared? Is "owed to" a primitive? (14.OPEN2, 26.OPEN1, 67.OPEN2)

*Stage 87. Date: 2026-12-10. The last foundational items from the census (79). Work by an
independent research agent; I scrutinised it before admitting it. Lean: `Directed.lean` (layer 2).*

## Plain-language summary

**1. Must "the same act" make sense across people (14.OPEN2)?**
- **Not for agreement.** Overlap, fit and the levels of joint action are unchanged if each person's
  acts are renamed independently (87.THM2). Agreement only needs a common space of **outcomes**.
- **"The same act" has two senses.**
  - **Outcome-sameness:** both bring about the same result. This needs nothing new.
  - **Type-sameness:** each raises **their own** hand. This needs a fixed way of matching one
    person's kinds of act with another's.

  That matching cannot be read off anything else (87.CEX1). Take one person who always does what the
  scenario prompts and another who always does the opposite. Under one matching they never do the
  same act; under the other they always do.
- **The matching cannot be left free either.** If any matching may be chosen, "the same act" collapses
  into "their acts are determined by the same circumstances" (87.THM1).

So shared act types are **extra structure on the outcome space**, needed only for type-sameness and
for wills described as "matching". 14.OPEN2 is **not foundational for agreement**. Act types can stay
local to each agent.

**2. Is "owed to someone" a primitive (26.OPEN1, 67.OPEN2)?**
- **Under T_S** (obligations only from commitment), "owed to j" is exactly "obligation plus the
  addressee of the committing act" (87.THM3). The addressee cannot be recovered from who benefits
  (87.CEX2).
  - *Example:* Ann promises Ben that she will feed Cara's cat. Cara benefits, but Ben is the one owed.
  - A promise can also be made to no one, as a vow.

  So the addressee is a datum of the committing act. This corrects 60.DEF2's "not a new primitive":
  that holds only if act types already carry addressees.
- **Under T_N(obl)** (obligations not made by commitment), direction is likewise a further datum. It
  is not definable from the obligation plus who benefits (87.CEX3). The same independent duty, with
  the same sole beneficiary, can be owed to the beneficiary, to someone else, or to no one.
- **Is entitlement a further component?** Only if some entitlement has no matching directed
  obligation (87.CEX4). If every entitlement is the correlative of a directed obligation (Hohfeld),
  one directed component suffices.
- **A defect found in 67.** Under 67's priority reading, its own witness has the promisor **bound**
  (the promised content is in `obl`) while the promisee is **not entitled** (`¬Valid`). So either the
  priority reading also voids the obligation, or correlativity fails under it (87.CEX5).

---

**87.DEF1.**
- **Sameness under an identification:** `SameAt f s t ω := f (s ω) = t ω`, for a cross-agent
  identification f. `RobustSame` is the same at every scenario. `Codetermined` is equal kernels
  (01.DEF6).
- **`DirModel`** extends 67's `NormModel` with:
  - `addr : Option Ag`, the addressee of the committing act;
  - `dirN`, the direction of an independent obligation;
  - `ben`, the beneficiaries;
  - `observers`;
  - `will`.
- **Owed:** `OwedC j φ` (promised, content φ, addressed to j); `OwedI j φ` (independent and directed
  to j); `Owed` is their disjunction.
- **`EntModel`** adds a free `ent`. `Correlative` means ent = Owed.

*Free:* f, addr, dirN, ben, ent. *Derived:* Owed, obl, SameAt, Codetermined.

**87.THM1 (`same_up_to_identification_iff`, `aspect_sameness_trivial`) [general; second
immediate].** ✓L
- Robust sameness under **some** identification (injective on the types that occur) holds iff the
  agents are co-determined. This assumes the target type is non-empty.
- With free aspect maps, sameness is vacuous.

**87.CEX1 (`identification_padoa`) [model].** s = id and t = not on Bool: the scenarios, kernels and
within-agent types are the same. Under the identification id the two agents never act the same;
under not they always do. ✓L

**87.THM2 (`overlap_invariant`, `fit_invariant`) [general; immediate].** Overlap and fit are invariant
under any relabelling of X applied to all wills, including independent per-agent relabelling. ✓L
The same for J2–J5 is argued.

**87.CEX2' (`matching_not_invariant`) [model].** Relabelling one agent's types turns "we will the
same act" (the diagonal) into its opposite, while overlap is preserved. ✓L

**87.THM3 (`owed_is_obligation`, `ts_owed_iff`, `ts_owed_needs_promise`) [general; immediate].** ✓L
- What is owed is an obligation.
- Under T_S, owed to j ⇔ obligation ∧ addressee j. Nothing is owed without a committing act.

**87.CEX2 (`ts_direction_padoa`, `no_benefit_rule_ts`) [model].** ✓L
- Two T_S models agree on acts, promise, content, beneficiaries, observers (everyone) and wills; they
  differ only in the addressee.
- In one, the promise is owed to k while j is the sole beneficiary.
- A third model has no addressee, so it binds but is owed to no one.
- No rule from beneficiaries yields the addressee.

**87.CEX3 (`tn_direction_padoa`, `no_benefit_rule_tn`) [model].** ✓L
- Under T_N(obl), the models have the same undirected duty and the same sole beneficiary, and no
  promise.
- The duty is owed to the beneficiary in one, to no one in another, and to a non-beneficiary in a
  third.
- No rule from (indep, ben) yields direction.

**87.CEX4 (`ent_further_padoa`) [model; by construction].** *[REV 90.THM4: dissolves; the stray
entitlement is a duty of another bearer. Only orphan claims need a free component.]* If entitlement is free, there is an
entitlement with no matching obligation. ✓L

**87.CEX5 (`priority_gap`) [model].** *[REV 90.THM15: the gap combines the dilemma reading's
obligation with the priority reading's entitlement; each reading alone is correlative.]* In 67's priority witness the content is in `obl` and promised,
yet `¬Valid`: bound without entitling. ✓L

**87.PHIL1 (verdict on 14.OPEN2).**
- It is not foundational for agreement.
- Type-sameness needs a fixed cross-agent identification: an equivalence on the disjoint union of act
  types that is equality within each agent.

**87.PHIL2 (verdict on 26.OPEN1).**
- Under T_S, directedness is commitment plus an addressee map on committing act types:
  `addr : committing types → Agents ∪ {none}`.
- Attribution also presupposes persistence (81).

**87.PHIL3 (verdict on 67.OPEN2).**
- Under T_N(obl), direction is a further datum. The minimal form makes `indep` directed: (content,
  claimant or none).
- Entitlement is then its correlative, unless correlativity is rejected.
- T_S and T_N remain separate: direction comes from `addr` in one and from `dirN` in the other.

**Questions recorded for the user (philosophical commitments, not decided here):**
- **87.Q1 (correlativity).** Must every entitlement be the correlative of a directed obligation? If
  yes, one directed component suffices. If no, entitlement is a further free component.
- **87.Q2 (benefit vs will theory under T_N).** Should T_N(obl) take direction from the beneficiary?
  That bridge is consistent under T_N, but it fails for promises (CEX2). Direction would then have two
  different sources.
- **87.Q3 (priority reading).** Should an invalid promise also void the obligation (CEX5)?

*[REV pointers added at 60.DEF2, 67.THM4, 14.OPEN2, 26.OPEN1 and 67.OPEN2.]*

*Standing check.*
- **Immediate:** THM2, THM3, and the second half of THM1.
- **By construction:** CEX4. The Padoa pairs vary a free field; their content is that every other
  candidate is held equal: content, beneficiary, observers (so disclosure cannot locate the
  addressee) and wills.
- **(f):** each held-equal criterion is a free field and could differ.
- **Substance:** THM1 (first half), CEX1, CEX5.
- **Scope:** `Option Ag` allows at most one claimant. `ben` is given, not reduced to wills.

*[REV 90: 87.Q1–Q3 investigated; see 90.PHIL1–3. Both correlative and non-correlative models are
kept.]*
