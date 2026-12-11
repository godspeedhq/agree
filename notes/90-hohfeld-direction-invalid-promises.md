# 90 — Entitlement, direction and invalid promises (Hohfeld)

*Stage 90. Date: 2026-12-11. These are the user's questions after 87 (87.Q1–Q3). The correlative
and non-correlative models are both kept. Work by an independent research agent; I scrutinised it
before admitting it. Lean: `Hohfeld.lean` (layer 2). Sources read:
- Hohfeld 1913, "Some Fundamental Legal Conceptions as Applied in Judicial Reasoning", Yale Law
  Journal 23, Wikisource text, opening portion including the tables: REF✓;
- SEP "Rights" §2.1: REF✓;
- Hohfeld 1917: not read, REF?.*

## Plain-language summary

**1. Is there an entitlement that matches no obligation?** Mostly the appearance came from lumping
different things together under "entitlement".

Hohfeld separated four relations, each with a partner on the other side:

| One side | Other side | Example |
|---|---|---|
| **claim** | **duty** | I am owed payment; you must pay |
| **liberty** | **no-claim** | I may walk here; you cannot demand that I don't |
| **power** | **liability** | I can change our arrangement; you are exposed to that change |
| **immunity** | **disability** | you cannot change my position; you lack the power to |

All eight positions come from **one** directed relation, and nothing is lost by building them that
way (90.THM1–2). Three kinds of "entitlement" have no matching duty **by their nature**: permission
(liberty), authority to change things (power) and protection against being changed (immunity)
(90.THM3). Only claims match duties.

When a **claim** seemed to have no duty behind it (87.CEX4), the duty was borne by someone else:
- a **group** that owes something no single member owes (90.CEX2);
- a **successor** after the original obligor is gone (90.CEX3);
- an obligor under a **condition** not yet met (90.THM8).

So the missing ingredient was a **bearer**, not a new kind of thing, and 87's free entitlement
component dissolves (90.THM4, THM6). *[REV 91.REV3: overstated. THM4's
construction relabels every surplus entitlement as a duty of a **placeholder** bearer, which equally
absorbs orphan claims. So the model cannot tell "another bearer" from "no bearer". The correct claim
is that it can be re-expressed with a placeholder bearer; whether that bearer is real is the orphan
question. There is no THM6 in this note (it was 87's `cex4_dissolves`, inside THM4).]* The only true residue is an **orphan claim**: an entitlement no
one at all owes. That can be expressed only by keeping entitlement as a free component, and it is
kept as the non-correlative model.

**2. Whom is an obligation owed to?** One structure serves both theories. Each obligation is a
**bond** with five separate fields:
- who bears it;
- whom it is owed to;
- who benefits;
- where it comes from (a committing act, or an independent source);
- its content.

These may coincide, but need not (90.CEX4). Example: Ann promises Ben to feed Cara's cat. Ann bears
the bond, Ben is owed, and Cara benefits. Under T_S, "owed to" must be the person the promise was
made to. Under T_N it is not so constrained. The mechanism is the same (90.THM9).

**3. Invalid promises.** Four statuses are kept apart:
- **invalid from the start:** never binding (90.THM10);
- **overridden:** binding but blocked while a higher obligation stands, and **reviving** if the
  obstacle goes;
- **extinguished:** once blocked, gone for good;
- **voided:** 67's single-moment reading.

Overriding and extinguishing give the same answers **unless an obstacle later disappears**, and then
they differ (90.THM12, CEX5). Stage 67's one-moment model could not tell them apart (90.THM13).

After a blocked promise, a **secondary** duty, such as telling the other party, replaces the duty to
perform. It never requires the prohibited content (90.THM14). *[REV 91.REV2: not in the Lean.
`primary_or_secondary` is excluded middle on a free predicate; `SecInform` has no content field and no
end condition. The content claim is argued. Substitution or remedy is deferred with restoration
(91.REV16).]* This stays informational and
structural only; forgiveness and restoration remain deferred.

**The gap found in 87 (bound but not entitling) was a mixture of two readings.** Each reading on its
own is correlative (90.THM15). *[REV 91.REV4: by definition (immediate);
shown for the void, dilemma and override readings; no claim layer is defined for extinction.]* Matching the user's inclination: under the void and extinction
readings an invalid promise gives no enforceable duty to perform. Under override, the duty is not
enforceable while blocked, but revives.

---

**90.DEF1 (`Frame`).**
- One relation R x y φ k, with k ∈ {duty, power} and content in a Boolean algebra.
- Duty x y φ = R … duty; Claim y x φ is the same fact read from y.
- Liberty x y φ = ¬R x y φᶜ duty; NoClaim = ¬Claim.
- Power and Liability are R … power, read from each end. Disability = ¬Power; Immunity = ¬Liability.
- `Eight`: eight free relations, with `Laws` (4 correlatives, 4 opposites).

**90.DEF2 (`Bond`).** Fields: bearer, `owedTo : Option Ag`, ben, `source` (commit act | indep tag),
content.
- `CommitCoherent addr`: a commit-sourced bond is owed to the addressee.
- `AllCommit`: T_S.

**90.DEF3 (`Timed`).** A promise made at t0; acts and independent obligations may change over time.
- `Clear t`: some available act keeps the promise and meets every independent obligation (=
  67's `Valid` at t, `clear_iff_valid`).
- `ActiveO` (override): valid at inception ∧ t0 ≤ t ∧ Clear t.
- `ActiveE` (extinction): Clear at every s ∈ [t0, t].
- `SecInform`: after inception, the primary obligation is not active.

*Free:* R, bond fields, acts and indep over time. *Derived:* the eight positions, Claimed,
ActiveO/E, SecInform.

**90.THM1 (`correlatives`, `opposites`, `liberty_compl_iff`) [immediate].** The eight laws hold in a
Frame. ✓L

**90.THM2 (`laws_iff_frame`, `toEight_injective`) [substance].** Eight free relations satisfy the
laws iff they come from a unique Frame. ✓L

**90.CEX1 (`laws_can_fail`).** Free relations can violate the laws. This is the (f) witness. ✓L

**90.THM3 (`entitlements_without_duty`) [model].** With no duties at all, y has a liberty, a power
and an immunity against x, and the immunity is one-sided. ✓L

**90.CEX2 (`collective_padoa`) [model].** Two frames have the same individual duties (none). In one,
{2} has a claim against the group {0,1} that no member owes. ✓L

**90.THM4 (`ent_dissolves`, `dissolve_needs_sub`, `cex4_dissolves`) [general; second immediate].**
✓L
- For any 87 `EntModel` with Owed ⊆ ent, some duty relation reproduces it while keeping the
  directions of i's duties. The condition is necessary.
- 87.CEX4's stray entitlement becomes a duty of another bearer.
- *Caveat:* that bearer is a placeholder. This shows no new **kind** is needed. It does not show a
  real obligor exists.

**90.THM7 (`claimed_relabel`) [general].** "Someone owes y φ" is invariant under re-identification.
✓L

**90.CEX3 (`persistence_after_obligor`) [model, timed].** After i ceases, j's claim persists in the
successor model and lapses in the orphan model. ✓L **Against whom** it persists is 81's attribution
question.

**90.THM8 (`conditional_entitlement`) [model].** A conditional claim whose condition fails now has no
active duty now. ✓L This is a temporal difference, not an independent entitlement.

**90.THM9 (`owed_iff_bduty`, `toBonds_coherent`, `toBonds_ts`) [general].** 87's `Owed` is exactly
the bond duty. ✓L Under T_S, every bond is commit-sourced and commit-coherent.

**90.CEX4 (`fields_distinct`) [model].** ✓L
- In one bond, bearer, owed-to and beneficiary are pairwise distinct.
- In another, all three coincide.
- Two bonds differ only in owed-to.
- "Source" means origin, not justification.

**90.THM10 (`inception_invalid`) [immediate].** A promise invalid at inception is never active on
either reading. ✓L

**90.THM11 (`extinguish_le_override`) [immediate].** ActiveE ⇒ ActiveO. ✓L

**90.THM12 (`override_eq_extinguish_iff`) [general].** The readings agree at all times iff no
obstacle, once present after a valid inception, ever clears. ✓L

**90.CEX5 (`revive_vs_extinguish`) [model].** ✓L
- Valid at 0, blocked at 1, clear at 2.
- At 2 the override reading revives and the extinction reading does not.
- The secondary duty holds at 2 only under extinction.

**90.THM13 (`single_moment_collapse`).** At t0 the readings coincide. ✓L

**90.THM14 (`primary_or_secondary`) [by construction].** After inception, either the primary duty or
the inform duty holds, never with the prohibited content. ✓L

**90.THM15 (`void_correlative`, `dilemma_correlative`, `priority_gap_closed`,
`abeyance_gap_is_layer_mismatch`).** Each reading is correlative: void; dilemma; override, at each
layer. ✓L 87.CEX5 combined the dilemma reading's obligation with the priority reading's
entitlement. *[REV pointer added at 87.CEX5.]*

**Dependence on correlativity.**
- **Correlative (Frame / Bond):** THM1, THM3, CEX2, THM7, CEX3, THM8, THM9 and THM15.
- **Half-correlativity (Owed ⊆ ent):** THM4.
- **Non-correlative (free):** CEX1, 87.CEX4 and 87.CEX5.
- **Independent of it:** THM10–14 and CEX4.

**90.PHIL1 (verdict on 87.Q1).**
- The apparent need for standalone entitlement came from imprecise definitions. Some entitlements are
  liberties, powers or immunities. Others are claims whose bearer is a collective, a successor or
  conditional.
- **Residue:** orphan claims, expressible only in the non-correlative model, which is kept.
- That claims and duties "derive from one more fundamental relation" is a representation choice, not
  a discovery.

**90.PHIL2 (verdict on 87.Q2).**
- Direction is one field (`owedTo`) for both theories. T_S constrains it by the addressee; T_N leaves
  it free.
- Benefit is a separate field. "Owed to the beneficiary" is a possible coincidence, not a rule.

**90.PHIL3 (verdict on 87.Q3).**
- There are four statuses.
- Override vs extinction is a genuine mathematical difference, visible exactly when obstacles clear.
- Each reading is coherent and correlative. All are kept.

*Standing check.*
- **Immediate:** THM1, THM10, THM11, `dissolve_needs_sub`.
- **By construction:** THM14, and THM4's placeholder bearer.
- **Substance:** THM2, THM12, CEX2, CEX5, THM15.
- **Gaps:**
  - powers have no semantics: nothing makes a power actually change R;
  - collective duty is a free field, not reduced to members' conditional duties;
  - `SecInform` is a label with no information semantics;
  - one owed-to party per bond;
  - "six senses of entitlement" is partly a classification, not a theorem.

**90.OPEN1.** Give powers semantics: a power as an act that changes R over time (ties to 89's
procedures and to 13's revision).

**90.OPEN2.** Can collective duties be reduced to members' conditional duties, as in 89's protocol
duties?

*[REV 92: 90.OPEN1, powers given operational semantics.]*
