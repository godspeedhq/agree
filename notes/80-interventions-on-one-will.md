# 80 — Can one change a will that cannot differ? (12.OPEN4)

*Stage 80. Date: 2026-12-10. A foundational question from the census (79): is difference-making, a
core structure (68.ARG2 item 6), coherent when wills are necessarily linked? Work by an independent
research agent; I scrutinised it before admitting it. Lean: `Intervene.lean` (layer 2: it adds
mechanisms as optional structure).*

## Plain-language summary

Stage 09 calls a party a **difference-maker** if changing that party's will alone would change the
outcome. Stage 12 studied "one will": parties whose wills **cannot** differ. For them, "change
Ann's will, keep Ben's" describes an impossible situation. Is the question coherent?

**Answer: yes, but it splits into three readings, and the framework separates them.**

1. **Stay within what is possible.** No one alone is ever a difference-maker: two possible
   situations never differ in one linked party alone (80.THM1). The **group together** can be: the **whole** group makes a difference exactly when the outcome varies
   across the possible situations (80.THM2) *[REV 83.REV9: for the grand coalition only; a proper
   linked group can fail this, CEX1]*. This
   reading needs nothing beyond the possible situations. It is **the forced reading** if nothing else
   is assumed.
2. **Imagine the impossible.** Rules are defined on all situations, possible or not (09's choice), so
   one can still ask what would happen. But the answer then depends on how the rule behaves in
   situations that cannot occur. It can report a difference that no possible change produces
   (80.CEX2).
3. **Change the mechanism that links them.** Two linking mechanisms can produce **exactly the same
   possible situations** and still disagree about who makes a difference:
   - **common source:** both wills copy a third thing;
   - **one-way:** Ben's will copies Ann's.

   So "who makes the difference" among necessarily linked parties is a fact about the **mechanism**,
   which the possible situations do not reveal (80.CEX4). This is stage 12's distinction between a
   common source and one-way determination, now shown to be extra structure.

**What is lost.** Individual difference-making among parties of one will. Only the group, or its
common source, makes a difference, unless a mechanism is added.

**What this means for the core.** Difference-making stays in the core. On domains of necessary
agreement it is relative either to groups (reading 1, no new structure) or to a mechanism
(reading 3, an optional extension). 12.OPEN4 is answered. Whether mechanisms should be primitive is
a modelling choice, now made explicit.

---

**80.DEF1.**
- `LinkedOn R G`: in every admissible profile, members of G have equal wills.
- `allEqual`: "one will".
- `DifferenceMakerOn R f i` (39): two profiles in R differ only at i, and f differs.
- `CoalitionDMOn R f C`: two profiles in R agree outside C, and f differs.
- `Mech`: exogenous inputs, a generator, and a surgery `surg i v u` (set i's will to v, recompute the
  others), with two coherence axioms. `SurgDM M f i`: some surgery on i, at some background, changes
  f.

*Free:* R, f, the mechanism. *Derived:* the three notions of difference-maker.

**80.THM1 (`single_variation_trivial`, `no_differenceMakerOn_of_linked`) [general; immediate].** If i
is linked on R to some other party, no rule has i as a difference-maker within R. ✓L Generalises
39.THM1(b). It needs linkage to one other party only.
*Non-vacuity:* `agreementSet_nonconstant_on_allEqual`: the agreement set does vary on the linked
domain.

**80.THM2 (`grand_coalition_iff`) [general; immediate].** The grand coalition is a difference-maker
within R iff f is non-constant on R. ✓L Linkage plays no role.

**80.CEX1 (`proper_group_not_iff`) [model].** For a **proper** linked group the iff fails. Three
parties, 0 and 1 linked, f P = P 2: f is non-constant on R, but {0, 1} makes no difference. ✓L

**80.THM3 (`joint_implies_member`) [general, finitely many parties].** If a group makes a difference
(two profiles agreeing outside it give different outcomes), some member is an unrestricted 09.DEF3
difference-maker. ✓L

**80.CEX2 (`counterpossible_without_joint`) [model].** f P = (Ann's will) ∖ (Ben's will). Ann is an
unrestricted difference-maker, yet f is constantly ∅ on `allEqual`. ✓L

**80.CEX3 (`joint_without_member_infinite`) [model].** With infinitely many parties, a tail rule has
the whole group as a difference-maker on `allEqual`, while no single party is one, even
counterpossibly. THM3 needs finiteness. ✓L (cf. 09's `eventuallyTrue`)

**80.THM4 (`surgDM_le_counterpossible`) [general].** If surgery on i leaves every other will
unchanged, a structural difference-maker is an unrestricted one. ✓L

**80.CEX4 (`padoa_mechanisms`) [model; by construction, 83.REV9: the two differ only in the free
surgery field].** `commonSource` and `oneWay` have **the same generator**,
whose range is proved to be `allEqual`. For the rule "Ben's will", Ann is a structural difference-maker
under one-way and not under common source. ✓L

**80.THM5 (`source_total_iff`) [general].** Surgery on the common source (39.DEF1's total
difference-maker) holds iff the grand coalition makes a difference on `allEqual`. Readings 1 and 3
coincide at the source. ✓L

**80.ARG1 (relation to earlier stages).**
- **12:** "one will" places agency in the common source or the group (12.COR2).
- **30:** necessity is modal (30.DEF1), so it cannot by itself separate causal roles. Only a
  mechanism can.
- **55:** a leader among linked wills exists only in a one-way mechanism. *[REV 83.REV9: this and "only
a mechanism can" above are argued, not proved.]*
- **12.PHIL1 / 12.OPEN2:** whether the source "is" an agent remains a philosophical question, not
  settled here.

*Standing check.*
- **Immediate:** THM1, THM2, THM5.
- **Substance:** CEX1–4 and the finiteness boundary (THM3 vs CEX3).
- `Mech` is a minimal stand-in for structural equations: surgery is given as data, and acyclicity is
  not required. Whether every coherent surgery comes from an acyclic equation system is unproved
  (80.OPEN1).

**80.OPEN1.** Represent `Mech` as acyclic structural equations and check that CEX4 survives. Compare
`SurgDM` with the alternative "surgery vs actual".
