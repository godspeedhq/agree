# 23 — Agreement, unity, identity, coexistence

*Stage 23. Date: 2026-12-10.*

## Plain-language summary

The user offered four provisional descriptions, not to be treated as axioms:
- **identity:** there is no relevant distinction between the entities;
- **unity:** distinct entities make up, or take part in, a coherent whole;
- **agreement:** distinct entities line up concerning something;
- **coexistence:** distinct entities exist together, with no alignment required.

The user asked that the distinctions come from **properties of the relationships**, not from word
choice. They also asked whether agreement needs the possibility of disagreement, distinguishing four
kinds of possibility: logical, practical, epistemic, and having an alternative one could actually take.

Findings, in plain terms:

1. **Four testable properties do the work.**
   - **Distinctness:** can they be told apart in what matters here?
   - **Alignment:** is there something all of them accept?
   - **Wholeness:** is there a single coherent whole that each of them carries or expresses?
   - **Modal status:** could the alignment have failed, and in which sense?

   With these, the user's four descriptions become precise. The categories **overlap**: they are not
   boxes that exclude one another.

2. **Unity and agreement are independent.** Two entities can be perfectly bound into one whole and
   still be opposed: the "perfect enemy" of stage 01, who always does the exact opposite. Two others
   can agree on Thai food for one evening without forming any whole. So "unity" is not "deep
   agreement", and "agreement" is not "partial unity".

3. **Identity is relative to a matter.** Two entities can be identical in everything relevant to one
   matter while distinct overall, for example two judges who would decide every case alike. Identity
   on a matter brings agreement on it automatically, so agreement *without* identity requires some
   relevant difference: different roles, or different wills that overlap.

4. **The four kinds of possibility are ordered, with one exception.** If you *can* act differently,
   then it is *practically* possible; if practically possible, then *logically* possible. *Epistemic*
   possibility (what someone cannot rule out) is independent of the others.

5. **Agreement does not require the possibility of disagreement, in any of the four senses.** And
   agreement can be **necessary**, unable to fail, without collapsing into identity or unity. There are
   three ways, and each has a price:
   - **Common content:** both necessarily accept some same thing. *Example:* two people who could
     each want many things, but who both, by nature, always accept fairness. Price: this gives
     *coincidence*, not joint action, unless they also respond to each other (stage 16).
   - **Non-interference:** their choices concern separate things, so they cannot clash. *Example:* one
     picks the colour and the other the shape. Price: nothing contested is agreed.
   - **Linked options:** on a contested matter, one party's choice removes the other's option to
     clash. Price: independence of agents fails, so someone's choice limits another's options.

   On a contested matter, when each party could do otherwise regardless of the others, agreement in
   *action* can never be necessary (stage 15). There, necessary agreement must live in the will or in
   a common content, not in the act.

---

## 1. Four properties

Fix a matter M: an outcome space X_M, the parties' attitudes on M (two roles, 20), and possibly shared
wills (12, 17). All notions are relative to M unless stated.

*(23.DEF1: the swap also permutes outcomes that mention parties; see 24.REV3 and 24.REV6.)*

**23.DEF1 (distinctness on M).** i and j are **indistinct on M** if swapping them is an automorphism of
the M-structure (their M-attitudes, roles, acts and M-relations) and no irreflexive M-relation holds
between them (they are not even weakly discernible on M, 10.DEF2). Otherwise they are **distinct on M**.

**23.DEF2 (alignment on M).** The parties are **aligned on M** if A_M(P) ≠ ∅ (09.DEF2), or, for acts,
if joint fit holds (J1). This is the "something" of the user's description: a matter, together with a
standard of fit.

**23.DEF3 (wholeness).** The parties form a **whole** on M if there is a single object Z (a joint
response, a joint will W, or a glued family of shared wills) such that each party **carries** Z:
- Z can be recovered from that party's own attitude or response alone. This is 01.THM2 ("each
  carries the whole", co-determination) or 12.THM8 (conditional expressions);
- and Z is **coherent**: it is realisable, which means it glues (17.DEF3) where several groups are
  involved.

*(23.DEF4 extended to five senses, separating alternative preference; 30.REV1.)*

**23.DEF4 (modal status of alignment, four senses).** Alignment on M at moment m is:
- **logically contingent** if some admissible profile (consistent with each party's nature: the class
  of attitudes it can have at all) has A = ∅;
- **practically contingent** if some history through m (14) reaches a moment where alignment fails;
- **epistemically contingent for k** if some moment m′ ~ₖ m (indistinguishable to k) has alignment
  failing;
- **agentively contingent** if some party has an available cell at m whose every outcome breaks
  alignment, so that it could *exercise* an alternative that breaks it. This is the stit "can see to
  it that not-aligned".

"Necessary" in each sense means "not contingent" in that sense.

## 2. The user's descriptions, made precise

**23.DEF5.**
- **Identity on M:** the parties are indistinct on M.
- **Coexistence on M:** the parties are distinct on M and are components of a common structure (the
  same tree and outcome space). No alignment is required.
- **Agreement on M:** distinct on M and aligned on M.
- **Unity on M:** distinct on M and forming a whole on M.

These are **not** mutually exclusive. Coexistence underlies the other three: every multi-party model
in the theory has it.

## 3. Relations among them

*(23.THM1 is false as stated when outcomes mention the parties. Corrected in 24.REV3; machine-checked as `aligned_of_swap_fixed`, with counterexample `symmetric_but_disjoint`.)*

**23.THM1 (identity on M gives alignment on M) [general].** If the parties are indistinct on M and
their wills are non-empty, they are aligned on M.
*Proof.* The swap automorphism preserves wills, so Lᵢ = Lⱼ, and a non-empty set meets itself. ∎

So identity on M is a degenerate case of the alignment underlying agreement. It is not *agreement* in
the sense of DEF5, which requires distinctness. This matches the user's description ("no relevant
distinction") and stage 00's finding that sameness without distinction collapses (00.THM1).

**23.THM2 (unity and agreement are independent) [general].**

| Unity | Agreement | Model |
|---|---|---|
| ✔ | ✘ | 01.CEX2 "co-determined but opposed": each carries the joint response, and the readings are incompatible in every scenario |
| ✘ | ✔ | Ann {Italian, Thai} and Ben {Thai, Greek}: aligned on Thai; neither's will determines the other's (09.CEX1) |
| ✔ | ✔ | a shared will W with conditional expressions, realised within everyone's will (12.THM8, 17 M1 ∧ M2) |
| ✘ | ✘ | strangers with disjoint wills: coexistence only |

*Proof:* each row is a model from the cited stage; distinctness holds in each because the roles or wills
differ. ∎

**23.THM3 (identity on one matter, distinction on another) [general].** Parties can be indistinct on M
and distinct on M′. *Example:* two judges with identical verdict functions on cases (M), who differ in
which court they sit in (M′). ∎

**23.PHIL1.** The user's descriptions have now been turned into properties. Two features were **not
anticipated** in the descriptions.
- Unity does not imply agreement. A "coherent whole" can be a whole of opposition (THM2, row 1). If
  "unity" in the user's sense should exclude this, a further condition is needed: wholeness **with**
  alignment. Adding that condition is a choice and is not made here.
- Identity is matter-relative (THM3). "No relevant distinction" depends on what is relevant.

## 4. Four senses of possibility

*(**[REV] 39.REV6.** (a) holds within one level (wills, or acts), not across: act-level contingency
does not give will-level logical contingency. 23.THM5 holds for will-level alignment.)*

**23.THM4 (the senses are ordered, except epistemic) [general].**
- (a) Agentive contingency ⇒ practical contingency ⇒ logical contingency.
- (b) Epistemic contingency is independent of practical contingency in both directions.

*Proof.*
- (a) An available cell that breaks alignment lies on some history (practical). A reachable failing
  moment has a profile that is consistent with the parties' natures (logical).
- (b) *Practical but not epistemic:* k knows the present and the past, but alignment fails on some
  future branch. Epistemic contingency concerns indistinguishable moments, not future branches. So k
  can know that alignment holds **now** while it could fail later.
- *Epistemic but not practical:* alignment holds at every moment reachable from m, but k cannot
  distinguish m from a moment m′ (on another part of the tree) where it fails. ∎

**23.CEX1 (practical without agentive).** Alignment fails on some branch only through **nature's**
branching (an accident), with no agent able to bring the failure about. ∎

**23.CEX2 (logical without practical).** Each party's nature admits wills that would not align, but in
this tree no reachable moment gives them those wills. Disagreement is conceivable for such beings, but
not reachable from here. ∎

## 5. Does agreement require the possibility of disagreement?

**23.THM5 (no, in all four senses) [general].** Agreement (DEF5) is consistent with necessity of
alignment in each of the four senses, and in all four at once.
*Proof.* Take two parties distinct on M (different roles) whose admissible wills all contain a fixed
outcome o. Alignment is then logically necessary, and so necessary in the other senses by THM4(a),
except the epistemic sense. Make the parties know their natures, so that every ~-indistinguishable
moment also has o in both wills. ∎

So the possibility of disagreement is **not** required by agreement as defined. If the user's
intuition that agreement presupposes possible disagreement is to be kept, it must be kept as an
**additional condition**, which would define a narrower notion: "contingent agreement in sense D". The
choice of D matters (§1, DEF4), and each choice gives a different notion.

## 6. Necessary agreement without identity or unity

*(23.THM6 (G2) needs each role-set to have at least two elements: 24.REV8.)*

**23.THM6 (three grounds of necessary agreement) [general].** Each of the following gives agreement
(distinct, aligned) that is necessary in the stated sense, **without identity and without unity**:
- (G1) **Common content:** every admissible will of each party contains a common outcome o.
  *Necessary in all four senses* (THM5).
- (G2) **Non-interference:** the matter is non-interfering (15.DEF1), with role-restricted wills.
  *Agentively and practically necessary* under IA, and logically necessary if the parties' natures fix
  their role-sets.
- (G3) **Linked options:** IA fails on a contested matter, and every realisable combination fits.
  *Agentively and practically necessary*, with alternatives for each party and **without
  co-determination**.

*Proof.*
- (G1) THM5. No wholeness: the wills need not determine each other, since each may contain other,
  unrelated outcomes.
- (G2) 15.THM2. No wholeness: a rectangle is not carried by any single party (12.THM4).
- (G3) *Model:* agent 1 has {a, b}; agent 2 has {x, y}; the only conflicting combination is (b, x),
  and it is not realisable. The realisable set {(a, x), (a, y), (b, y)} is not a product (IA fails).
  Every realisable combination fits. Agent 1's choice a does not determine agent 2's, so they are not
  co-determined, and neither carries the whole. ∎

**23.ARG1 (the prices).**
- **G1** gives **coincidence**, not joint agreement, unless cross-responsiveness is added (16.N3).
  Necessity comes from **common content**: a shared anchor of type (a) in 08.ARG5.
- **G2** agrees on nothing contested. Necessity comes from the **matter** being divided.
- **G3** makes one party's choice limit another's options, so it gives up IA. Necessity comes from an
  **option-dependence**, which is a directional or mutual relation between agents (10).

On a contested matter under IA, agentively necessary agreement in act is impossible (15.THM2). There,
necessary agreement must take form G1 (at the level of will or content), not form G3.

**23.PHIL2 (answer to the user's question).** "Could agreement be necessary rather than contingent
without becoming identity or merely unity?" **Yes, in three structurally different ways (THM6), each
with an identifiable source of necessity and an identifiable price.** None of them is identity:
the parties are distinct on M. None is unity: no party carries a whole. They are also not mere
coexistence: alignment holds, and holds necessarily.

When the necessary agreement concerns a **contested** matter, the parties are **free in act**, and the
agreement is **joint** rather than coincident, the theory currently offers only one route: necessity in
the **will** through a shared will (15.ARG2, third way; 21.THM3). That route brings unity (wholeness)
with it. This is a theorem-level observation about the present framework, and it may change as the
framework does (22.REM1).

## 7. Revisions

- **23.REV1 (of 02.OPEN1 and 21.OPEN1)**: the question "is necessary agreement still agreement?" is
  answered relative to DEF5: yes. The categories are made precise by four properties, and are shown to
  overlap and to be independent where stated.

## 8. Open questions

- *(Decided by the user in 51: both kept, "unity" and "aligned unity".)* **23.OPEN1** Should "unity" require alignment (excluding wholes of opposition)? The user's
  description is neutral. The choice is recorded, not made.
- **23.OPEN2** Is there a route to necessary, joint, contested agreement with free acts that does
  **not** bring wholeness? Or does PHIL2's "only route" hold in every framework of this kind? A proof
  would need a general definition of "route".
- **23.OPEN3** DEF4's "admissible profile" (logical possibility) needs a notion of a party's
  **nature**: the attitudes it can have at all. Is that the same as Cap at every moment, or something
  prior? This connects to identity and persistence (P6).

*[REV 98.REV1: DEF2's "aligned" is **joint consistency**; DEF5's Agr₂₃ is JC ∧ distinct, and
distinctness is not a function of the will profile (`agr23_padoa`). THM6's G2 is coincidence-type.]*
