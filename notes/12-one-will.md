# 12 — One will

*Stage 12. Date: 2026-12-09.*

## Plain-language summary

The user asked that this question receive particular attention. Can we tell apart, mathematically:
- **(a)** distinct wills that happen to overlap;
- **(b)** distinct wills that are perfectly compatible;
- **(c)** distinct wills that necessarily coincide;
- **(d)** a single shared will in which distinct entities participate?

And can (d) be **basic**, with each participant's will derived from it, rather than being built by
overlapping individual wills?

The findings, in plain terms:

1. **(a), (b) and (c) differ in what *could* happen.**
   - Overlapping wills could fail to overlap.
   - Perfectly compatible wills never fail to overlap, yet they may still differ.
   - Necessarily coinciding wills can never differ.

2. **(c) and (d) are indistinguishable** if all we count is what can actually happen. Every statement
   about one translates exactly into a statement about the other. In that setting the difference is
   only one of representation. (Stage 02 found this in a simpler form.)

3. **The difference becomes real under any one of three conditions.**
   - **If we can ask "what if one participant's will alone were different?"** Two wills that always
     coincide can do so in three ways: one copies the other, each copies the other, or both come
     from a common source. Copying one way is following. Copying both ways settles nothing (the
     anchor problem). Only the **common-source** structure is both even-handed and determinate. So
     if wills must coincide, treat the parties alike, and have definite content, they must come
     from something shared. This is a theorem, not a reading.
   - **If each participant's will concerns only its own part.** Then the shared will can say things
     no combination of individual wills can say. *Example:* "we both go to the same place, either
     the beach or the park". Ann's will about herself is {beach, park}, and so is Ben's. Combining
     those also allows Ann at the beach and Ben in the park, which the shared will excludes. So a
     shared will is **strictly more expressive** than individual wills about one's own part.
   - **If the rules for change differ.** An overlap of individual wills can be destroyed by any one
     party changing its mind. A shared will that changes only by joint action cannot. Then one
     party's departure is not a change of mind but a **breach**.

4. **Participation can be modelled in two ways, and they differ.**
   - Each participant may hold **a part**: what the shared will asks of it, taken alone. Parts lose
     information.
   - Each may hold **the whole from where it stands**: what it wills given what the others do.
     Then any one participant's will contains the entire shared will.

   The mathematics allows both. It does not choose.

5. **A purely shared will cannot express disagreement.** To represent both unity and disagreement,
   the theory needs both a shared will and individual wills. It must then say how they relate.

6. **A recurring pattern.** Building the shared will from individual wills works exactly when an
   individual's will is allowed to be *about us* ("I will that we go together"). Whether such a will
   is still "individual" is a choice of description that the mathematics cannot make. It is where
   the philosophical debate between Bratman (individual-first) and Searle and Gilbert (shared-first)
   lives.

No interpretation is chosen, and no theological grounds are used.

---

## 1. The four cases, defined

Work in the branching structure (P1). For each possible state w, each party i has a will Lᵢ(w) ⊆ X,
where X is a space of **joint** outcomes. The *will space* 𝒫 is the set of profiles
(Lᵢ(w))ᵢ that can occur.

**12.DEF1.**
- **(a) Contingent overlap:** at the actual state, A(P) = ⋂Lᵢ ≠ ∅.
- **(b1) Robust overlap:** A(P(w)) ≠ ∅ at every possible state w.
- **(b2) Complete compatibility** (02.CEX1): X = ∏Xᵢ, each party chooses its own component, and every
  combination of components that are individually willed is acceptable to all. No coordination is
  ever needed.
- **(c) Necessary coincidence:** Lᵢ(w) = Lⱼ(w) for all i, j and every possible w.
- **(d) Shared will:** a primitive W(w) ⊆ X, with each party's will-related notions **derived** from
  W by a *participation map* (§4).

**12.THM1 (the modal ordering) [general].** (c) ⇒ (b1) ⇒ (a), given non-empty wills. None of the
converses holds, and (b2) is independent of (c).
*Proof and witnesses.*
- (c) ⇒ (b1): equal non-empty wills overlap.
- (b1) ⇒ (a): take the actual state.
- (a) but not (b1): Ann's will is {Thai} at w and {Greek} at w′, while Ben's is {Thai} at both.
- (b1) but not (c): Ann is {Thai, Greek} and Ben {Thai} at every w. They always overlap and are
  never equal.
- (b2) but not (c): colour and shape (02.CEX1).
- (c) but not (b2): X not a product, or every will a single joint point. ∎

## 2. Where (c) and (d) collapse

**12.THM2 (representational equivalence) [general, relative to possibility-only semantics].** Let a
(c)-model be given, and let participation in (d) be "each party's will is W". The maps
- (Lᵢ)ᵢ ↦ W := L₁, and
- W ↦ (W, …, W)

are mutually inverse between (c)-models and such (d)-models. Every notion defined so far **from the
profile at possible states** takes the same value under both: agreement set, fitting, difference-
making, commitment, covenant and the J-conditions.
*Proof.* At every possible state the profile is (W, …, W). Each of those definitions refers only to
profiles at possible states. ∎

This is 02.THM1 (extensional collapse) lifted from content to modal structure. Stage 02 hoped the
modal level would separate "two equal wills" from "one will". It does so for (a) and (b) against (c),
but **not** for (c) against (d).

**12.COR1 (difference-making is empty in both).** Under (c) and (d), no profile differs from another
in one party's will alone. So no individual is a difference-maker on the matter, and leadership in
the sense of 09.DEF3 is **absent** in both. It is not false; the condition never applies.

## 3. Three ways to make the difference real

### 3a. Interventions: common source vs copying

Suppose the theory admits questions of the form "what if i's will alone had been different?", that
is, **interventions** in the sense of structural causal models (Pearl, *Causality*, 2000/2009, and
Woodward, *Making Things Happen*, 2003 **[REF?]**). Then each will is a variable fixed by a mechanism
from its *parents*, and an intervention replaces one mechanism.

**12.DEF2.** A **structural will model** consists of variables Lᵢ (and possibly others), each given
by an equation Lᵢ := gᵢ(parents), with free (exogenous) inputs. *Necessary coincidence* means that
L₁ = L₂ for every value of the free inputs.

**12.THM3 (three structures of necessary coincidence) [general, acyclic case].** In an acyclic
structural will model with necessary coincidence of L₁ and L₂, exactly one of the following holds:
- **(i) one-way:** there is a directed path L₁ → … → L₂, or the reverse;
- **(ii) common source:** there is no directed path either way. Then L₁ and L₂ are the **same
  function h of their shared free ancestors E**. Writing W := h(E), we have L₁ = L₂ = W.

In the cyclic case there is a third structure:
- **(iii) mutual derivation:** L₁ := L₂ and L₂ := L₁ (or similar), which has every common value as a
  solution (08.THM1).

*Proof of (ii).* With no directed path between them, L₁ is a function of its free ancestors E₁ and L₂
of E₂. Suppose L₁ depended on some input U ∈ E₁ \ E₂. Varying U alone would change L₁ but not L₂,
contradicting necessary coincidence. So L₁ depends only on E₁ ∩ E₂, and likewise L₂. Necessary
coincidence then makes the two functions equal on E := E₁ ∩ E₂. ∎

**12.COR2 (only a common source is even-handed and determinate) [general].** Suppose further that the
model is **anonymous**: swapping the parties maps the model to itself. Then (i) is excluded, since a
path L₁ → L₂ would map to L₂ → L₁ and create a cycle. (iii) is indeterminate in the pure case. So, for
an anonymous model with determinate content, necessary coincidence holds **iff** both wills derive
from a common source W.
*Proof:* THM3 with the symmetry. ∎

**Reading.**
- Under interventionist semantics, (c) splits into three distinguishable structures.
  - Intervening on L₁ moves L₂ in (i) but not in (ii).
  - Intervening on W moves both in (ii).
- (ii) is **the** representation of "one will" that is neither following (i) nor contentless (iii).
  This places the shared will precisely among the earlier results:
  - (i) is the leader model of 04–09;
  - (iii) is the anchor problem of 04.THM5, 06.THM7(c) and 08.THM1;
  - (ii) is a fifth kind of anchor, (e), after 08.ARG5's (a)–(c) and 09.REV2's (d): **a common
    source**. 08.ARG5's "shared
    standard" (a) is a special case of it.
- Whether W is itself "a will" or merely a determinant of wills is not a mathematical question
  (12.PHIL1).
- If W is located *in* one participant (W := L₁), (ii) becomes (i). So the shared will and following
  differ by whether the source is identical with one participant's will.

### 3b. Role-restricted wills: shared wills are strictly more expressive

**12.DEF3.** Let X = ∏ᵢ Xᵢ, where Xᵢ are party i's own acts. Individual wills are **role-restricted**
if each Lᵢ ⊆ Xᵢ, so that each party wills only about its own part. The joint will they generate is
the product ∏Lᵢ (a "rectangle").

**12.THM4 (non-rectangular shared wills cannot be built from role wills) [general].** A joint will
W ⊆ ∏Xᵢ is generated by role-restricted individual wills iff W is a rectangle. Its projections
πᵢ(W) (what W asks of i, taken alone) determine W iff W is a rectangle. In general W ⊊ ∏πᵢ(W).
*Example:* W = {(beach, beach), (park, park)}. Each projection is {beach, park}, and the product of
the projections adds (beach, park) and (park, beach).
*Proof.* Products are rectangles. A rectangle is the product of its projections, and the example
shows that a non-rectangle is not. ∎

**12.THM5 (individual wills with joint content can generate any W) [general].** If individual wills
may range over joint outcomes (Lᵢ ⊆ X), every W is generated: take Lᵢ := W, or any Lᵢ ⊇ W with
⋂Lᵢ = W. *Proof:* immediate. ∎

**12.ARG1 (the reduction condition).** Together, THM4 and THM5 locate exactly when "one will"
reduces to individual wills: **iff individual wills may have joint content**. This is the formal
shape of the debate in the philosophy of collective intention.
- Bratman builds shared intention from individual intentions of the form "I intend that we J"
  (joint content, individual mode).
- Searle (1990) holds collective intentionality to be primitive and not analysable as a sum of
  individual intentional behaviour. Per the SEP entry "Collective Intentionality" and Wikipedia
  **[REF✓]** for the attribution, summary only.
- Gilbert grounds plural subjects in joint commitment (*On Social Facts*, 1989 **[REF✓]** for the
  existence of the book and the plural-subject idea).

The mathematics says: with joint-content individual wills, reduction is trivial. With role-restricted
wills, it is impossible for non-rectangular W. Whether an attitude with joint content is
"individual" is a decision about the word, not a theorem.

**12.PHIL1.** This explains why stage 02's β ("possibility in the whole") resisted a further test
(02.CONJ1). The test that separates β from γ is not about content at a moment. It is:
- whether participants' wills range over their own parts or over the whole;
- whether individual interventions are admitted;
- what the change rules are (§3c).

**12.REV1 (of 02.CONJ1 / 02.OPEN4).** β and γ **are** distinguished by properties beyond their
definitions:
- expressiveness under role-restriction (THM4);
- structure under intervention (THM3);
- change and breach conditions (§3c).

The conjecture is upheld in a sharpened form. All three distinctions depend on theory choices that are
named above.

### 3c. Change rules: who can alter the shared will

**12.DEF4 (mixed model).** On a matter, there is a shared will W and individual wills Lᵢ, together with
**change rules**:
- an individual will can be changed by its owner;
- W is changed by a **joint act** (all participants), or by some specified rule.

W is **redundant** if W = ⋂Lᵢ at every possible state.

**12.THM6 (individual and joint change rules differ in effect) [general].**
- (a) Under F-I (W := ⋂Lᵢ), any one party can make W empty by narrowing (11.THM9): **unity is
  vulnerable to each participant**.
- (b) Under a joint change rule, no single party's change of Lᵢ alters W. A party whose act or will
  departs from W is in **breach** of the shared will, not merely in disagreement.
- (c) W is non-redundant iff some possible state has W ≠ ⋂Lᵢ. For example, a party's individual will
  dissents while the shared will persists.

*Proof:* (a) 11.THM9. (b) By the rule, W changes only by a joint act. (c) By definition. ∎

**12.THM7 (joint change rules reduce iff commitments may have joint content) [general].** A joint
change rule for W can be emulated by individual commitments, each of the form "I will not alter my
part of our agreement unless all of us consent". Each such commitment has **joint content**. With
commitments whose content concerns only the committer's own will or part, the emulation fails:
- each party can then release itself unilaterally;
- so unilateral release is possible, and (b) of THM6 fails.

*Proof:* the joint-content commitment forbids exactly the unilateral changes that the joint rule
forbids. A commitment about one's own will alone carries no condition on others' consent. ∎

So the same pattern as ARG1 appears at the level of commitment. The shared-first and individual-first
foundations differ in consequence **unless** individual attitudes may take joint content. Gilbert is
commonly read as holding that a joint commitment cannot be rescinded unilaterally (**[REF?]**: not
confirmed from a primary source here). That reading would be the joint change rule of DEF4.

## 4. Participation: part or whole

**12.DEF5 (two participation maps).** Given W ⊆ ∏Xᵢ:
- **projection** (holding a part): eᵢ(W) := πᵢ(W) ⊆ Xᵢ;
- **conditional expression** (holding the whole from one's own position):
  Wᵢ(y) := {xᵢ : (xᵢ, y) ∈ W} for each combination y of the others' acts.

**12.THM8 (conditional expressions carry the whole; projections do not) [general].**
- (a) W is recoverable from **any single** Wᵢ: W = {(xᵢ, y) : xᵢ ∈ Wᵢ(y)}.
- (b) W is generally **not** recoverable from all the projections together (THM4).
- (c) Wᵢ builds in responsiveness: what i wills depends on what the others do. This is J3 (09.DEF6)
  at the level of the will itself.

*Proof:* (a) is a rewriting of the definition. (b) is THM4. (c) holds by construction. ∎

**12.PHIL2.** Two precise senses of "participating in one will" result:
- each participant **has a share** (projection). The shares are distinct and differentiated (roles),
  and together they lose the coordination;
- each participant **has the whole, from where it stands** (conditional). Each expression is distinct
  as a function of position, yet each determines the whole.

Under the second, distinct participants have **distinct** expressions, each **complete**. This is a
mathematical structure in which "distinct" and "one" do not compete. It connects to 01's
differentiated unity (distinct functions in one co-determined whole). Whether either sense
describes the primary texts is not decided here. The words "all mine are thine, and thine are mine"
(John 17:10, verified KJV) are noted only as having the *form* of a whole held from each side. That
is a structural correspondence, not an interpretation.

## 5. What a purely shared will cannot express

**12.THM9 [general].** In a model with only W and participation maps, and no individual wills:
- (a) disagreement of wills is inexpressible;
- (b) individual difference-making on W is undefined (COR1);
- (c) the only breaches expressible are an **act** outside one's conditional expression,
  xᵢ ∉ Wᵢ(x₋ᵢ), and **exit** (ceasing to participate).

*Proof:* no individual will variable exists. ∎

Consequently, a theory that must represent both one will and genuine disagreement needs the **mixed**
model (DEF4). Whether W is fundamental and the Lᵢ derived, or the reverse, is then the choice between
F-S and F-I.

## 6. Answers to the user's questions

| Question | Answer |
|---|---|
| Are (a)–(d) mathematically distinguishable? | (a), (b1) and (c) yes, modally (THM1). (b2) is independent. (c) vs (d) **not**, under possibility-only semantics (THM2) |
| Is the intersection's presupposition (independently defined individual sets) necessary? | No. W can be primitive with individual notions derived (DEF1(d), DEF5). The intersection presupposes F-I |
| Can a shared will be fundamental, with individual expressions derived? | Yes, consistently, via projections or conditional expressions (§4). It must be supplemented by individual wills if disagreement is to be expressible (THM9) |
| Meaningful, or only representation? | Representation only, under possibility-only semantics, joint-content individual wills and individual change rules. **Meaningful** if any of the following is adopted: interventions (THM3, COR2), role-restricted wills (THM4), joint change rules (THM6–7) |
| Which to choose? | Not chosen. Recorded as fork F-S / F-I, with these three switches |

**12.REV2 (of 08.OPEN2 and 08 §11 fork "Possibility").** F-γ (independence of agents) and F-β (linked
possibilities) need **not** be exclusive. Independence of agents concerns **acts**: each can choose any
of its acts whatever the others choose. Linkage can concern **wills**: a shared W with conditional
expressions. Agents can be independent in act (and so able to breach) while their wills are linked.
This is a third option, recorded alongside the two.

**12.REV3 (of 02.OPEN3).** "Under β, what does it mean that each participant wills?" One precise
answer: each participant wills through its conditional expression Wᵢ, which is its own (a function of
its position) and complete (THM8). Individual willing is compatible with possibilities that exist
only jointly.

## 7. Open questions

- *(12.OPEN1 and 12.OPEN3 answered in part in 17 §2 and §4.)*
- **12.OPEN1** In the mixed model, which relations between W and the Lᵢ are coherent? For example,
  Lᵢ ⊇ Wᵢ(·) always, Lᵢ free, or Lᵢ = Wᵢ except under dissent. Each choice gives different breach
  structures.
- **12.OPEN2** Is W, in the common-source structure (THM3(ii)), a will or a cause of wills? Can the
  distinction be drawn structurally, for instance by whether W responds to reasons or evaluations?
- **12.OPEN3** For n ≥ 3, do shared wills over sub-groups (a will of A and B, another of B and C)
  produce agreement patterns that individual wills cannot (connecting to 11.THM4)?
- **12.OPEN4** *([REV] answered in 80: coherent, but splits into group, counterpossible and mechanism readings.)* Do interventions on individual wills make sense at all when wills are necessarily
  linked? That is, are the counterfactuals in 12.THM3 well-defined, or counterpossible?

*[REV 88: F-S and F-I are kept as separately identifiable models and placed in one structure: an
emergent joint will W that persists between joint revisions. F-I is the case of revision at every
moment (88.THM5). The emergent W never links under role wills (91.REV1): linking F-S stays static. 12.THM4 is machine-checked as 88's `rect_iff_product`.]*

*[REV 98.REV1: THM3's "coincidence" is necessary **will-equality**.]*
