# 33 — Common knowledge: where it comes from

*Stage 33. Date: 2026-12-10.*

## Plain-language summary

Stage 16 found that agreement does not need **common knowledge** (each knows, each knows that each
knows, and so on without end). It is needed only when parties must act at the same instant over an
unreliable channel. Stage 31 noted a tension: classic accounts of convention and shared intention put
common knowledge into the very concept. If the concept demands it while successful joint action does
not, what is it for? This was 31.OPEN1.

What was found (all machine-checked in `lean/Agree/Common.lean`):

1. **"You can't be in it without knowing you're in it" already is common knowledge.** Suppose that
   whenever the agreement holds, each party knows it holds. That sounds like a modest first-level
   condition. It already implies every level, because "it holds" includes the others' knowledge.
   *Example:* if a handshake deal is the kind of thing nobody can be party to without knowing it,
   then whenever it exists, each knows that each knows… that it exists.

2. **Intending "because you do" forces common knowledge.** Suppose each party intends to take part
   only when it knows that the others intend to. Then:
   - they intend at exactly the same states;
   - wherever they do, it is common knowledge that all are willing.

   No separate common-knowledge clause is needed: mutual conditioning through knowledge produces it.
   *Example:* "I'll come if I know you're coming" and "I'll come if I know you're coming", said by
   two friends. Wherever both actually come on those terms, each knows the other is willing, knows
   that the other knows, and so on.

3. **Those mutual conditions do not settle whether anyone intends.** "Nobody intends" always
   satisfies them, and so does any public event inside what everyone is willing to do. The
   conditions say only that *if* the parties intend, it is public. Something else must pick which
   public event, such as an open declaration everyone witnesses. This makes exact a worry the
   literature attributes to Velleman: if each intention waits on the other, refraining is just as
   consistent.

4. **One-way conditioning needs nothing of the kind.** If the second party conditions on the first,
   but not the other way round, they can both intend while the first does not even know that the
   second does. This is stage 16's sequential case.

So the tension resolves into a fork with no contradiction:
- common knowledge belongs to concepts of agreement built on **mutual epistemic conditioning** or
  **transparency**;
- it does not belong to concepts built on **one-way** or **counterfactual** responsiveness, which is
  what stage 16 tested.

Which kind of agreement any source text describes is left open.

---

## 1. The literature, checked (31.OPEN1 asked for it)

- **Lewis.** Convention requires common knowledge (as *reason to believe*, not actual belief). The
  stated reason: agents must have correct mutual expectations that each conforms in order to
  coordinate. "A necessary condition for agents to be following a convention is that their
  preferences to follow the corresponding coordination equilibrium be common knowledge."
  (Vanderschraaf & Sillari, SEP "Common Knowledge", rev. 2022, §3.2 **[REF✓ via SEP, content as
  summarised there]**.) Lewis's "basis" is a publicly known proposition that grounds the hierarchy
  (§2.2).
- **Aumann (1976).** E is common knowledge at ω iff the cell of ω in the meet of the partitions lies
  inside E (SEP §2.3, Prop. 2.17 **[REF✓ via SEP]**). Events equal to their own "everyone knows" are
  *public events* (Milgrom 1981) or *common truisms* (Binmore & Brandenburger 1989) (same source).
- **Barwise (1988)** "Three views of common knowledge", TARK II, 365–379. Common knowledge is the
  greatest fixed point of X ↦ E(φ ∩ X), formalising Harman's fixed-point idea. It is equivalent to the
  iterate account under the standard axioms (SEP §2.4, Prop. 2.18 **[REF✓ via SEP]**). Heifetz (1999):
  the two diverge at transfinite levels (same source).
- **Bratman.** The SEP "Shared Agency" entry (rev. 2017), as far as it was read verbatim, describes
  meshing subplans and the intention to act "in accordance with and because of" the others'
  intentions. It states **no** common-knowledge condition. That Bratman's shared intention includes
  "common knowledge between us" (Bratman 1993, *Ethics*) is **from memory [REF?]**.
> **[REV] 33.REV4 (Bratman, read in the original).** Bratman, "Modest Sociality and the Distinctiveness
> of Intention", draft of 25 Sept 2008 for a Princeton seminar (text extracted from the PDF; published
> version not checked) **[REF✓, draft]**:
> - condition **(vii)** is "Common knowledge among the participants of all these conditions";
> - his reason is that participants "normally know of the fact of the shared intention", so "we need an
>   element … whose functioning involves such thoughts and knowledge of each about our shared
>   intention. Here something like a common knowledge condition seems apt, **at least given our primary
>   interest in sufficient conditions**";
> - condition **(v)**, "interdependence in the persistence of each person's relevant intentions", is
>   glossed as: each believes "that for each of us the persistence of his own intention in favor of the
>   joint activity depends causally and rationally on his continued knowledge that the other also so
>   intends".
>
> Three consequences:
> 1. Bratman offers common knowledge in a **sufficient** condition, not as necessary. So 31.ARG2's
>    "the concept requires it" overstated him.
> 2. His reason is **transparency** (33.THM1).
> 3. His (v), read as a condition on the intentions themselves, **is** 33.DEF2. By 33.THM3, common
>    knowledge that all intend then follows from (v), and (vii) is redundant **for the intentions**. It
>    is not redundant for his other conditions (meshing subplans, responsiveness), which 33.THM3 does not
>    touch. Caveat: Bratman states (v) as something each **believes** about the dependence, not as the
>    dependence itself. On that reading 35 (belief) applies, not 33.

- **Gilbert.** Shared activity starts "only when each individual openly expresses a readiness to be
  jointly committed" (SEP "Shared Agency" **[REF✓ via SEP]**). The phrase "in conditions of common
  knowledge" was **not** found there [REF?]. *(33.REV5: the NDPR review of Gilbert's* Joint Commitment
  *(2013) reports that she holds "the offering of these expressions, in conditions of common knowledge"
  suffices for joint commitment, with common knowledge read loosely as "out in the open" **[REF✓ via
  review]**. "Out in the open" is the public-event reading of 33.ARG2.)*
- **Velleman** (as reported in SEP "Shared Agency"): with interdependent conditional intentions, "If
  each intention is conditioned on the other, it's just as reasonable to refrain from acting." The
  original was not read.
- **Critics** (SEP "Common Knowledge" §3.2, §5): Cubitt & Sugden (2003) and Binmore (2008) debate
  whether conventions need common knowledge. Lederman (2018) argues coordination needs neither common
  knowledge nor common belief. Not read in the original.

**33.REV1 (of 31.ARG2).** 31.ARG2's "[REF✓ via SEP]" for Bratman's common-knowledge condition is
**downgraded to [REF?]**. The SEP entry read does not state it. Lewis's condition is confirmed.

## 2. Definitions

Knowledge is the partition model of 27 (`Knows`, S5).
- Kᵢφ is the event "i knows φ".
- Eφ := ⋂ᵢ Kᵢφ (everyone knows).
- Eⁿ⁺¹φ := E(Eⁿφ).
- Cφ := ⋂ₙ Eⁿφ (common knowledge, the iterate account).

**33.DEF1 (transparent).** An event J is *transparent* if J ⊆ EJ: whenever J holds, everyone knows it
holds. (In the SEP's terms: J is contained in its own mutual knowledge. Equality would make J a
public event.)

**33.DEF2 (interdependent conditional intentions).** Each party i has a disposition Iᵢ (the states
where i is willing). The intentions Xᵢ are interdependent if, for every i,

  Xᵢ = Iᵢ ∩ {ω : for every j ≠ i, i knows Xⱼ at ω}.

i intends exactly when willing and knowing that every other party intends.

> **[REV] 36.REV2.** "Every other party" is the complete conditioning graph, a modelling choice. The
> results hold for any strongly connected graph (36.THM1).

**33.DEF3 (one-way conditioning).** X₁ = I₁, and X₂ = I₂ ∩ K₂X₁: the second conditions on the first,
not conversely.

## 3. Results

**33.THM1 (`transparent_iff_ck`) [general, partitions].** J ⊆ EJ **iff** J ⊆ CJ.
*Proof.* (⇒) By induction J ⊆ EⁿJ: the base is the hypothesis; the step uses monotonicity of E.
(⇐) C ⊆ E⁰. ∎ ✓L
*Only monotonicity is used.* The result holds for any monotone knowledge operators, not only for
partitions. This is the standard fact behind public events; it is **imported mathematics,
re-proved**, not new.

**33.THM2 (`largest_transparent`) [general, partitions, at least one party].** For any condition G,
C(G) lies inside G, is transparent, and contains every transparent event inside G. *The agreement
"plus the requirement that it be transparent" is exactly the common knowledge of the agreement.* ✓L
This is the Barwise/Harman fixed-point account in the form needed here (**imported**).

**Boundary (`ck_no_agents`).** With no parties, C(φ) is everything, even for false φ. This matches
31.THM1's vacuity at n = 0.

**33.THM3 (interdependence) [general, partitions].**
- (a) `interdependent_coincide`: interdependent intentions **coincide**: Xᵢ = Xⱼ for all i, j. Only
  factivity is used: Xᵢ ⊆ KᵢXⱼ ⊆ Xⱼ.
- (b) `interdependent_iff_public`: if every party has at least one partner, a common event J solves
  the equations **iff** J lies inside every disposition and is transparent.
- (c) `interdependent_gives_ck`: hence, wherever anyone intends interdependently, the dispositions of
  all are **common knowledge**: Xᵢ ⊆ C(⋂ⱼ Iⱼ).

✓L. *Proof:* (a) as stated; (b) by unfolding, using a partner for each party; (c) from (a), (b),
THM1 and monotonicity of C. ∎

**33.THM4 (`interdependent_extremes`) [general].** With at least one party, each with a partner:
- the **empty** intention is always a solution;
- C(⋂ᵢ Iᵢ) is a solution, and by THM3(c) it is the **greatest**;
- by THM3(b), the solutions in between are exactly the transparent events inside ⋂ᵢ Iᵢ.

✓L.

**33.THM5 (`oneway_without_mutual_knowledge`) [model].** Under one-way conditioning, both can intend
at a state where the first party does not know that both intend. So there is not even mutual
knowledge, let alone common knowledge. ✓L

## 4. What this settles, and what it does not

**33.ARG1 (answer to 31.OPEN1).** The tension of 31.ARG2 is **not** between the concept and
coordination success. It is between two **structures of dependence**:
- **Mutual epistemic conditioning** (each intends because it knows the others do), or
  **transparency** (one cannot be in the agreement without knowing it). Common knowledge is then
  **forced** (THM1, THM3). A separate common-knowledge clause is redundant: it states a consequence.
  Lewis's reason (correct mutual expectations that each conforms because the others do) is of this
  kind.
- **One-way or counterfactual responsiveness.** 16's J3′ says "had i's will differed, j's act would
  have differed", which is counterfactual, not epistemic. Common knowledge is **not** forced (THM5,
  16.THM4).

So 16.ARG3 stands for the concept it tested (J1–J5). 31's suspicion that the literature's condition
"does no work" is **withdrawn**: the work it does is to make mutual conditioning coherent. It is a
consequence of interdependence, not an addition to it.

**33.ARG2 (consequence for forming agreement).** Halpern & Moses (16.THM3 **[REF✓]**): when
communication is not guaranteed, common knowledge of a fact not already common knowledge cannot be
attained. With THM3(c), **interdependent knowledge-conditioned intentions cannot be formed over such
channels at all.** This holds whether or not the eventual acts are simultaneous. It is stronger than
16.ARG3's timing claim, and holds for the interdependent concept only.

What can form them is a **public event**: something that is transparent the moment it happens,
such as a declaration all parties witness together. This is Lewis's *basis* and Gilbert's *open*
expression of readiness. THM4 says the equations cannot pick the solution themselves, so such an
event is not decoration: it is **what selects** which public event the intentions occupy.

> **[REV] 36.REV3.** ARG2 is [argued; imported theorem]: it combines a static result with Halpern &
> Moses's run-based theorem, and the run-based model is not built here (36.OPEN2).
> **[REV] 46.REV1.** Built for the alternating-messenger channel; machine-checked (46.THM1).

**33.ARG3 (Velleman's worry, made exact).** THM4: "nobody intends" always solves the interdependence
equations. The structure alone never forces intending; it forces only that intending, if it happens,
is public. Both the worry and its standard remedies (one party intends first; a joint act settles it)
correspond to choosing a non-empty solution by something outside the equations. One-way conditioning
(DEF3) is one such remedy, and it gives up the symmetry.

**33.REV2 (of 16.ARG3 and 16.REV2).** Common knowledge is relative to timing and information structure
(16) **and** to the dependence structure of the intentions (33.ARG1). Under mutual epistemic
conditioning it is forced, whatever the timing.

**33.PHIL1 (kept open).** Must agreement be transparent: can parties be in agreement without
knowing it? If yes, agreement can be private and sequential (16). If no, it is public, and needs a
basis to arise (ARG2). Both are coherent, and the mathematics does not choose. Relationships
described as eternal and mutually known would, *if* modelled as transparent, be cases of common
knowledge with no formation problem: nothing needs to become common knowledge that already is.
That is a conditional observation about a model, not a reading of any text.

**Novelty.** THM1–2 are standard (public events; the fixed-point account). That interdependent
intentions conditioned on knowledge coincide and generate common knowledge (THM3) may well be in the
literature on shared intention or epistemic game theory; no search was made. **Novelty is not
claimed.**

## 5. Audit (31's checklist)

- **Restatement?** THM1 is short, but it is not a restatement: it links a one-level condition to an
  infinite hierarchy, and THM5 shows that one-level conditions on *components* (rather than on the
  whole) do not give it.
- **Hidden assumptions.**
  - Factivity is essential to THM3(a) (Xᵢ ⊆ KᵢXⱼ ⊆ Xⱼ). For **belief** conditioning (KD45, no
    factivity), coincidence can fail. 33.OPEN1.
  - "Every party has a partner" is essential to THM3(b) and THM4. With one party the equations
    reduce to X = I.
- **Vacuity.** n = 0 gives C φ = everything (`ck_no_agents`), as in 31.THM1.
- **Equivocation guarded.** "Awareness" in 16 (J4: each knows that x fits) is awareness of the
  **outcome's fit**. "Transparency" here is awareness of the **agreement itself**. THM1 applies to
  the second only.
- **Axioms.** `interdependent_coincide` uses choice only through a case split on j = i (decidable
  equality of parties); with decidable equality it would be constructive. `E_subset` uses choice to
  name an arbitrary party.

## 6. Revisions

- **33.REV1**: 31.ARG2's Bratman reference downgraded to [REF?].
- **33.REV2**: 16.ARG3 refined: common knowledge also depends on the dependence structure.
- **33.REV3 (of 31.OPEN1)**: answered by 33.ARG1, with 33.PHIL1 kept open.

## 7. Open questions

- *(Answered in 35.ARG1.)* **33.OPEN1** Conditioning on **belief** (or trust) instead of knowledge: do interdependent
  intentions still generate common belief, and do they still coincide?
- *(Answered for the messenger channel in 49.)* **33.OPEN2** With probabilistic conditioning (Monderer & Samet's common p-belief), does THM4's
  multiplicity persist, and does the e-mail game (Rubinstein) select the empty solution?
- *(Partly answered: Bratman 2008 draft read, 33.REV4; Gilbert via review, 33.REV5.)* **33.OPEN3** Read Bratman 1993 and Gilbert in the original to settle the two [REF?] items of §1.

*[REV 98.REV1: THM3's interdependent intentions are **equal**, not "coincident" in 00.ARG1's sense.]*
