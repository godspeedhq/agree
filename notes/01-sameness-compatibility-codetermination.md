# 01 — Sameness, compatibility, co-determination; differentiated unity

*Stage 1. Date: 2026-12-09.*

> **Plain-language summary** *(added in stage 08; the original text below is unchanged)*
>
> Each entity is modelled by how it responds across circumstances. Three ideas are compared: giving the *same* response, giving *compatible* responses, and being *co-determined* (each one's responses fully reveal the other's). *Example:* at a traffic light one party says "stop / wait / go" and another does "halt / slow / move". The roles differ, yet the two are perfectly bound together, and neither ranks above the other. The key negative result: someone who always does the *opposite* is just as tightly bound. Being bound together is not being one.

**Aim.** Examine sameness and compatibility independently (as instructed in 00 §4), look
for further candidate notions, and test whether distinct entities with different functions
and capabilities can stand in an *intrinsic* unity, as opposed to a negotiated one.

---

## 1. A minimal setting

Stage 0 (00.ARG1) showed that a single snapshot cannot tell agreement from coincidence.
So the setting must contain *variation*: a range of circumstances over which we ask how
each entity responds.

**01.DEF1 (setting).**
- A set **Ω** of *scenarios* (circumstances). Nothing is assumed about Ω except that it is a set.
- A set **I** of *entities* (participants).
- For each entity *i*, a non-empty set **Sᵢ** of possible *outputs* (what *i* can say or do), and a
  *response function* **sᵢ : Ω → Sᵢ**. Read sᵢ(ω) as "what *i* does in circumstance ω".

Different entities may have **different output sets**. This is the first, crude, place where
*difference of function or capability* can live: one entity issues words, another performs acts.

*Why functions?* A function is the simplest way to record "how something responds across
circumstances". It is not yet a commitment that entities are deterministic; that is
**01.ASM2** below.

**01.ASM1 (identity by index).** Entities are distinguished by their label *i ∈ I*, not by
their behaviour. This is option (b) of 00.THM1. *Caution:* it makes distinction cheap; it can
hold even when two entities behave identically. §6 asks when distinction is *meaningful*.

**01.ASM2 (determinism).** Each entity has exactly one response per scenario. Probabilistic or
free (non-functional) responses are deferred; this is a real restriction, since 00.ARG2 suggests
freedom may matter to agreement. *(Static setting judged inadequate: 04.REV2.)*

**01.DEF2 (kernel).** The *kernel* of a function s : Ω → S is the relation
ker s = { (ω, ω′) : s(ω) = s(ω′) },
i.e. the record of which circumstances the entity *does not distinguish*. It splits Ω into
groups of scenarios treated alike. A finer kernel (fewer pairs) means the entity discerns more.

Kernels matter because they capture *what an entity responds to*, regardless of *how* it
expresses the response (which output symbols it uses).

---

## 2. Four candidate notions of agreement

**01.DEF3 (pointwise sameness).** Given a common set A and *aspect maps* πᵢ : Sᵢ → A,
entities agree *at ω* if all πᵢ(sᵢ(ω)) are equal.

**01.DEF4 (robust sameness).** As DEF3, but at **every** ω ∈ Ω.

**01.DEF5 (compatibility).** Fix a common set **W** of *worlds* (ways things could be) and, for each
entity, a *reading* ⟦·⟧ᵢ assigning to each output x ∈ Sᵢ the set ⟦x⟧ᵢ ⊆ W of worlds consistent
with it. Entities are *compatible at ω* if some world is consistent with all of them:
⋂ᵢ ⟦sᵢ(ω)⟧ᵢ ≠ ∅. *Robustly compatible* if this holds at every ω.

**01.DEF6 (co-determination).** Entities are *co-determined* if all their kernels are equal:
ker sᵢ = ker sⱼ for all i, j. Informally: whatever one of them distinguishes, all distinguish.

DEF6 is new relative to stage 0. It is the attempt to capture the user's "intrinsic unity",
in which agreement is *not* a match between independent states but a consequence of a shared
source. The route to it is in §3.

---

## 3. From "common source" to co-determination

**First attempt.**
**01.REJ1** — *"Intrinsic unity" = "all responses derive from a common source": there is a set
W₀, a map w : Ω → W₀ (the "one will"), and role maps rᵢ : W₀ → Sᵢ with sᵢ = rᵢ ∘ w.*

*Rejected: vacuous.* Every family of entities satisfies it. Take W₀ = ∏ᵢ Sᵢ (the set of all
tuples of outputs), w(ω) = (sᵢ(ω))ᵢ (the joint response), and rᵢ = "take the i-th component".
Then sᵢ = rᵢ ∘ w holds for **any** entities whatsoever, including total strangers. A definition
satisfied by everything distinguishes nothing.

This is the kind of definition the brief warns about (true by construction). What made it
vacuous: the "source" was allowed to be the mere *collection* of the parts. A genuine source
should be recoverable from each participant, not just assembled from all of them together.

**Second attempt.** Require that *each* participant, on its own, carries the whole.

*(01.THM1 needs a non-empty output type; machine-checked as `factorisation`: 24.REV4.)*

**01.THM1 (factorisation lemma; standard).** For s : Ω → S and t : Ω → T with T non-empty,
there is a function f : S → T with t = f ∘ s **if and only if** ker s ⊆ ker t.
In words: t can be computed from s exactly when s distinguishes at least everything t does.

*Proof.* (⇒) If s(ω) = s(ω′) then t(ω) = f(s(ω)) = f(s(ω′)) = t(ω′).
(⇐) For y in the image of s, let f(y) be the value t(ω) for any ω with s(ω) = y; the hypothesis
makes this the same for every such ω, so no arbitrary choice is involved. For y outside the image,
let f(y) be a fixed element of T. Then t = f ∘ s. ∎

**01.THM2 (each carries the whole ⇔ co-determination).** Let J : Ω → ∏ᵢ Sᵢ be the joint
response J(ω) = (sᵢ(ω))ᵢ. Then J can be computed from **every** single sᵢ if and only if the
entities are co-determined (DEF6).

*Proof.* ker J = ⋂ⱼ ker sⱼ (two scenarios get the same joint response iff every entity treats them
alike). By THM1, J factors through sᵢ iff ker sᵢ ⊆ ⋂ⱼ ker sⱼ, i.e. ker sᵢ ⊆ ker sⱼ for every j.
If this holds for every i, then ker sᵢ ⊆ ker sⱼ and ker sⱼ ⊆ ker sᵢ, so all kernels are equal.
Conversely, if all kernels are equal, each equals the intersection. ∎

So co-determination is the non-vacuous version of "common source": the whole joint response
— the "will" in the only sense this setting knows — is fully present in each participant.

**01.PHIL1** — This is a structural analogue of "each Person possesses the whole divine will",
not a model of it. It holds relative to the chosen Ω (see 01.OPEN3).

---

## 4. Differentiated unity: can roles differ without rank?

**01.THM3 (equal discernment).** If entities are co-determined, then for every i, j there is a
bijection (a one-to-one correspondence) f_ij between the image of sᵢ and the image of sⱼ with
sⱼ = f_ij ∘ sᵢ, and f_ji is its inverse. In particular all images have the same size.

*Proof.* Equal kernels give, by THM1, maps both ways: sⱼ = f_ij ∘ sᵢ and sᵢ = f_ji ∘ sⱼ. On the
image of sᵢ, f_ji ∘ f_ij is the identity (apply both to sᵢ(ω)); likewise the other way. ∎

**01.DEF7 (determination order).** Write i ≽ j ("i determines j") if sⱼ can be computed from sᵢ,
equivalently ker sᵢ ⊆ ker sⱼ. This is a *preorder*: reflexive and transitive, but two distinct
entities may each determine the other. It is the most natural structural candidate for
"superiority": an entity that determines another but not conversely knows strictly more.

**01.THM4 (no superiority under co-determination).** In a co-determined family, i ≽ j and j ≽ i
for all i, j. No entity is strictly above another. *Proof:* immediate from DEF6/DEF7. ∎

**01.CEX1 (inhabited model of differentiated unity).**
Ω = {red, amber, green}. Entity 1 speaks: S₁ = words,
s₁ = red↦"stop", amber↦"wait", green↦"go". Entity 2 acts: S₂ = motions,
s₂ = red↦halt, amber↦slow, green↦move.
Different output sets (different *function*), equal kernels (co-determined), neither ranks above
the other (THM4), and the "will" — the full pattern of response — is recoverable from either.
So *differentiated function with equal standing* is consistent in this setting. ✔

**01.ARG1 (what can and cannot differ).** THM3 says co-determined entities must have equal
*discernment*: the same capacity to tell circumstances apart. They may differ in the *form*
of their outputs, i.e. in what they do. So, in this setting:

> differences of function are possible; differences of *informational* capability are not.

If "different capabilities" means "able to discern different things", it contradicts
co-determination. If it means "able to do different kinds of things", it does not. This is
a finding about the concepts, not a choice. The user's phrase "different capabilities"
therefore needs splitting (01.OPEN5).

**01.THM5 (authority is not recoverable from co-determination).** In a co-determined family,
the determination relation is symmetric (THM3, THM4). Hence any asymmetric relation among the
entities, e.g. "i sends j", "i gives to j", "j acts on i's authority", is **additional data**,
not definable from the response functions and their kernels.
*Proof:* any relation definable from the kernels alone is preserved under swapping two entities
with equal kernels; an asymmetric relation is not. (Strictly: relations definable from kernels
only, which is the vocabulary of this setting so far.) ∎

**01.PHIL2** — This is suggestive. In this setting "authority without superiority" is
*consistent* (asymmetric extra data on top of a symmetric determination order), but authority
**cannot be derived**: it must be an independent primitive. That is a candidate answer to the
brief's question whether authority is fundamental, *relative to this setting*. Theologically
it echoes the classical view that the Persons are distinguished only by relations of origin
(Aquinas, *Summa Theologiae* I, qq. 28–40) **[REF?]**, but nothing mathematical depends on this. *(Demoted in 02.REV1: the user's source is Scripture, not scholarship.)*

---

## 5. How the notions relate (and fail to relate)

**01.CEX2 (co-determined but opposed).** Modify CEX1: entity 2′ has
s₂′ = red↦move, amber↦move-faster, green↦halt.
Kernels are still equal, so 1 and 2′ are **co-determined**: 2′'s behaviour is completely bound
to 1's. Yet 2′ does the opposite of what 1 says. With readings giving a common world-set W
(worlds where the vehicle stops, moves, etc.) and "stop"/halt reading to the same worlds,
1 and 2′ are **incompatible in every scenario**.

**01.THM6 (co-determination is meaning-blind).** If gᵢ : Sᵢ → Sᵢ′ is any one-to-one map, replacing
sᵢ by gᵢ ∘ sᵢ does not change ker sᵢ. Hence co-determination is unchanged by arbitrary relabelling
of outputs, and no property defined from kernels alone can distinguish obedience from defiance,
unity from perfect opposition. *Proof:* gᵢ(sᵢ(ω)) = gᵢ(sᵢ(ω′)) iff sᵢ(ω) = sᵢ(ω′), as gᵢ is one-to-one. ∎

**01.PHIL3** — Being *bound together* is not being *one*. A perfect enemy, who always does the
opposite, is as tightly bound as a perfect friend. Whatever the brief calls love or the absence
of rivalry is not captured by dependence alone; it needs something about the **meaning or
direction** of responses. This is, so far, the most important result of the stage.

**01.REJ2** — *"Intrinsic unity" = co-determination.* Rejected as **sufficient** (CEX2).
Retained as a candidate **necessary** component (01.CONJ1).

**01.CEX3 (compatible but not co-determined; the stopped clock).** Ω = {0, 1}; s₁ constant 0;
s₂ = identity; every output read as "all of W". Robustly compatible, and pointwise the same at
ω = 0, but kernels differ: entity 1 responds to nothing. Same-looking at one moment, not unified.

**01.CEX4 (same output, different meaning).** Both entities output "yes", but ⟦yes⟧₁ and ⟦yes⟧₂
are disjoint (they answer different questions). Pointwise sameness holds, compatibility fails.
**01.THM7:** pointwise sameness implies compatibility *if* the entities share the same output set,
the same reading, and the readings are non-empty. *Proof:* equal outputs then have equal,
non-empty readings, whose intersection is that reading. ∎
Without a *shared reading*, sameness of words is not agreement (equivocation).

**Summary of implications** (✔ proven, ✘ counterexample):

| From → To | Pointwise same | Robust same | Compatible | Co-determined |
|---|---|---|---|---|
| Pointwise same | — | ✘ (CEX3) | ✘ (CEX4); ✔ with shared readings (THM7) | ✘ (CEX3) |
| Robust same (identity aspect) | ✔ | — | ✔ with shared readings | ✔ (equal functions) |
| Compatible | ✘ | ✘ | — | ✘ (CEX3) |
| Co-determined | ✘ (CEX2) | ✘ | ✘ (CEX2) | — |

Robust total sameness gives co-determination, but then (00.THM1) the entities behave
identically and are distinct by index only: **uniformity**, not differentiated unity.

---

## 6. A candidate for differentiated intrinsic unity

The pieces now point the same way:
- co-determination supplies *intrinsic binding* and *equal standing* (THM2, THM4);
- different output sets supply *difference of function* (CEX1);
- but binding is meaning-blind (THM6), so something must supply *shared direction*;
- compatibility under shared readings of a common world W does exactly that (CEX2 fails it).

*(Status revised in 02.REV3.)* *(Clause (a) under textual pressure: 04.REV1.)*

**01.CONJ1.** The structural core of "differentiated intrinsic unity" is:
(a) co-determination, (b) robust compatibility relative to a common world W with fixed
readings, (c) distinct output sets or distinct response functions (so distinction is not
bare index).

*Status: conjecture, and suspect.* Things to test next stage:
- Is (b) cheap? An entity whose outputs all read as "anything goes" is compatible with
  everything. Does (a) prevent this, or can a co-determined entity still be vacuous in meaning?
- Is (a) too strong? It forbids *partial* unity (one participant discerns more). Theologically
  the user wants full unity; mathematically, partial cases should still be classified.
- Does (b) need to be *collective* rather than pairwise? By 00.CEX1 these differ for 3+ participants.
- Does the conjunction avoid being true by construction, i.e. does it have non-trivial
  consequences beyond its own clauses?

**01.ARG2 (meaningful distinction).** Under ASM1, identical entities are still "distinct". In
the candidate above, distinction is *detectable* when output sets or response functions differ,
and *undetectable* (bare) when they coincide. Bare distinction seems philosophically empty; the
brief's "distinction without division" seems to need detectable distinction. Proposed: require
(c). Not adopted as axiom.

---

## 7. Other notions of agreement not yet examined

Recorded so they are not lost. None selected.

- **Equilibrium / fixed point:** agreement as a state no participant would unilaterally leave
  (Nash equilibrium). Captures stability, not intrinsic unity.
- **Common knowledge:** agreement that each knows, each knows the other knows, and so on.
  Lewis, *Convention* (1969) **[REF?]**; Aumann, "Agreeing to Disagree", *Annals of Statistics*
  4(6), 1976 **[REF?]**. Relevant to 00 question "agreement without mutual knowledge".
- **Consensus processes:** agreement as the limit of iterated averaging of opinions.
  DeGroot, "Reaching a Consensus", *JASA* 69, 1974 **[REF?]**. Agreement as achievement, the
  opposite of the user's intrinsic picture, which makes it a useful contrast case.
- **Aggregation / social choice:** whether individual positions combine into a collective one.
  Arrow, *Social Choice and Individual Values* (1951) **[REF?]**; impossibility results live here.
- **Gluing / sheaf-type consistency:** local positions that agree on overlaps and assemble
  into a whole. Natural home for 00.CEX1 and for CONJ1(b) in the collective form.
- **Symmetry:** entities related by symmetries of a whole. Probably wrong for differentiated
  roles, since symmetric entities are interchangeable. Worth testing as a contrast.

References marked [REF?] are from recollection and must be checked before being relied on.

---

## 8. Revisions to stage 0

None. 00.ARG1 (need for variation) was used as the motivation for DEF1, and is consistent with
what was found. 00.OPEN2 receives a provisional answer (ASM1, index), flagged as cheap (ARG2).

---

## 9. Open questions

- **01.OPEN1** What supplies "shared direction" in general? Readings into a common world
  (DEF5) are one option. Evaluation (each entity *values* outcomes) is another, and is
  where "recognition of another's good" and "absence of rivalry" might live.
- **01.OPEN2** *Internal vs external source.* *(Partly answered in 08.REV7 via interventional tracking, G3.)* Two accurate clocks are co-determined, but by
  an *external* common cause (time), not an internal unity. Is there a structural difference
  between "bound by a shared nature" and "bound by tracking the same outside thing"? The
  setting cannot yet tell them apart.
- **01.OPEN3** *Dependence on Ω.* Co-determination is relative to the chosen scenario set. Two
  entities may be co-determined over a small Ω and not over a larger one. What is the right Ω,
  and is "intrinsic" unity unity over *all* possible scenarios?
- **01.OPEN4** What is the extra data that carries authority (THM5)? A directed relation of
  origin, a direction on the bijections f_ij, something else? Does it have to satisfy any laws?
- **01.OPEN5** Split "capability" into *discernment* (forced equal under co-determination) and
  *power to act* (free to differ). Is that split correct and exhaustive?
- **01.OPEN6** Lifting ASM2: what changes if responses are not functions (freedom, choice,
  restraint as a gap between possible and actual)?

## 10. Proposed next stage

Test 01.CONJ1, starting with the question it most depends on, 01.OPEN1: what distinguishes
unity from perfect opposition when both are equally binding? Begin with readings into a common
world. Then consider whether an evaluative notion ("good") is needed in addition, or derivable.
