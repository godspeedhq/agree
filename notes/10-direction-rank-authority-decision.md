# 10 — Direction, rank, authority, leadership; distinguishing; must there be a decision?

*Stage 10. Date: 2026-12-09.*

## Plain-language summary

The user accepted the warning of stage 09 that symmetry must not simply replace asymmetry as a
foundation: the theory should hold both without privileging either. This stage takes up three
threads.

1. **Four relations kept apart.**
   - *Direction:* a relation that runs one way (giving, sending, showing).
   - *Rank:* one party is greater than another.
   - *Authority:* one party has committed to keep its will within another's.
   - *Leadership:* one party is the only one whose will makes a difference.

   We test every "does X imply Y?". Most implications fail, and each failure has a small example.
   A few hold:
   - rank always brings a direction with it, namely the rank itself;
   - one-sided authority and leadership are directional;
   - authority plus commands gives leadership.

   Two results are less obvious:
   - **Mutual authority** (each committed to stay within the other's will) forces the two wills to
     be identical, but it does not fix what they contain. This is the "anchor" problem again.
   - **A leader who delegates** cannot co-exist with genuine agreement unless the others' wills
     depend on the leader's. So leadership with delegation needs something like authority.

2. **Is direction really needed to tell two identical things apart?** Only on one reading of "tell
   apart". Philosophers distinguish three grades, following Quine.
   - Telling *which is which*, so that each can be described uniquely, needs direction, as stage 08
     proved.
   - Establishing *that there are two* needs only a two-way relation that nothing bears to itself.
     *Example:* two points one metre apart. "Is one metre from" holds both ways, yet nothing is one
     metre from itself, so there must be two.
   - If identity is simply given, nothing is needed at all.

   Stage 08's result depended on the first reading, which was an assumption.

3. **Must every relationship produce a decision?** No. Stage 09 said a leader is sometimes the only
   way to break a tie. That is true only if we also demand a single decision among the real options.
   Three things cannot all hold together:
   - treating parties alike;
   - treating options alike;
   - always picking exactly one option.

   Allow **abstention** (the default happens), **deferral** (decide later) or **unresolved
   disagreement**, and the need for a leader disappears. Nothing in the structure of agreement
   requires a decision. Something always happens, though: in a world that moves on, "no decision"
   is itself an outcome, namely the default.

---

## 1. Definitions

Parties N, matters M. On each matter m, each party i has a will Lᵢ ⊆ X (09.ASM1).

*(10.DEF1 indexed by matter, interval and condition; 26.REV2.)*

**10.DEF1.**
- **Direction:** a relation R on N that is not symmetric: some i R j without j R i.
- **Rank:** a preorder ≽ on N (perhaps per matter, ≽_m). It is *non-trivial* if some i ≻ j (i ≽ j and
  not j ≽ i).
- **Authority:** Auth_m(i, j) iff j is committed (08 §5.3) to keep Lⱼ ⊆ Lᵢ on m. It is *one-sided* if
  Auth_m(i, j) holds and Auth_m(j, i) does not.
- **Leadership:** Lead_m(i) iff, under the rule f_m in force, i is the only difference-maker (09.DEF3).
  Write i ⊳_m j if Lead_m(i) and j ≠ i.

---

## 2. Implications and their failures

**10.THM1 (rank brings direction) [general].** A non-trivial rank is itself a directional relation:
its strict part ≻ is asymmetric. *Proof:* i ≻ j excludes j ≻ i. ∎

**10.REV1 (of 09.CEX2, row "rank without direction").** That row is inaccurate as worded. Rank always
supplies one directional relation, the rank itself. The correct claim is weaker: rank need not bring
a direction in any **agreement-relevant** relation (deference, information, origin). *Model:* a is
greater than b in capability; neither defers to, informs or originates the other.

**10.THM2 (mutual authority is coincidence without content) [general].** If Auth_m(i, j) and
Auth_m(j, i) both hold and are honoured, then Lᵢ = Lⱼ. The two commitments together do not
determine which set this is.
*Proof:* Lⱼ ⊆ Lᵢ and Lᵢ ⊆ Lⱼ. Every common set satisfies both commitments. This is 08.THM1 in the
language of authority. ∎

So authority need not be directional. Mutual authority is possible, and it is **committed
sameness**. Its content must be anchored elsewhere (09.REV2; stage 12).

**10.THM3 (authority with commands gives leadership) [model].** Suppose that on m:
- every j ≠ i stands under Auth_m(i, j), honoured;
- Lᵢ is always a single point (a command);
- the rule is fitting (09.DEF5).

Then i is the only difference-maker, so Lead_m(i).
*Proof:* the honoured commitments give Lⱼ ⊆ Lᵢ = {x}. Wills are non-empty, so A(P) = {x} and the result
is x whatever the others will. Changing Lᵢ changes x. ∎

> **[REV] 39.REV3.** On the honoured domain, changing Lᵢ forces Lⱼ to change too, so i is not a
> difference-maker under 09.DEF3 as written. THM3 holds for total difference-making (39.DEF1).

Without commands, authority does **not** give leadership. With delegation (|Lᵢ| ≥ 2), each deferrer
chooses within Lᵢ and is a difference-maker (04.THM3(b); 09.CEX2).

*(10.THM4 assumes finitely many parties in its first step: 24.REV1. Part (a) is machine-checked as `leader_cannot_delegate`.)*

**10.THM4 (leadership with delegation needs dependence) [general].** Let f be fitting, with i the only
difference-maker on a domain D of profiles. Then on D, whenever A(P) ≠ ∅, every Lⱼ contains g(Lᵢ),
where g(Lᵢ) := f(P). Hence:
- (a) on the **unrestricted** domain (every party may will any non-empty set, independently), Lᵢ must
  always be a single point;
- (b) if the leader is to delegate (|Lᵢ| ≥ 2), the domain must be **restricted**: the others' possible
  wills must depend on the leader's.

*Proof.* f depends only on Lᵢ, so f(P) = g(Lᵢ), and fitting gives g(Lᵢ) ∈ Lⱼ whenever A(P) ≠ ∅. For (a),
suppose |Lᵢ| ≥ 2 and take Lⱼ = Lᵢ \ {g(Lᵢ)} (all others equal to X). Then A(P) ≠ ∅ but g(Lᵢ) ∉ Lⱼ, a
contradiction. (b) restates (a). ∎

**Reading.** Leadership that coexists with genuine agreement and with delegation needs the others' wills
to **depend** on the leader's. When that dependence is a commitment of the others, it is authority. The
alternatives are:
- **override:** the rule is not fitting, and the result may lie outside a party's will. That violates
  J1 (09.DEF6), so it is not agreement;
- **command-only:** agreement simply fails whenever the others do not admit the command.

**10.THM5 (when leadership or authority induces rank) [general].** Let ⊳ be the union over matters of
the leadership relations (or the one-sided authority relations). Some strict rank contains ⊳ **iff** ⊳
has no cycle i₁ ⊳ i₂ ⊳ … ⊳ i₁.
*Proof:* a relation extends to a strict partial order iff its transitive closure is irreflexive, which
holds iff there is no cycle. ∎

*Example of failure:* A leads on cooking and B on travel. Then A ⊳ B and B ⊳ A, and no rank is induced.

**10.CEX1 (the remaining non-implications).**

| From ⇒ to | Holds? | Witness |
|---|---|---|
| Direction ⇒ rank | ✘ | three-cycle of giving a→b→c→a; any rank generated by it is trivial |
| Direction ⇒ authority | ✘ | a shows b what a does; b's will is its own |
| Direction ⇒ leadership | ✘ | as above; both are difference-makers |
| Rank ⇒ direction | ✔ | THM1 (but not in agreement-relevant relations: REV1) |
| Rank ⇒ authority | ✘ | greater capability, no deference. Any bridge "the greater has authority" is an extra principle, normative (T_N) or conventional |
| Rank ⇒ leadership | ✘ | same model |
| Authority ⇒ direction | ✘ in general; ✔ if one-sided | THM2 (mutual authority) |
| Authority ⇒ rank | only if acyclic across matters | THM5 |
| Authority ⇒ leadership | ✘; ✔ with commands | 09.CEX2; THM3 |
| Leadership ⇒ direction | ✔ | ⊳ is asymmetric: if i is the only difference-maker, j is not |
| Leadership ⇒ rank | only if acyclic across matters | THM5 |
| Leadership ⇒ authority | ✘ (override, command-only); with fitting rules and delegation, dependence is needed | THM4 |

**10.PHIL1.** Of the four, **direction** is the weakest and implies nothing else. Rank, one-sided
authority and leadership each bring direction with them, so "direction-free" theories exclude all
three. Conversely, the presence of direction in a relationship is no evidence of rank, authority or
leadership. This is now a theorem-backed distinction, not only a caution.

---

## 3. Does distinguishing identical entities need direction?

The user asks whether 08.THM5 (two entities sharing everything can be distinguished by their relations
only through a one-directional relation) is forced, or follows from assumptions.

### 3a. Three grades of discernibility

Following Quine, "Grades of Discriminability", *Journal of Philosophy* 73 (1976). **[REF✓]** for
existence and the definitions as reported by secondary sources (the m-phi blog post "Weak
Discernibility" and Caulton & Butterfield, arXiv:1106.3862); the paper itself was not read.

**10.DEF2.** In a structure, a and b are
- **absolutely discernible** if some property, definable in the structure, holds of one and not the
  other;
- **relatively discernible** if some definable relation R has R(a, b) and not R(b, a);
- **weakly discernible** if some definable *irreflexive* relation R has R(a, b). R may be symmetric.

**10.THM6 (the grades are ordered) [general].** Absolute ⇒ relative ⇒ weak. Weak discernibility
implies a ≠ b.
*Proof.*
- If φ holds of a and not of b, let R(x, y) := φ(x) ∧ ¬φ(y). Then R(a, b) holds and R(b, a) does not.
- If R(a, b) and not R(b, a), let R′(x, y) := R(x, y) ∧ ¬R(y, x). R′ is irreflexive and R′(a, b) holds.
- If a = b, an irreflexive R cannot have R(a, b). ∎

For finite structures, absolute discernibility amounts to a and b lying in different orbits of the
automorphism group. This is the setting of 08.THM4–6 (standard fact; stated without proof here).

### 3b. Where 08.THM5 sits

08.THM5 is a theorem about **absolute** discernibility (rigidity) of two entities whose monadic
properties agree. The swap of the two is an automorphism of every symmetric relation, so symmetric
relations cannot make them absolutely discernible.

**10.THM7 (symmetric relations can ground distinctness) [general].** Two entities sharing every monadic
property, related by a single symmetric **irreflexive** relation, are weakly discernible and therefore
numerically distinct. They are not absolutely discernible.
*Example:* two points at distance 1, under the relation "is at distance 1 from". *Proof:* THM6, and
the swap is an automorphism. ∎

**10.ARG1 (answer to the user's challenge).** The requirement of direction follows from three
assumptions, each of which can be dropped:

| Assumption | If dropped |
|---|---|
| (D1) to distinguish = to individuate absolutely, so that each can be uniquely described | weak discernibility: a symmetric irreflexive relation grounds *that* there are two, without saying *which is which* |
| (D2) identity is grounded in qualitative structure (no primitive identity) | primitive identity (08 §11 fork): distinct with no distinguishing relation at all |
| (D3) the two form a closed system | relations to further entities can individuate (08.THM6) |

So 08.THM5 holds as stated, but its interpretation in 08 §9e, point 3 ("symmetric relations …
cannot express distinction between two") needs qualifying.

**10.REV2 (of 08 §9e, point 3).** Corrected: symmetric relations cannot **individuate** two entities
that share everything else, but if irreflexive they can **ground their numerical distinctness**.
Whether a given symmetric relation is irreflexive is now a question that matters. For example, does
mutual indwelling hold of each with itself? The verses examined do not state this, and no answer is
offered.

**10.PHIL2 (a cost recorded).** Weak discernibility is disputed. Hawley ("Weak discernibility",
*Analysis* 66 (2006) 300–303 **[REF✓]**, existence via a secondary listing) and others ask whether an
irreflexive relation *grounds* distinctness or *presupposes* it: to say R holds "between them" may
already assume there are two. Saunders ("Are quantum particles objects?", *Analysis* 66 (2006) 52–63
**[REF✓]**) defends it for identical particles. This is 08.CIRC2-type circularity in a new place, and
it is left open (10.OPEN2).

**10.PHIL3.** The three grades give three precise meanings of "distinct but not divided":
- weakly discernible: two, but with no property or direction to tell which is which;
- relatively discernible: two, told apart only by how they stand to each other;
- absolutely discernible: two, each uniquely describable.

The mathematics does not choose among them.

---

## 4. Must there be a decision?

### 4a. The trilemma

**10.DEF3.** A rule f on profiles is **resolute** if it always returns exactly one **substantive**
option (an element of X). Anonymity, neutrality and fitting are as in 09.DEF5.

*(10.THM8 needs anonymity on the disagreement profile, but not on the indifference profile: 24.REV2.)*

**10.THM8 (anonymity, neutrality, resoluteness cannot all hold) [general].** Two parties,
X = {x, y}, and the profile P = ({x}, {y}) (open disagreement), or P = ({x,y}, {x,y}) (agreement with
indifference). No rule is anonymous, neutral and resolute at P.
*Proof.* Let σ swap x and y. Swapping the parties turns P into σP. Anonymity gives f(σP) = f(P), and
neutrality gives f(σP) = σf(P). So σf(P) = f(P). But σ fixes neither x nor y. (For the second profile,
σP = P directly.) ∎

This is the two-person case of a known general result. For strict rankings by n individuals over m
alternatives, an anonymous, neutral, resolute rule exists iff m cannot be written as a sum of divisors
of n greater than 1 (Moulin, as cited by Ozkes & Sanver 2020 **[REF✓]** for the statement as cited;
an alternative gcd(n, m!) = 1 form appears in sources with an efficiency condition added; the forms
were not reconciled here). Check: n = 2 and m = 2 gives 2 = 2, so no rule exists, as in THM8. n = 3
and m = 2 gives a rule (majority).

**10.THM9 (a default dissolves the trilemma) [general].** Add an outcome d ∉ X, the **default**: what
happens if no substantive option is chosen. Treat d as fixed by every relabelling of X. Then
f(P) := the unique element of A(P) if A(P) is a single point, and d otherwise, is anonymous, neutral
and total.
*Proof:* relabelling parties does not change A(P). Relabelling options maps singletons to singletons
and fixes d. ∎

f is not **fitting** when A(P) has two or more points, unless d is itself in every will. So there are
four desiderata:
- anonymity: no leader;
- neutrality: no favoured option;
- resoluteness: a substantive decision;
- fitting: the result is in everyone's will.

Each way out drops one: leadership drops anonymity, convention drops neutrality, abstention drops
resoluteness, and override drops fitting.

**10.REV3 (of 09.THM2 reading and 09 §9, point 4).** Stage 09 said a leader "may be the only available
anchor". Corrected: a leader is needed only if **(i)** a substantive decision is required
(resoluteness), **(ii)** no option is favoured by any shared convention or chance device, and
**(iii)** the rule must be fitting. Condition (i) is an added requirement, not part of the structure
of agreement. The user's suspicion is **upheld**.

### 4b. Abstention, deferral, unresolved disagreement

Work in the branching structure (08 P1). Something always happens: every history continues.

**10.DEF4.**
- **Abstention:** the group realises the **default history**, the one that follows when no joint
  choice is made. It is an *agreement* iff the default lies in every will; otherwise it is a
  non-decision.
- **Deferral:** at moment t the group chooses a history in which the substantive choice is still
  available at some t′ > t. It is possible iff the relevant options persist (they are in Cap at t′).
- **Unresolved disagreement:** A(P) = ∅, and the profile persists over time.

**10.THM10 (when a decision is forced) [general].** A substantive decision is forced at t iff every
history through t realises some element of X by a given time: there is no default history and no
deferral, as with a deadline. *Proof:* definition. ∎

**10.ARG2 (legitimacy, structurally).** The structural theory T_S contains no principle that A(P) ≠ ∅,
or that every moment must close a choice. So abstention, deferral and unresolved disagreement are all
**admissible** states. They are not failures of the theory. Whether any of them is *good* is a T_N
question (08.THM2). Three points:
- Unresolved disagreement **is compatible with the relationship enduring**. The Act/Pref layers and
  the Commit/Trust layers are independent (07.CEX1–2).
- Deferral has a cost structure: options may expire. It is the agreement-level analogue of 05's lag.
- Abstention is never "nothing happens". It is choosing the default, which may itself favour a party
  (a status quo is rarely neutral among parties). So abstention can hide an asymmetry. *Example:* if
  the default is "the house stays as Ann arranged it", abstention favours Ann.

**10.THM11 (disagreement in will can be stable under full knowledge) [model].** Under F-W (wills
primitive), any profile with A(P) = ∅ is consistent with every party knowing the whole profile, and
with this being common knowledge.
*Proof:* in F-W, knowledge does not enter the definition of wills. ∎

Contrast: Aumann's theorem (09.REM2) shows that agents with a common prior cannot "agree to disagree"
about **probabilities** once their posteriors are common knowledge. Nothing analogous holds for wills
or evaluations without a common standard playing the role of the prior. So disagreement in belief is
unstable under common knowledge, but disagreement in will need not be. This is a structural
difference between the Know layer and the will layer.

---

## 5. Fundamental vs important

None of direction (as an instance), rank, authority or leadership is primitive: each is defined from
will, commitment and rule. Direction-type relations (giving, sending, origin) come from the branching
structure and agency (08 §5.2). That they are derived says nothing about their importance. 08.THM5
and §3 show that, on the strongest reading of "distinguish", a directional relation is what
individuates two who share everything else.

## 6. Revisions

- **10.REV1**: 09.CEX2 row "rank without direction" corrected (THM1).
- **10.REV2**: 08 §9e point 3 qualified: symmetric irreflexive relations ground numerical distinctness
  (THM7, ARG1).
- **10.REV3**: 09 §9 point 4 and the reading of 09.THM2. Leadership is needed only under an imposed
  requirement of resolute decision (THM8–10).

## 7. Open questions

- *(10.OPEN1 answered in 17.THM1: for will sets, no such rule exists for any n ≥ 1 when |X| ≥ 2.)*
- **10.OPEN1** For n parties and will profiles (sets, not rankings), characterise exactly when an
  anonymous, neutral, fitting, resolute rule exists. Is it the will-set analogue of Moulin's condition?
- **10.OPEN2** Does weak discernibility ground distinctness or presuppose it (PHIL2)? Does the answer
  depend on the identity fork (reductive vs primitive)?
- **10.OPEN3** Is the default history ever neutral among parties? If not, is abstention a hidden form
  of priority (ε)?
- **10.OPEN4** Rank was left undefined in content ("greater"). Is rank anything more than a preorder
  derived from capability, leadership or authority, or does it need its own primitive? (Do not add one
  merely to close this.)
