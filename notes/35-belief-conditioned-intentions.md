# 35 — Intentions conditioned on belief

*Stage 35. Date: 2026-12-10.*

## Plain-language summary

Stage 33 showed that if each party intends only when it **knows** the others intend, then they all
intend at exactly the same times, and wherever they do it is common knowledge. The first half used
the fact that knowledge cannot be wrong. Real parties mostly act on **belief**, which can be wrong.
This stage asks what survives (33.OPEN1). Everything is machine-checked in `lean/Agree/Belief.lean`.

1. **Coincidence fails.** One party can intend, believing wrongly that the other does, while the
   other does not. *Example:* I set off for the meeting because I am sure you are coming; you have
   stayed at home. Under belief, "we both intend" can be one-sided: **mistaken participation**.

2. **The publicity survives, with one extra condition.** Suppose each party believes its own
   dispositions: it is never willing while believing it is unwilling. Then:
   - wherever a party intends, it believes that **all** intend;
   - wherever all intend, it is **common belief** that all do.

   Knowledge becomes belief, and nothing else changes. Only one fact about knowledge was needed for
   this part: that more knowledge never makes a conclusion harder to reach (monotonicity).

3. **Without self-belief, even that fails.** A party that is willing but believes it is not can end
   up intending without believing that both intend. This is the first hidden assumption of the
   stage: parties must see their **own** willingness correctly, even if they misjudge everyone
   else's.

So under belief there are two separate things:
- the **structure** (common belief wherever all intend) is kept;
- the **guarantee** (one party intends only if all do) is lost.

Stage 16 asked about agreements "achieved by mistake about others' wills" (16.OPEN1). Here they
appear: a party can take part in a joint intention that does not exist.

---

## 1. Definitions

**35.DEF1 (belief).** Agent i has information πᵢ and a set plᵢ of plausible states. i *believes* φ at ω
if φ holds at every plausible state that i cannot tell apart from ω. If every information cell
contains a plausible state, this is the standard KD45 belief (consistent and introspective, but not
factive).
- Positive introspection (Bφ ⊆ BBφ) holds in general (`B_B`).
- Both counterexamples below satisfy the cell condition, as can be checked by inspection.

**35.DEF2.** Interdependent intentions conditioned on belief:
Xᵢ = Iᵢ ∩ {ω : for every j ≠ i, i believes Xⱼ at ω} (33.DEF2 with belief for knowledge).

**35.DEF3 (self-belief).** Iᵢ ⊆ Bᵢ Iᵢ: wherever i is disposed, i believes it is.

## 2. Results

**35.THM0 (`cg_of_transparent`) [general].** For any family of **monotone** operators, an event
contained in "every operator holds of it" lies in its common closure (all iterates). This generalises
33.THM1: neither factivity nor partitions is needed. ✓L (constructive)

**35.THM1 (`interdependentB_common`) [general, KD45 not even required: only monotonicity and
positive introspection].** Under self-belief:
- (a) Xᵢ ⊆ Bᵢ(⋂ⱼ Xⱼ): whoever intends believes that all intend;
- (b) ⋂ⱼ Xⱼ ⊆ CB(⋂ⱼ Xⱼ): wherever all intend, that all intend is common belief.

*Proof.*
- First, Xᵢ ⊆ BᵢXᵢ. i believes its disposition (self-belief), and believes that it believes the
  others intend (positive introspection).
- Then Xᵢ ⊆ BᵢXⱼ for every j, including i. Belief distributes over intersections, so Xᵢ ⊆ Bᵢ(⋂ⱼ Xⱼ).
- Hence ⋂ⱼ Xⱼ is contained in "everyone believes it", and THM0 applies. ∎ ✓L

> **[REV] 36.REV5, 36.REV7.** The proof also uses closure of belief under intersection. And THM2's
> model satisfies self-belief, so coincidence fails from non-factivity alone.

**35.COR1.** Since ⋂ⱼ Xⱼ ⊆ CB(⋂ⱼ Xⱼ), monotonicity gives Xᵢ ⊆ Bᵢ CB(⋂ⱼ Xⱼ). Whoever intends believes
that the joint intention is common belief, rightly or wrongly. *(Immediate from THM1 and `B_mono`;
not separately stated in Lean.)*

**35.THM2 (`interdependentB_not_coincide`) [model].** Two states and two parties.
- Party A sees nothing and finds only the first state plausible. Party B sees the state.
- A is always disposed; B is disposed only at the first state.
- The intentions X_A = everything and X_B = {first state} solve the equations.

At the second state A intends, believing wrongly that B does. **Coincidence (33.THM3(a)) fails under
belief.** ✓L

**35.THM3 (`interdependentB_needs_self_belief`) [model].** Two states, neither party sees anything.
- A is disposed only at the first state, but finds only the second plausible. So A does not believe
  its own disposition.
- B is always disposed and finds only the first state plausible.

At the first state both intend, and A does not believe that both do. Not even mutual belief holds.
**Self-belief is needed for THM1.** ✓L
In this model A intends while believing it does not intend. That is a structural symptom of failed
self-belief, not an extra assumption.

## 3. What follows

**35.ARG1 (knowledge vs belief, separated).** 33.THM3 combined two results, which now come apart:

| | knowledge (33) | belief (35) |
|---|---|---|
| one intends ⇒ all intend (coincidence) | yes (factivity) | **no** (THM2) |
| all intend ⇒ common knowledge / belief | yes | yes, given self-belief (THM1) |
| whoever intends takes the joint intention to be common | yes, and correctly | yes, possibly wrongly (COR1) |

**35.ARG2 (mistaken participation, 16.OPEN1).** In THM2, A is in a state that, from the inside, is
exactly like taking part in a joint intention: A believes all intend, and believes this is common
belief. But there is no joint intention. So "taking part", described from one party's attitudes alone,
does not settle whether there is anything to take part in. Stage 16 listed "agreement achieved by
mistake about others' wills" as a test case for sufficiency. It is now a precise structure: J1–J4 can
hold for one party's intention while the joint event is empty at that state.

**35.ARG3 (formation, compared with 33.ARG2).** Halpern–Moses concerns **knowledge**. Common
**belief** can arise cheaply, without any public event, if the parties simply believe what they
expect (THM1 needs no communication at all). So the formation problem of 33.ARG2 is replaced by a
**reliability** problem: belief-conditioned joint intention can form without a public basis, but it
may be mistaken. Whether this matches Monderer & Samet's common p-belief, and how Rubinstein's e-mail
game behaves here, is 33.OPEN2. Not checked.

> **[REV] 36.REV6.** "THM1 needs no communication at all" is withdrawn: the model has no time. THM1
> shows that common belief follows from the attitudes alone, with no public event in the model.

**35.PHIL1 (kept open).** Do the relationships that motivate the investigation run on knowledge or on
belief? The mathematics says the choice matters in one precise place. With knowledge, joint intention
is never one-sided. With belief, it can be, unless the beliefs about one another are also guaranteed
true, which is knowledge again. Stated conditionally, not as a reading.

## 4. Audit

- **Hidden assumption found:** self-belief (35.DEF3) in the belief case. In the knowledge case it was
  not needed, because factivity gave coincidence directly.
- **Vacuity:** with one party the equations reduce to X = I, and THM1(b) says I ⊆ CB(I). That follows
  from self-belief alone. It is not vacuous, but it is trivial.
- **Restatement?** THM0 is a generalisation of 33.THM1 with the same proof. It is recorded as such.
- **Axioms:** the THM1 proof splits on j = i (decidable equality of parties), hence choice. THM0 is
  constructive.

## 5. Revisions

- **35.REV1 (of 33.OPEN1)**: answered (ARG1).
- **35.REV2 (of 33.THM1)**: generalised to any monotone operators (THM0).
- **35.REV3 (of 16.OPEN1)**: mistaken participation given a precise form (ARG2).

## 6. Open questions

- *(Answered for the messenger channel in 49: threshold (1 − ε)/(2 − ε).)* **35.OPEN1** Probabilistic conditioning (33.OPEN2 continued): with p-belief, is there a threshold p
  above which THM1's structure survives?
- **35.OPEN2** Is self-belief a substantive condition on agents, or part of what it is to have a
  disposition? If the second, should Iᵢ be defined to be Bᵢ-measurable?
