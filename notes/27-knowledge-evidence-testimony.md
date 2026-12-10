# 27 — Knowledge, evidence and testimony

*Stage 27. Date: 2026-12-10.*

## Plain-language summary

The user asked how agreement relates to **incomplete knowledge**. They asked for six things to be kept
apart:
- what is true;
- what a party knows;
- what it believes;
- what it can establish through evidence;
- what it can attest to;
- what can be established collectively.

They asked whether complete knowledge is needed to take part in agreement, or whether knowledge can be
**enough for a given choice** without being complete. They asked what a **witness** is, how testimony can
give another party knowledge, and what happens with incomplete, contradictory, redundant and independent
testimony. And they warned that agreement among witnesses does not by itself establish truth.

We use the standard model of epistemic logic. Each party can tell some situations apart and not others;
it **knows** something if it holds in every situation it cannot rule out. Findings:

1. **"Enough knowledge for a choice" can be stated exactly.** A party's knowledge is sufficient for a
   choice if, in every situation, some act is acceptable throughout everything it cannot rule out
   (THM1, machine-checked). Complete knowledge is almost never required. It is required only when
   every two situations call for entirely different acts.
2. **There need be no such thing as "the least one must know".** In the machine-checked example, two
   different partial pieces of knowledge are each enough, while what they share is not. So two
   participants can each know enough, in **different and incomparable** ways (THM2). Formalising this
   also exposed a boundary: the characterisation fails if there are no acts at all.
3. **Witnessing is a different direction of dependence from determining.** A witness's report depends
   on the fact; an executor's act brings the fact about. Authorising is different again: it concerns
   others' wills, not information.
4. **Testimony gives knowledge only together with knowledge about the witness.** A hearer who cannot
   rule out that the witness is lying learns nothing from the report, however true it is (THM6,
   machine-checked). What transfers knowledge is the report **plus** the hearer's knowledge of how the
   report was produced.
5. **Redundant testimony adds nothing; contradictory testimony means someone does not know;
   unanimous testimony can be wrong.**
   - A second report that merely repeats a source adds no knowledge. This is the "common source"
     structure of stage 12, and the kernel inclusion of stage 01.
   - Two parties cannot *know* contradictory things.
   - Witnesses who all repeat one mistaken source agree perfectly, and are wrong.
6. **What a group can establish together can exceed what any member knows.** This is distributed
   knowledge (THM4). It is different from common knowledge, which stage 16 showed is needed only for
   simultaneous action over unreliable channels.

---

## 1. Six notions in one structure

Fix states Ω (histories, or moments with their pasts), the actual state ω*, and for each party i an
information function πᵢ : Ω → Cᵢ. States with the same value are indistinguishable for i (14's ~ᵢ, in
function form).

*(27.DEF1 distributed knowledge: the "sharing everything" gloss needs care; 28.REV6. Several references in 27 are now verified: 28.REF2.)*

**27.DEF1.**
- **True:** φ ⊆ Ω holds if ω* ∈ φ.
- **Knows:** Kᵢφ at ω iff φ holds at every ω′ with πᵢ(ω′) = πᵢ(ω) (`Knows`). Knowledge is factive
  (`knows_true`).
- **Believes:** a set Bᵢ(ω) of states i considers most plausible, with Bᵢ(ω) ⊆ i's cell and Bᵢ(ω) ≠ ∅.
  i believes φ iff Bᵢ(ω) ⊆ φ. Belief is **not** factive: ω* may lie outside Bᵢ(ω*). This is the KD45
  pattern **[REF? — standard]**.
- **Can establish:** i can establish φ if there is a strategy of acquiring the evidence available to
  it after which it knows φ. Here an available piece of evidence is an observable function eₖ : Ω → Eₖ,
  and acquiring it means pooling it into i's information. The set of φ that i can establish is
  monotone in the evidence available.
- **Can attest:** i has an available act whose type is a function of i's information, and which
  another party can observe. Attesting **that φ** is *sincere* if i performs it only in states where it
  believes φ, and *knowledgeable* if only where it knows φ.
- **Collectively establishable:** φ is distributed knowledge for group G at ω if the pooled
  information of G knows φ (`pool`). This is the most G could know by sharing everything **[REF? —
  Fagin, Halpern, Moses & Vardi 1995; being verified]**.

**27.ARG1 (where each lives).** "True" belongs to the world. "Knows", "believes" and "can establish"
belong to a single party. "Can attest" is a relation between a party and an audience. "Collectively
establishable" is a property of the group. The six are pairwise distinct: in each pair, a small model
separates the two (THM4 and THM6 below supply several).

## 2. Sufficient knowledge

**27.DEF2 (sufficiency).** For an admissibility correspondence adm : Ω → 𝒫(A) (in each state, the acts
that fit), information π is **sufficient** if some way of acting that depends only on π is admissible
in every state: ∃g, ∀ω, g(π(ω)) ∈ adm(ω) (`Sufficient`).

**27.THM1 (characterisation) [general; machine-checked].** If at least one act exists, π is sufficient
iff for every ω there is an act admissible at every state i cannot distinguish from ω
(`sufficient_iff`). Without any act the characterisation fails (`sufficient_iff_needs_act`). Finer
information is never worse (`sufficient_of_finer`).
- The direction "sufficient ⇒ condition" is constructive.
- The converse uses choice, to pick an act for each cell.

**27.COR1 (when complete knowledge is needed) [general].** Assume every state has at least one
admissible act. Complete knowledge (π injective) is necessary for sufficiency iff any two distinct
states have **disjoint** admissible sets.
*Proof.* If two distinct states share an admissible act a, merge just those two into one cell. a works
on that cell, and each singleton cell works by assumption. Conversely, if all pairs are disjoint, any
cell with two states has no common act. ∎

**27.THM2 (no least sufficient information) [model; machine-checked].** Take three states and two acts.
"true" is admissible in states 0 and 1; "false" in states 1 and 2.
- Knowing "is it state 2?" is sufficient (`sufficient_is2`).
- Knowing "is it state 0?" is sufficient (`sufficient_is0`).
- What the two have in common is insufficient. That is their finest common coarsening: states 0
  and 1 are merged by the second, 1 and 2 by the first, so everything is merged, which means knowing
  nothing (`insufficient_nothing`).

So sufficient informations do not form a family closed under common coarsening, and there need be no
least one.

**27.PHIL1 (answer to "must a participant know everything?").** No. Meaningful participation in a joint
agreement needs knowledge sufficient for **its own fitting act** (J1 with J4, 16). That means knowledge
relative to the correspondence "which of my acts fit, given the others' wills". By THM2, two
participants can know enough in **different, incomparable** ways. Neither need know what the other
knows, and there may be nothing that "everyone must know". Complete knowledge is needed only in the
extreme case of COR1.

The question-as-partition view (Groenendijk & Stokhof 1984 **[REF? — being verified]**) gives a
reading: sufficiency is knowing the answer to *some* question that settles the choice, and different
questions can do so.

## 3. Witnesses and testimony

**27.DEF4 (witness, determiner, authoriser, verifier).** For a fact φ and a party i:
- i is a **witness** of φ for audience j if i performs an act (a report) rᵢ : Ω → R observable by j,
  whose value depends on whether φ (and possibly on i's sincerity);
- i **determines** φ if i's choice is a but-for source of φ (14.DEF8);
- i **authorises** φ if others are committed to accept φ on i's choice (10.DEF1, 26.DEF1);
- i **verifies** φ if i's own information comes to settle φ.

**27.THM3 (witnessing is distinct from determining, authorising and verifying) [model].** Each of the
four is present in some model without the other three (26.THM1 rows: testimony, execution, authority,
verification). Moreover, the **direction of dependence** differs:
- a witness's report depends on φ;
- a determiner's act is a source of φ.

When one party is both, as in reporting its own act, its testimony is not independent of the fact it
attests. n such self-reports count as one source (THM5).

Two parties cannot know contradictory things at the same state (`not_knows_both`). So **contradictory
testimony** shows that at least one witness does not know what it attests: it is mistaken, or
insincere.

**27.THM4 (distributed knowledge exceeds every member's) [model; machine-checked].** Two parties each see
one coordinate. Neither knows the two coordinates are equal; their pooled information does
(`distributed_exceeds`). So what a group can establish together can exceed what each member can
establish alone.

**27.THM5 (redundant testimony adds nothing) [general; machine-checked].** If a second report can be
computed from the first, which is kernel inclusion (01.DEF2), then pooling it changes no knowledge
(`redundant_report`).
- In particular, **n witnesses repeating one source are one witness**.
- This is the common-source structure of 12.THM3: necessary coincidence through a common source
  carries no more information than the source.

**27.THM6 (testimony needs knowledge of the witness) [model; machine-checked].** Let the state record
the fact and whether the witness is sincere, with report = fact if sincere and ¬fact otherwise.
- A hearer who cannot rule out insincerity does not come to know the fact from the report, even when
  the report is true.
- A hearer who knows the witness is sincere does come to know it (`testimony_needs_trust`).

In general: j comes to know φ from report r iff the pool of πⱼ and r knows φ. Since πⱼ includes j's
information **about the reporting function**, the condition for knowledge transfer is a condition on
the hearer's knowledge of the witness, and not only on the witness's knowledge of the fact.

**27.THM7 (unanimity does not establish truth) [model; machine-checked].** Two witnesses who repeat a
common source agree at a state where the source is wrong (`unanimous_but_false`). *Assessment:* the Lean
statement is almost trivial. The content is the model: unanimity from a shared source is one report, by
THM5.

**27.ARG2 (independent testimony, probabilistically).** In the partition model, a report is either
redundant or not (THM5). Degrees of support need probability. The established result here is the
**Condorcet jury theorem**: with independent witnesses, each correct with probability p > 1/2, the
probability that the majority is correct tends to 1 as their number grows. It fails when witnesses are
correlated **[REF? — being verified]**. Correlation is the probabilistic counterpart of THM5's common
source.
- *Independent* testimony accumulates.
- *Redundant* testimony does not.
- *Contradictory* testimony among knowers is impossible.
- *Incomplete* testimony is a report that is not sufficient for φ in the sense of DEF2. It narrows
  without settling.

## 4. Consequences for agreement

**27.THM8 (agreement among witnesses vs agreement among wills) [general].** Agreement in will (09) is a
non-empty intersection of acceptance sets. Agreement in testimony is equality of reports. The two are
distinct:
- witnesses can agree in report while their wills are opposed;
- parties can agree in will while reporting differently.

Agreement in testimony is **evidence** of φ only if (i) disagreement in report was epistemically
possible for the hearer (23.DEF4), and (ii) the reports are not redundant (THM5).
*Proof.* If disagreement was impossible for the hearer, observing agreement eliminates no state, and so
gives no knowledge. Redundancy is THM5. ∎

**27.PHIL2.** THM8(i) gives one exact sense in which "the possibility of disagreement" matters for
agreement. It matters for agreement **as evidence**, for an observer. It does not matter for agreement
**as a relation** among the parties (23.THM5). This distinguishes the two questions the user asked to
keep open (stage 30 returns to this).

## 5. Revisions

- **27.REV1 (of 16, J4):** awareness is to be read as **sufficient knowledge for one's fitting act**,
  not complete knowledge of the others' wills (PHIL1).

## 6. Open questions

- **27.OPEN1** Belief revision. How should a party's belief change when a trusted witness is found to
  be unreliable? AGM theory and dynamic epistemic logic are the established frameworks **[REF?]**. Not
  yet used.
- **27.OPEN2** Evidence models with families of possibly inconsistent evidence sets (van Benthem &
  Pacuit **[REF? — being verified]**) might represent contradictory testimony without forcing a
  decision about who is wrong. Do they?
- **27.OPEN3** Is there a natural *minimal* notion replacing "least sufficient information" (THM2), for
  example the set of all minimal sufficient partitions?
