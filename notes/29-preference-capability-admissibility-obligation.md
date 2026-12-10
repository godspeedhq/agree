# 29 — Preference, capability, admissibility, obligation, choice

*Stage 29. Date: 2026-12-10. Forgiveness and the moral side of restoration remain deferred.*

## Plain-language summary

The user asked whether the following are fundamentally distinct, and not to merge them into a single
ranking for convenience:
- **preference** (what one would like);
- **capability** (what one can bring about);
- **admissibility** (what one is willing to accept);
- **obligation** (what one owes);
- **actual choice** (what one does).

They gave two examples: one may prefer something one does not consider permissible, and one may be
able to do something one has no authority to do. They also asked whether **restraint** can come from
the structure of relationships, rather than being imposed as a separate ingredient.

Findings:

1. **They are distinct, with two exceptions that are laws rather than coincidences.**
   - You can only choose what you can do (choice lies within capability).
   - On the reading where obligations come from commitments, "permissible" means "breaks no
     obligation". So permission is defined from obligation, not independent of it.

   Every other pair can come apart: preferring the forbidden; being able without being authorised;
   being authorised without being able; owing what you cannot do; willing what you cannot bring
   about; choosing against your own will (THM1).
2. **"Ought implies can" is not a theorem here.** On the commitment-based reading, a party can
   promise what it cannot do. That creates an obligation without the capability. Requiring "ought
   implies can" would be an **added** assumption, so it is recorded as a choice, not made.
3. **Restraint can come from relationships.** Give an agent only preferences, capabilities and
   commitments to others, and define its will as "the best I can do among what my commitments allow".
   Then:
   - whenever a commitment rules out the best option, the agent refuses it, and pays a real cost by
     its own lights;
   - with no commitments, it never refuses anything better.

   Both facts are machine-checked (THM2).
4. **But the capacity to commit cannot itself be derived** from preferences, capabilities and others'
   wills: two situations alike in all of those differ only in whether the agent is committed, and the
   agent acts differently (THM3, machine-checked). So relationships supply the **content** of
   restraint, while a **role** (accepting limits on oneself) is still needed. That role is the
   admissibility role of stage 25, applied to oneself in relation to others.
5. **Folding everything into one ranking loses information.** "Permissible first, then preferred"
   recovers the right choices. But it loses the **cost** (stage 20), and it loses **to whom** an
   obligation is owed: two arrangements with the same single ranking can differ in who the creditor
   is (THM5).

---

## 1. The notions

Fix party i, matter M with outcomes X, and moment m.

**29.DEF1.**
- **Preference:** the evaluation uᵢ (20).
- **Capability:** Capᵢ ⊆ X, the outcomes i can see to it that hold (dstit), or help bring about, by
  some available choice (14).
- **Admissibility (will):** Lᵢ ⊆ X (09, 20).
- **Authority to x:** others are committed to accept x on i's choice (26.DEF1).
- **Obligation:** Oblᵢ = the outcomes i is committed **to some S** to see to (26.DEF1, responsibility;
  directed). Under T_N (08), there may also be obligations from an objective good.
- **Permissible:** Permᵢ = the outcomes that breach no obligation of i.
- **Actual choice:** the cell i's choice takes on the actual history.

## 2. Independence, and the two laws

**29.THM1 (independence table) [model per row].**

| Pair comes apart | Model |
|---|---|
| prefers x, x not permissible | i prefers the larger share; i promised j the larger share |
| capable of x, no authority to x | i can move the shared car; no one is committed to accept i's moving it |
| authority to x, not capable of x | the others are committed to accept i's choice of venue; the venue is closed |
| obligation to x, not capable of x | i promised to arrive by noon; every available history arrives later |
| wills x, not capable of x | i wills that the group meets on Friday; that depends on others' choices (14.THM5) |
| chooses x, x not willed | breach, or weakness of will: the actual cell lies outside Lᵢ |
| wills x, x not preferred (restraint) | 20.CEX1 and THM2 below |
| prefers x, does not will x | the same |

*Proof.* Each row is a one- or two-moment model in the style of 14–15. ∎

**29.THM4 (two laws; the non-independent pairs) [general].**
- (a) **Choice within capability.** The actual cell is an available cell, by construction of the
  tree. This is a structural law, not a theorem with content. It is deliberately not stated in Lean,
  where it would only restate the type of a choice.
- (b) **Permission from obligation (T_S).** Permᵢ is defined from Oblᵢ. Under T_N, permission may
  have further sources.

**29.ARG1 ("ought implies can").** Under T_S, row 4 shows obligation without capability. Adding
"Oblᵢ ⊆ Capᵢ" as an axiom would exclude promises one cannot keep, so it would be a substantive
**normative** assumption. The user asked that philosophical assumptions not be introduced to simplify
the mathematics. It is not introduced.

## 3. Restraint from relationships

**29.DEF2 (derived will).** Given uᵢ, Capᵢ and a relational constraint K (the intersection of the wills
of those to whom i is committed), set
L̂ᵢ = {x ∈ Capᵢ ∩ K : x is uᵢ-best within Capᵢ ∩ K} (`derivedWill`).

**29.THM2 (restraint emerges from commitment) [general; machine-checked].**
- (a) If K = X (no commitments), every element of L̂ᵢ is uᵢ-best among all of Capᵢ: nothing better
  is refused (`no_restraint_without_commitment`).
- (b) If the uniquely best capable outcome t is excluded by K, then L̂ᵢ excludes t, and every element
  of L̂ᵢ is strictly worse than t by i's own evaluation (`restraint_from_commitment`). The restraint is
  **costly**, and its only source is the relational constraint.

**29.THM3 (the commitment itself is not definable) [Padoa pair; machine-checked].** With the same u,
Cap and others' wills, the derived wills differ according to whether i is committed
(`commitment_not_definable`). So "i is committed to j" is not definable from preferences,
capabilities and the others' wills.

**29.PHIL1 (answer to "can restraint emerge from the structure of relationships?").** **Partly,
and the line can be drawn exactly.**
- The **content** of restraint, what is refused and why, can come entirely from relationships (THM2).
- The **capacity** to be bound by others' wills cannot. It is an irreducible attitude (THM3), namely
  the admissibility role of 25 applied reflexively.
- So restraint need not be an **independent** primitive. It is the existing will role, given
  relational content.
- There is also a second, non-relational source: a solitary agent may refuse a better option by its
  own standing rule. Neither source reduces to the other. A Padoa pair separates them: one model with
  no relationships and a refusal, one with a relationship and no refusal.

## 4. Against the single ordering

**29.THM5 (the lexicographic ordering is lossy) [general].** Define one ordering ≺ᵢ: permissible
before impermissible, then by uᵢ. Its maximal capable elements coincide with L̂ᵢ when K = Permᵢ. But:
- (a) ≺ᵢ does not record the cost. Two agents with the same ≺ᵢ can differ in whether the best
  outcome was given up (20.THM2);
- (b) ≺ᵢ does not record **to whom** an obligation is owed. Two models with the same ≺ᵢ differ in
  whether the obligation is owed to j or to k. Breach, restoration (07, 13) and responsibility
  (26) all depend on the creditor.

*Proof.* Padoa pairs for each: same ≺ᵢ; in (a) different uᵢ; in (b) different creditor. ∎

## 5. Revisions

- **29.REV1 (of 20.THM3):** "both roles needed" is sharpened. The admissibility role is needed, but
  its content may be relational (THM2). What cannot be derived is the reflexive capacity to commit
  (THM3).

## 6. Open questions

- **29.OPEN1** Under T_N, is there an obligation that **no** commitment generates? This is 08.OPEN6
  restated in the vocabulary of this stage, and it remains a fork.
- **29.OPEN2** Persistence of restraint: a commitment binds across moments. Is the will at later
  moments constrained by the earlier commitment, or does it re-derive at each moment? This connects
  to P6 and 25.OPEN1.
