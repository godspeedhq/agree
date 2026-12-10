# 36 — Fourth audit: stages 32–35

*Stage 36. Date: 2026-12-10.*

## Plain-language summary

Four stages have passed since the last audit (31). This one rechecks 32–35 against 31's checklist:
circular reasoning, hidden assumptions, empty or trivial cases, over-general claims, words used in
two senses, results that only restate their premises, and the tooling.

What was found:

1. **One generalisation.** Stage 33 assumed each party conditions on **all** the others. Stage 33's
   own counterexample conditioned **one way**. Both are special cases of a **graph of who conditions
   on whom**, and the exact dividing line is now proved.
   - If the graph is **strongly connected**, the intentions coincide and are common knowledge. Each
     party need only condition on one other, provided everyone can reach everyone through the
     chain.
   - If it is not, they need not coincide.

   *Example:* three friends. Ann comes if she knows Ben is coming, Ben if he knows Cat is, and Cat if
   she knows Ann is. This is a ring, not everyone conditioning on everyone, and it already forces
   "all or none" and common knowledge.

2. **Two over-statements in stage 35:**
   - THM1 also uses the fact that belief in each of two things gives belief in both. 35 listed only
     two properties.
   - "No communication is needed" is a claim about time, and the model has no time. It is weakened.

3. **One strengthening in stage 35.** The counterexample to coincidence already satisfies
   self-belief. So the failure is due to belief not being factive, not to missing self-knowledge.

4. **Two tags tightened:**
   - stage 33's claim about **forming** agreements over unreliable channels is an argument that
     imports a theorem about processes in time. It is not formalised;
   - stage 32's link to the five kinds of possibility is made precise.

5. **Tooling.** The certification script now:
   - also scans the source files, so a `sorry` hidden in a definition, or an added axiom, fails
     the check. It was tested by planting one;
   - recognises theorems written with attributes.

No result of 32–35 was found false.

---

## 1. Stage 32 (the tree)

- **32.ASM1** (DTree = discrete trees with finite histories) is stated as argued, not proved
  (32.OPEN1). Unchanged.
- **36.REV1 (of 32.ARG1).** The nature case is now located in 30's table:
  - "every profile realised by some history, though IA fails" is 30's row **alternative outcome
    without alternative action** (30 §3: nature branches, no agent's choice);
  - IA at every node is **alternative action** (30.DEF1, agentive in the sense of 23.DEF4).

  The phrase "agentively possible in the sense of 30.DEF1" in 32.ARG1 is read this way.
- **Circularity check on 32.THM1 (viability).** Viability quantifies over selections of cells at a
  node, and over subtrees. AllRealisable quantifies over whole strategy profiles. Neither is defined
  from the other, and the proof of (⇒) needs choice. Not circular.

## 2. Stage 33 (common knowledge)

**36.DEF1 (conditioning graph).** G is a relation on parties: G(i, j) means that i conditions on j.
The intentions satisfy

  Xᵢ = Iᵢ ∩ {ω : i knows Xⱼ at ω for every j with G(i, j)}.

- 33.DEF2 is the complete graph without loops.
- 33.DEF3 (one-way) is a single edge.

**36.THM1 [general, partitions].**
- (a) (`graph_reach_subset`) If i reaches j along G, then Xᵢ ⊆ Xⱼ. Whoever intends, everyone it
  conditions on (directly or through others) intends too.
- (b) (`graph_strongly_connected_ck`) If every party reaches every other (G is strongly connected),
  and every party conditions on someone:
  - all Xᵢ are equal;
  - wherever they hold, they are common knowledge;
  - they carry common knowledge of all dispositions.

*Proof.*
- (a): each edge gives Xᵢ ⊆ KᵢXⱼ ⊆ Xⱼ (factivity), and the inclusions compose along a path.
- (b): equality follows from (a) in both directions. For transparency, each k knows X_{j} for some
  j it conditions on, and X_{j} is the common event. Then apply 33.THM1. ∎ ✓L

**36.COR1.**
- **One edge per party suffices** for 33's conclusions, provided the edges form a strongly connected
  graph. A ring of n parties, each conditioning on the next, already gives "all or none" and common
  knowledge.
- **Otherwise there is a source of one-sidedness:** if j cannot reach i, then Xⱼ ⊄ Xᵢ is possible
  (33.THM5 is the two-party case).
- **"Conditions on someone"** matters only for a single party, or for a party outside every cycle.
  In a strongly connected graph with at least two parties it holds automatically.

**36.REV2 (of 33.DEF2).** 33.DEF2's "every other party" is a **modelling choice**, the complete graph.
The results hold for any strongly connected graph (36.THM1). 33.ARG1's dichotomy (mutual vs one-way)
is refined: what forces common knowledge is **strong connectivity of the conditioning**, not its
completeness or symmetry.

**36.REV3 (of 33.ARG2).** The claim that interdependent knowledge-conditioned intentions "cannot be
formed over such channels" is **argued, not formalised**. It combines 33.THM3 (a static result about
one model) with Halpern & Moses (a result about runs of a system over time). The link is that the
intention event, at any point of a run, would have to be common knowledge. That is plausible, but
the run-based model is not built here. Tag: [argued; imported theorem].

## 3. Stage 34 (freedoms)

- **36.REV4 (of 34.DEF1, F-open).** 21.DEF1 says the open part after commitments "contains" a
  different will. 34 reads this as **guarantees** (some allowed cell of i yields a different will
  whatever the others do), matching F-will-alone. The weaker reading, "some allowed history reaches a
  different will", would make F-open not imply F-will-alone, and would change the count of
  combinations. The reading is recorded as a choice. Under it, 34.THM1 holds as stated.
- **Restatement risk.** 34.THM1 is checked by exhaustive evaluation, and its content is that no
  hidden link exists between the definitions (34 §3). Unchanged.

## 4. Stage 35 (belief)

- **36.REV5 (of 35.THM1's tag).** The proof uses three properties of belief:
  - monotonicity;
  - positive introspection;
  - **closure under intersection** (believing each of the Xⱼ gives believing their intersection).

  All hold for the plausibility model. 35's tag listed only the first two.
- **36.REV6 (of 35.ARG3).** "THM1 needs no communication at all" is withdrawn. The model has no
  time, so it cannot say what communication is needed. What THM1 shows is that common belief of the
  joint event follows from the attitudes alone, with no public event in the model. Whether such
  attitudes can arise without communication is a question about dynamics. Not addressed.
- **36.REV7 (strengthening 35.THM2).** In 35.THM2's model self-belief holds:
  - party A is disposed everywhere;
  - party B sees the state, so B believes its own disposition.

  So coincidence fails **even with self-belief**. The failure comes from non-factivity alone, and
  35.ARG1's table is correct as it stands.

## 5. Tooling

- **36.REV8 (of `axiom_report.py`).**
  - It now scans every source file for `sorry`, `admit` and `axiom` (outside line comments) and
    fails on any. This was tested by planting `def zzProbe : Nat := sorry`: the scan reported it.
  - The theorem pattern now accepts attributes and `private`/`protected`.

  Result: 108 theorems, all found, none with sorry or non-standard axioms, no errors.
- **Known limit.** A `sorry` inside a block comment would raise a false alarm. That is acceptable,
  since it fails loudly, not silently.

## 6. Checklist summary for 32–35

| Check | Finding |
|---|---|
| circularity | none found (32.THM1 checked) |
| hidden assumptions | complete-graph conditioning (36.REV2); intersection closure (36.REV5); F-open reading (36.REV4) |
| vacuity | n = 0 (`ck_no_agents`) and n = 1 cases recorded in 33, 35 |
| over-generalisation | 35.ARG3 "no communication" (36.REV6); 33.ARG2 tag (36.REV3) |
| equivocation | "awareness of fit" vs "transparency of the agreement" was already separated in 33 §5 |
| restated theorems | 15.THM2, `ia_iff` (32); `necessary_iff_noninterfering`; none new |
| tooling | script hardened (36.REV8) |

## 7. Open questions

- *(Answered negatively in 39.THM5.)* **36.OPEN1** For belief, does 36.THM1 hold with "coincidence" replaced by "common belief where all
  intend", for any strongly connected graph? (Expected yes, by 35.THM1's proof. Not checked.)
- *(Answered for the messenger channel in 46.)* **36.OPEN2** Build a run-based model (Halpern & Moses style) to turn 33.ARG2 into a theorem.
