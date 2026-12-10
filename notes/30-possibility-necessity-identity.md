# 30 — Five kinds of possibility; necessary alignment and identity

*Stage 30. Date: 2026-12-10. Continues 21 and 23; keeps every philosophical question open.*

## Plain-language summary

The user asked us to keep investigating whether disagreement must be **possible** for agreement to be
**meaningful**, with five senses of "possible" kept apart:
- **logical:** it is consistent with what the parties are;
- **epistemic:** someone cannot rule it out;
- **alternative action:** someone could act otherwise;
- **alternative preference:** someone could want otherwise;
- **alternative outcome:** things could turn out otherwise.

They also asked whether necessary alignment between distinct parties can be told apart mathematically
from identity.

Findings:

1. **The five senses are mostly independent.**
   - Being able to act otherwise does **not** mean things could turn out otherwise: all your
     alternatives may lead to the same result.
   - Things could turn out otherwise without anyone being able to act otherwise: accidents happen.
   - Wanting could change while acting could not, and the reverse.
   - Logical possibility is implied by each of the others. Epistemic possibility stands apart.

   (THM2.)
2. **"Meaningful" has several precise readings, and each needs a different kind of possible
   disagreement (THM3).**
   - Agreement as a **relation** (it rules something out): needs no possible disagreement at all.
   - Agreement as **evidence** for an observer: needs disagreement to be possible **for that
     observer** (epistemic). Stage 27 found this.
   - Agreement as an **achievement** the parties can be credited with: needs someone to have been able
     to **act** so as to break it.
   - Agreement as **costly** (restraint): needs preferences that **could** diverge, even if wills
     cannot.
   - Agreement as a **contingent fact**: needs an alternative outcome. This reading is trivial by
     definition, and is flagged as such.

   So "must disagreement be possible?" has no single answer. It has one exact answer for each reading
   of "meaningful", and they differ.
3. **Necessary alignment is distinguishable from identity, and the ways it can be distinguished are
   exactly listed (THM1, partly machine-checked).** Two parties whose wills coincide in **every**
   possible situation are still distinct if they differ in anything else: evaluation (one will,
   different preferences, as in stage 20), capability, knowledge, role, or an asymmetric relation
   between them. If they differ in **nothing** structural, not even through an irreflexive relation,
   then mathematics cannot tell them apart from one party (the automorphism argument of stage 08). That
   is the precise boundary.
4. **One consequence is worth stating plainly.**
   - Will agreement can be **necessary** while preference disagreement remains **possible**.
   - Neither is identity.
   - This is the configuration stage 21 singled out, and it is now shown to be coherent and distinct.

   No theological reading is proposed.

---

## 1. Five senses, made precise

Fix the tree (14), a matter M, parties i, j, and the moment m. Write "aligned" for A_M ≠ ∅ (09), and
"misaligned" for its failure.

**30.DEF1.**
- **Logically possible misalignment:** some profile consistent with the parties' natures (23.OPEN3)
  is misaligned.
- **Epistemically possible (for k):** some m′ ~ₖ m is misaligned.
- **Alternative action:** some party has an available cell at m other than the one taken. More
  narrowly, *disagreement by alternative action*: some party has an available cell every outcome of
  which is misaligned (23.DEF4, agentive).
- **Alternative preference:** some reachable moment, or some nature-admissible variant, gives a party
  a different evaluation. *Preference disagreement*: the parties' top-ranked sets are disjoint.
- **Alternative outcome:** some history through m realises a different outcome on M. *Disagreement in
  outcome*: some history through m fails joint fit (J1).

## 2. Distinguishing necessary alignment from identity

**30.THM1 (exhaustive grounds of distinctness under necessary alignment) [general; first case
machine-checked].** Suppose parties i and j are necessarily aligned on M, in any of the senses above.
They are nevertheless **not** indistinct on M (23.DEF1, corrected by 24.REV3) iff at least one of the
following holds:
- (a) **Will content differs** in some situation: they are aligned without coinciding;
- (b) the wills **coincide** in every situation, but some **other attribute** differs in some
  situation: evaluation (`necessary_coincidence_not_identity`), capability, information (πᵢ), or role
  (26);
- (c) every monadic attribute coincides in every situation, but some **relation** between them is
  asymmetric (absolute discernibility, 08.THM5, 10) or irreflexive (weak discernibility, 10.DEF2).

If none holds, the swap is an automorphism of the whole M-structure, and no structural property
distinguishes i from j (08.THM4). Their distinctness can then only be **primitive** (identity by index,
01.ASM1; 10.ARG1).

*Proof.* The swap fixes the M-structure iff wills, other attributes and relations are all invariant
under it. (a)–(c) list the ways it can fail. ∎

**30.ARG1 (what THM1 does and does not settle).**
- It shows that **necessary** alignment never by itself collapses into identity: necessity is a
  modal property of the alignment, while identity is a symmetry of the whole structure.
- It does not decide whether case (c), distinctness only through relations, is "real" distinctness.
  That is 10.PHIL2 (the weak-discernibility debate) and is left open.
- Nor does it decide whether primitive distinctness, beyond all of (a)–(c), is meaningful. The
  investigation's identity-by-index (01.ASM1) assumes it is usable. Whether it is more than notation is
  25.OPEN1 and P6.

## 3. Relations among the five senses

*(**[REV] 39.REV6–7.** Row "each of the other four ⇒ logical ✔" is false across levels: 30.PHIL2 is a
counterexample. Other rows need repair; see 39 §4. **Rebuilt in 44.THM1–2, machine-checked.**)*

**30.THM2 (independence) [model per row].**

| Implication | Holds? | Model or proof |
|---|---|---|
| alternative action ⇒ alternative outcome | ✘ | i has two cells; both lead to the same outcome, because j's choice fixes it (i is no difference-maker) |
| alternative outcome ⇒ alternative action | ✘ | nature branches; no agent has a choice (23.CEX1) |
| alternative preference ⇒ alternative action | ✘ | evaluations vary across nature's branches; no agent has more than one cell |
| alternative action ⇒ alternative preference | ✘ | fixed evaluations, free choices (21.THM1) |
| each of the other four ⇒ logical possibility | ✔ | what is reachable, believed possible, or chosen is consistent with the natures. For epistemic possibility this holds when ~ₖ relates only nature-consistent moments, which is true in the tree |
| epistemic ⇔ any of the others | ✘ | 23.THM4(b) |
| disagreement by alternative action ⇒ disagreement in outcome | ✔ | 23.THM4(a) (agentive ⇒ practical) |
| preference disagreement ⇒ will disagreement | ✘ | restraint: disjoint tops, overlapping wills (20, 29.THM2) |

*Proof.* Each row is a small model, or cites one. ∎

## 4. Which possibility does "meaningful" need?

**30.DEF2 (five readings of "meaningful agreement").**
- **(M1) Informative relation:** A_M ≠ X_M. The agreement rules something out.
- **(M2) Evidence:** observing the agreement gives some observer k knowledge it did not have.
- **(M3) Achievement:** the parties are a but-for source (14.DEF8) of the alignment.
- **(M4) Cost:** some party's will excludes an outcome it prefers (restraint).
- **(M5) Contingent fact:** alignment fails on some history through m.

**30.THM3 (each reading needs exactly one kind of possible disagreement) [general].**
- (M1) needs **no** possible disagreement. Necessary alignment can rule things out (23.THM5).
- (M2) needs **epistemically possible** misalignment for k (27.THM8).
- (M3) needs **disagreement by alternative action**: a but-for source must have an alternative that
  breaks the alignment (14.DEF8).
- (M4) needs **alternative preference** in the sense of preference disagreement *relative to the
  will*: preferences outside the will. It does not need any possible will disagreement (29.THM2).
- (M5) needs **alternative outcome**, by definition.

*(**[REV] 39.REV8, 45.REV1.** Not independent: M3 ⇒ M5 ⇒ M1 and M4 ⇒ M1; all other patterns occur (45.THM2, machine-checked).)*
Moreover, the readings are pairwise independent: for each pair, a model satisfies one and not the
other, using the rows of THM2. *(This independence claim is sketched, not exhibited pair by pair; same
caveat as 31.REV3.)*

*Proof.* (M1)–(M5) follow from the cited definitions. Independence: the models of THM2, with M1 secured
by any proper A_M. ∎

**30.ARG2 (adversarial check).**
- (M5)'s requirement is **true by definition**. A contingent agreement needs contingency. It is
  listed for completeness, not as a finding.
- (M1)'s "no possibility needed" is close to trivial for the same reason (23.THM5, flagged in 31).
- The informative content is in (M2)–(M4). Each ties the question to an independently motivated
  structure: evidence (27), credit or causation (14), and cost (20, 29).

**30.PHIL1 (answer to the user's question, kept open as requested).** Whether disagreement must be
possible for agreement to be meaningful is **not one question**:
- in the relational sense (M1), it need not be;
- in the evidential sense (M2), it must be possible for the **observer**, not necessarily for the
  parties;
- in the sense of achievement (M3), the parties must have been able to act otherwise;
- in the sense of costly agreement (M4), their preferences must be able to differ from their will.

These are four different modal requirements, one per reading. The investigation does not choose a
reading. Each is a theorem relative to its definition.

**30.PHIL2 (a coherent configuration).** By THM1(b) and THM3, the following combination is consistent,
and is distinct from identity:
- **necessary** will coincidence;
- **possible** preference divergence (M4 holds);
- **free** acts (M3 can hold for act-level fit);
- **epistemic** uncertainty for outside observers (M2 can hold).

This is 21.THM3's configuration, now placed among the five senses. No mapping to any theological text is
made or implied.

## 5. Revisions

- **30.REV1 (of 23.DEF4):** the four senses of 23 are extended to five by separating **alternative
  preference** from the will. 23's "agentive" is "disagreement by alternative action"; its "practical"
  is "disagreement in outcome".

## 6. Open questions

- **30.OPEN1** Is (M3) achievement better defined by but-for dependence, which needs alternatives, or
  by a non-counterfactual notion of source (17.OPEN1, 16.J6)? Under a non-counterfactual notion,
  necessary agreement could be an achievement.
- **30.OPEN2** THM1(c): is distinctness through relations alone (weak discernibility) enough for
  agreement in the 23 sense, or does that sense need monadic distinctness?
