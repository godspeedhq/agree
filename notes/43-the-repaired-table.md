# 43 — Genuine joint agreement without common knowledge, built

*Stage 43. Date: 2026-12-10.*

## Plain-language summary

Stage 16 claimed that two people can genuinely agree together without its being **common knowledge**
that what they did fits the agreement. Stage 39 found that both of 16's examples were impossible as
described:
- in one, both had the same information;
- in the other, one knew strictly more than the other.

In either case, if each knows the outcome fits, it is automatically common knowledge (39.THM2).

**This stage builds a correct example and checks it by machine.** Each must know something the
other does not.

*The example.* Ann and Ben both want to meet. There are three possible situations:
- **0:** all is well.
- **1:** all is well, but Ben has heard a rumour that Ann may be prevented.
- **2:** Ann is prevented and stays home.

What each can tell:
- Ann knows whether she is prevented. She cannot tell 0 from 1.
- Ben knows whether he heard the rumour. He cannot tell 1 from 2.

Each goes if both want to meet, except that Ann cannot go in situation 2. In situation 0:
- They meet, as both willed.
- Each knows they meet. Ann knows she is not prevented. Ben heard no rumour, so all is well.
- Each one's going depends on the other's will: had either not wanted to meet, the other would not
  have gone.
- Yet Ann does not know that Ben knows they meet. For all Ann knows, they are in situation 1. There
  Ben cannot rule out situation 2, where they do not meet. So the chain of knowledge breaks one step
  up.

That is everything stage 16 needed: genuine joint agreement, each knowing it worked, without common
knowledge.

---

## 1. Result

**43.THM1 (`Witness.gj_without_ck`) [model; machine-checked].**
- **Parties:** Ann and Ben. **States:** 0, 1, 2.
- **Information** (non-nested, as in 39.CEX1): Ann's cells are {0, 1} and {2}; Ben's are {0} and
  {1, 2}.
- **Wills:** W_i ∈ {willing, unwilling}. Willing: "both go". Unwilling: "neither goes". A(P) is the
  intersection of the two wills.
- **Acts:** each goes iff both are willing, except that Ann stays at 2. Each act depends on the state
  only through the actor's information (`act_measurable`).

At state 0, with both willing:
- **J1** fit holds;
- **J4** each knows fit;
- **J3′** for each party, had its will been unwilling (the other's fixed), the other's act would have
  differed (cross-responsiveness). *J3 itself was vacuous in the first version: every alternative
  will emptied the agreement set. It is tested non-vacuously since 47 (three wills: "both",
  "neither", "either way, together").*
- **P-Pref** the wills are the same;
- **CK** fit is **not** common knowledge. The fit event is {0, 1} (`fit_W₀`), and 39.CEX1 applies. ✓L

J2 (agency) and J5 (no duress) are not represented: there are no sanctions and no outside agents.
They hold by construction, as stated in the model.

## 2. The table, repaired

**43.TAB1 (16.CEX4 corrected).** Columns as in 16 §3.

| Model | GJ | Know | Pref | CK | Rel₂ | Status |
|---|---|---|---|---|---|---|
| N1′ | ✔ | ✔ | ✘ | ✔ | ✘ | Thai by talking. Re-stipulated: **no** commitment at all beyond the act (39.REV5). CK is forced by equal information (39.COR1). *Informal* |
| N2′ | ✔ | ✘ | ✔ | ✘ | ✘ | **43.THM1** ✓L |
| N3′ | ✘ | ✔ | ✔ | ✔ | ✘ | picnickers re-stipulated with **one** shared evaluation (39.REV5); fail J3′ (16.THM1). *Informal* |
| N4′ | ✘ | ✔ | ✘ | ✔ | ✔ | covenant, not yet acted. "CK" read as common knowledge of the agreed plan, not of fit (39.REV5). *Informal* |
| N5 | — | — | — | — | — | **withdrawn**: GJ ∧ Know ∧ ¬CK is impossible under J4 as written (39.COR1) |

**43.THM2 (what the table now establishes).**
- GJ ⇏ Pref (N1′);
- GJ ⇏ Know (N2′);
- GJ ⇏ CK (N2′, ✓L);
- GJ ⇏ Rel₂ (N1′, N2′);
- Pref ∧ Know ∧ CK ⇏ GJ (N3′);
- Rel₂ ⇏ GJ (N4′).

And newly: **GJ ∧ Know ⇒ CK of fit** (39.COR1 with J4). It is a positive link, not a separation.

**43.ARG1 (what changed).** 16's dimensions are **not** independent. With equal information,
genuine joint agreement brings common knowledge with it. Agreement without common knowledge is
possible only where each party knows something the other does not. This is the Halpern–Moses
setting, now shown to be the **only** one under J4 as written. *(47.REV1: what is shown is that no
party may have the coarsest information. For two parties that means "in both directions". Under
27.REV1's weaker J4 the restriction may not apply, 39.ARG2.)*

## 3. Revisions

- **43.REV1 (of 16.CEX4, 39.OPEN2):** the table is replaced by 43.TAB1. Its central row is
  machine-checked; N5 is withdrawn. 39.OPEN2 is answered for the row that carried weight. The other
  rows remain informal.

## 4. Open questions

- **43.OPEN1** Build N1′, N3′ and N4′ in Lean. This needs evaluations (P-Pref) and covenants (Rel₂)
  represented in the same model as acts and information.
