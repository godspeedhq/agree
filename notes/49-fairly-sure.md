# 49 — "I'll go if I'm fairly sure you will": a sharp threshold

*Stage 49. Date: 2026-12-10.*

## Plain-language summary

Stage 46 proved that over a channel where messages can be lost, "I'll go if I **know** you'll go"
never forms. Stages 33 and 35 asked what happens if knowledge is replaced by **being fairly sure**:
"I'll go if I am at least p sure that you will" (33.OPEN2, 35.OPEN1).

**Answer: there is a sharp threshold, just below one half.** Suppose each messenger is lost with
chance ε. Then:
- if p is at most (1 − ε)/(2 − ε), the parties can each intend "once Ann's message has arrived", and
  each is p-sure the other does;
- if p is larger, no such intentions ever form, however many messages get through.

The threshold is always a little under ½. For example, with ε = 10% it is 0.9/1.9 ≈ 0.47.

*Why one half?* Whoever received the last message that arrived does not know whether their own reply
arrived. Given that it was sent, it was lost with chance ε. And the earlier message did arrive, which
makes "my message arrived and theirs was lost" and "my message was lost" nearly equally likely. So at
the edge of the chain, one party is only about 50% sure. If the intention needs more confidence than
that, the edge collapses, and with it, step by step, the whole chain.

*What it means for agreement.* Agreement conditioned on certainty needs a public event (46). Agreement
conditioned on **confidence** can form over an unreliable channel, but only if each party is content
to proceed on less than even odds that the other will. Demanding confidence above one half brings back
the impossibility.

---

## 1. Model and results (`PBelief.lean`)

**49.DEF1.**
- **States:** n = 0, 1, 2, …, the number of messages that arrive before one is lost. Each is lost
  independently with chance ε (0 < ε < 1), so state n has weight (1 − ε)ⁿ ε.
- **Information:** Ann's cells are {2k, 2k + 1}; Ben's are {0} and {2k − 1, 2k} (as in 46, with the
  fact always true).
- **p-belief:** a party p-believes E at n if E carries at least share p of the weight of its cell.
- **p-evident** (Monderer & Samet, as reported in SEP "Common Knowledge" [REF? for the original]):
  wherever E holds, both parties p-believe E.
- **crit:** (1 − ε)/(2 − ε), the share of the upper state in a two-state cell.

**49.THM1 [model; machine-checked].**
- (a) `evident_of_le`: if p ≤ crit, "at least one message arrived" is p-evident.
- (b) `no_evident_of_gt`: if p > crit, every p-evident event inside "at least one message arrived"
  is empty. *Proof:* its least state n ≥ 1 lies in a cell {n − 1, n} with n − 1 outside, so the
  owner of that cell gives it share exactly crit. ∎ ✓L

**49.DEF2 (interdependent p-intentions).** 33.DEF2 with p-belief for knowledge:
Xᵢ = Iᵢ ∩ {i p-believes Xⱼ}.

**49.THM2 [model; machine-checked].**
- (a) `no_interdependentP`: if p > crit, coinciding interdependent p-intentions formed only after the
  first message arrived are empty.
- (b) `interdependentP_of_le`: if p ≤ crit, and both are disposed once the message arrived, then
  "intend iff it arrived" is a solution. ✓L

**49.THM3 (`no_interdependentP_general`, 49.OPEN1) [model; machine-checked; added after the first
commit].** Above the threshold, interdependent p-intentions formed only after the first message are
empty for **both** parties, **whether or not they coincide**. *Proof:* take the least state n where
anyone intends. One party's cell there is {n − 1, n}, and the other's is {n, n + 1} (`cells_split`).
- The first party cannot intend at n: what it must p-believe misses n − 1.
- Hence the second cannot either: what it must p-believe (the first party's intention) misses n.

Above the threshold, no one p-believes an event that misses the lower state of a two-state cell
(`not_pbel_of_low`). ∎ ✓L

## 2. Remarks

**49.ARG1 (relation to 33, 35, 46).**
- Knowledge (46): impossible at every channel quality.
- p-belief: possible iff p ≤ crit < ½.

So moving from knowledge to belief does not dissolve the problem. It converts it into a **price in
confidence**. The price does not fall as the channel improves: as ε → 0, crit rises only to ½.
Unlike knowledge, belief need not coincide across parties (35.THM2), so 49.THM2(a) assumed
coinciding intentions. THM3 removes the assumption.

**49.ARG2 (relation to the literature).** The threshold structure parallels Rubinstein's electronic
mail game (16.ARG3, [REF✓]) and Monderer & Samet's common p-belief. The exact value here is for this
protocol and this prior. It is not taken from either source, and it is computed in the model.

**49.ARG3 (caution).** "Willing to act on less than even odds" is a property of the parties'
dispositions, not of agreement. The mathematics says what threshold makes the intentions possible. It
does not say what threshold is reasonable, and it says nothing about any relationship in the source
material.

## 3. Revisions

- **49.REV1 (of 33.OPEN2, 35.OPEN1):** answered for the lossy messenger channel (THM1–2).

## 4. Open questions

- *(Answered in THM3: no.)* **49.OPEN1** Without the coincidence assumption: can interdependent p-intentions with Xₐ ≠ X_b form
  above crit?
