# 46 — The messengers: agreement over an unreliable channel, proved

*Stage 46. Date: 2026-12-10.*

## Plain-language summary

Stage 33 argued that **interdependent** intentions cannot be formed over an unreliable channel. These
are intentions where each says "I will, provided I know you will". The argument combined 33's own
theorem with Halpern and Moses's famous result about the coordinated attack, which was not built in
the log (36.OPEN2). **This stage builds it.**

*The model.* Ann knows a fact (say, "the plan is on"). She sends a messenger to Ben. Ben sends one
back to acknowledge, Ann acknowledges the acknowledgement, and so on. Each messenger may be lost, and
eventually one is. Ann knows how many acknowledgements reached her; Ben knows how many messages
reached him.

*The results* (all machine-checked):
- **Nothing that needs the fact is ever common knowledge**, however many messengers get through.
  Each step down the chain of messages is a situation one of them cannot tell apart from the step
  above. Following the chain down reaches the situation where the fact is false.
- **So interdependent intentions are never formed.** Not even "I'll go if I know you'll go" between
  two willing parties, if they are formed only when the plan is on.
- **The coordinated attack is impossible.** If each general decides by what it has seen, the two
  always decide alike, and Ann never attacks when the plan is off, then neither ever attacks.
- **Yet each finite level is reachable.** After two messages, both know that both know the plan is
  on. Without common knowledge, high levels of mutual knowledge are still possible.

*What it means for agreement:* agreement of the interdependent kind needs a **public event**,
something both witness together, not a sequence of private confirmations, however long. This is now
a theorem in the log, not an import.

---

## 1. Model and results (`Messenger.lean`)

**46.DEF1.**
- **States:** *none* (the fact p is false, no message is sent), or *some n* (p is true, and n
  alternating messages arrive before one is lost).
- **Ann's observation:** none ↦ "p false"; some n ↦ the number of acknowledgements, ⌊n/2⌋.
- **Ben's observation:** the number of messages received: ⌈n/2⌉, or 0 if p is false.

Each run is identified with its final state, observed after the messengers stop. It is a run-based
model with a single observation time.

**46.LEM1 (`transparent_empty`).** Every transparent event that excludes *none* is empty. *Proof:* if
some (n + 1) is in it, so is some n:
- if n is even, Ann cannot tell some n from some (n + 1);
- if n is odd, Ben cannot.

Some 0 is indistinguishable for Ben from *none*. Induction then reaches *none*. ∎ ✓L

**46.THM1.**
- (a) `no_ck`: for every event φ excluding *none*, the common-knowledge event Cφ is empty.
- (b) `no_interdependent`: interdependent intentions (33.DEF2) formed only where p holds are empty
  for every party.
- (c) `no_attack`: decisions that depend only on one's own observation, always coincide, and never
  attack when p is false, never attack at all. ✓L

**46.THM2 (`two_levels`).** At some 2, both know that both know p. Each finite level of mutual
knowledge is reachable with enough messages. Only the level 1 instance is machine-checked; the
general n is the evident pattern, not proved. ✓L (instance)

**46.THM3 (`E_atLeast`, `eit_exact`) [model; machine-checked; added after the first commit].**
Level k of mutual knowledge of p ("everyone knows that everyone knows … p", k + 1 times) holds
exactly when at least k + 1 messages arrived. Each message adds exactly one level, and every finite
level is reachable. Their intersection (common knowledge) is empty (THM1(a)). This answers the first
half of 46.OPEN1. ✓L

## 2. Remarks

**46.ARG1 (relation to Halpern & Moses).** This is the standard chain argument, in a simplified
model:
- one observation time, not full runs with clocks;
- messages that are lost, never delayed;
- a deterministic alternating protocol.

Halpern and Moses's theorem covers general protocols and unbounded delay (16.THM3 [REF✓]). This stage
proves the instance on which 33.ARG2 relied. It does not prove their general theorem.

**46.ARG2 (bearing on 33.ARG2).** 33.ARG2 is upgraded from [argued; imported theorem] to [model;
machine-checked] for this channel. The conclusion stands: interdependent knowledge-conditioned
intentions need a public event. One-way conditioned intentions (33.THM5) do not, and can form over the
same channel. Ben can intend "if I know Ann intends" after one message, with Ann's intention not
conditioned on Ben.

## 3. Revisions

- **46.REV1 (of 33.ARG2, 36.REV3, 36.OPEN2):** the instance is proved; 36.OPEN2 is answered for the
  alternating-messenger channel.

## 4. Open questions

- *(First half answered in 46.THM3.)* **46.OPEN1** Prove the general level-n statement of THM2, and extend the model to runs with time
  (when each party knows what), so that "eventually" and "simultaneously" can be stated.
