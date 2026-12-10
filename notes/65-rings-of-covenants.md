# 65 — Rings of conditional covenants (60.OPEN2)

*Stage 65. Date: 2026-12-10. User's plan, step 2. Expectations and obligations only; nothing about
what ought to follow a breach.*

## Plain-language summary

Suppose each person's commitment depends on the person before them keeping theirs. Ann is bound if
Dan keeps his word; Ben is bound if Ann keeps hers; Cara if Ben does; Dan if Cara does. Each acts
exactly as bound: keeping when bound, not when released.

**1. All or nothing.** The only consistent states are "everyone keeps" and "no one keeps". Both are
consistent, so the arrangement alone doesn't settle which holds (65.THM1). This mirrors stage 33's
finding that intentions conditioned on each other always include the empty solution.

**2. One failure unravels the ring.** If anyone fails, everyone after them is released, and in turn
does not keep (65.THM2).

**3. One unconditional member settles it.** If even one person is bound whatever the others do, the
only consistent state is "everyone keeps" (65.THM3).

*Standing check (64.ARG1).*
- **Free:** who is unconditional; the ring's size.
- **Derived:** every party's performance, from "acts exactly as bound".
- **The behavioural assumption** "acts exactly as bound" (no one keeps when released) **drives the
  unravelling**. A party who keeps anyway breaks the cascade.

---

**65.DEF1.**
- Parties 0, …, n−1 in a ring.
- Party i+1 is bound iff party i performs. Party 0 is bound iff party n−1 performs (conditional), or
  regardless (unconditional).
- **Faithful and minimal:** each party performs exactly when bound.

**65.THM1 (`ring_all_or_nothing`) [general].** In a purely conditional ring, every consistent state
is all-perform or none-perform, and both are consistent. ✓L

**65.THM2 (`breach_unravels`) [general].** If party j fails, and every later party performs exactly
when bound, then every party after j does not perform. ✓L

**65.THM3 (`ring_unconditional`) [general].** With party 0 unconditional, the unique consistent state
is all-perform. ✓L (Helper: `ring_const`.) *[REV 74.REV15: Lean proves every consistent state is
all-perform; that all-perform is consistent is immediate but not stated.]*

**65.ARG1 (relation to earlier results).**
- THM1 is the obligation-level counterpart of 33.THM3–4 and 36.THM1: a strongly connected pattern of
  conditioning forces coincidence, and the "nobody" solution is always available.
- THM3 is the counterpart of an **anchor** in 08's sense (an input not itself conditional on another
  party): one unconditional commitment selects the solution that conditioning leaves open (33.THM4).

**65.ARG2 (bearing on 60).**
- 60.THM3 showed that conditional obligations can change unknown to the obliged. THM2 shows that in
  a ring they change **in a cascade**.
- So with conditional covenants, one unobserved breach can release everyone downstream without
  any of them knowing it.

**65.PHIL1 (no forced correspondence).** 59.PHIL13 recorded faithfulness that does not depend on the
other's faithfulness (2 Tim 2:13). THM3 shows what such an unconditional member does **structurally**
in a ring of conditional ones. That is a fact about rings. It says nothing about the text.

**65.OPEN1.** *([REV] answered in 66.)* General networks: in a directed graph of conditional covenants, the consistent states
are determined by the strongly connected components and the unconditional nodes. Prove the general
statement, as 36.THM1 does for knowledge.
