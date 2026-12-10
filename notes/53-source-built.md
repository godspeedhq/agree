# 53 — Carrying out, originating and authorising, built

*Stage 53. Date: 2026-12-10.*

## Plain-language summary

Stage 08 distinguished three ways of being the "source" of what happens:
- **execution**: your choice makes sure it happens;
- **origin**: your choice makes the difference, so that had you chosen otherwise, it would not have
  happened;
- **authorisation**: it falls within your will for someone who defers to you. This needs no causal
  role at all.

It claimed these come apart, with an instrument as the example of carrying something out without
originating it. Stage 39 found the example faulty: if you are the only one choosing, and your choice
makes sure of the outcome, then your choice also made the difference.

**This stage builds the corrected picture and proves the diagnosis.** You can carry something out
without originating it only if **the others' actual choices also make sure of it**: the outcome is
overdetermined. With two people, that means the other person alone makes sure of it. With more, it
may take several of them together (56.CEX1). All eight combinations of the three notions occur.

*Example:* two people each press a button, and the door opens if either button is pressed. Each made
sure it opened (execution). Neither made the difference: had either not pressed, the other's press
would still have opened it. So neither is an origin.

---

## 1. Results (`Source.lean`)

**53.DEF1 (08.DEF2 at one moment).** Two agents choose cells; every pair of cells is available
(independence of agents); the outcome φ holds or fails on each pair.
- **Execution by i:** i's actual cell guarantees φ, and φ is not settled regardless of the choices.
- **Origin i:** with j's actual cell fixed, i's actual cell gives φ and some alternative of i's does
  not.
- **Authorisation:** a separate datum (will plus deference). It has no causal clause.

**53.THM1 (`exec_not_origin`) [general for two agents; 56.CEX1 for three].** If i executes φ but is not its origin, then j also executes
φ. *Execution without origin is overdetermination.* ✓L

**53.COR1 (`sole_executor_is_origin`) [general for two agents].** If j has only one available cell, an executor is
an origin. This proves the stage 39 finding (39.REV9) about 08.CEX1's instrument row. ✓L

**53.THM2 (`all_combinations`) [model].** All 8 combinations of execution, origin and authorisation
occur. Execution without origin is realised with φ = "someone chooses yes" and both choose yes. ✓L

## 2. What changes

**53.REV1 (of 08.CEX1, 39.REV9).**
- "Execution without origin: an instrument" is replaced by "execution without origin:
  overdetermination" (THM1).
- An instrument who carries out a choice settled earlier is, at its own moment, either without
  alternatives (then it does not execute: φ is settled for it) or with alternatives (then, if
  sole, it is an origin, COR1).
- The **earlier** chooser's role is origin across moments. This needs a two-moment model and is not
  built here. The point stands that, at the instrument's own moment, "instrument" is not "executor
  without origin".
- The other rows of 08.CEX1 (usurper, permission, freelancer) are realised (THM2). The usurper and
  permission rows correspond to origin without authorisation, and authorisation with neither.

**53.ARG1 (link to 37.THM1).** Stage 37 found that "execution" in the role sense is the general
"made a difference" relation. Here, with 08's stricter "guarantees" reading, execution and origin
separate only through overdetermination. The two stages agree: whatever reading is taken, a party who
**alone** brings something about is its origin.

## 3. Open questions

None new. (06.CEX3 and 11.CEX1 remain for the commitment machinery: 52.OPEN1.)
