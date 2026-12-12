# 110 — Verification audit of 109; final repairs; release 1.0.0 (provisional)

*Stage 110. Date: 2026-12-12. Consolidation. A fresh adversarial agent audited the repairs of 109
([consolidation/audit-109.md](consolidation/audit-109.md)). The Lean was sound: 70 modules, 1423
theorems, standard axioms only. Of audit-108's findings, 5 blocking and 22 non-blocking were
repaired, and 4 blocking and 2 non-blocking only in part. The audit found 4 new blocking (V1–V4) and
14 non-blocking (V5–V18) problems. This stage records the repairs as 110.REV1–11 and decides the
release. No new Lean result; two module headers gain a label note.*

## Plain-language summary

The second audit found that 109 had overcorrected in one direction while repairing another. Stage
109 said that "being able to repay" and "being coerced" could be **derived** from the existing
account of choice. They cannot quite be. The account of choice speaks of *histories* (ways things
can go). A promise speaks of *outcomes* (what is owed). To say "Ade's option guarantees repayment",
something must say which histories count as repayment: a map from histories to outcomes. The core
does not have that map. So both are **expressible** in the account of choice once that map is
supplied. They are extensions, with derived results over them, not derivations.

Coercion needs even more: which outcomes the promiser finds acceptable (in principle from their
will, but the link is not formalised), which option counts as "refusing", and the **baseline**:
what the other party would otherwise have done. Given all that, "another party caused it" follows,
and there is no coercion when the other party's choice makes no difference.

The other blocking items were leftover overstatements that 109 missed: "the heir-rule choice arises
only at splits" (true only for rules that always pass obligations on), "understanding is derived"
(it is a reading set by construction), and the count of matrix cells "proved in Lean".

**Release.** After these repairs no blocking finding stands. The theory survives with **one minimal
foundational correction** since 0.1.0 (the presence record, for changing membership) and several
honest downgrades of earlier claims. A release is made (RELEASE.md). Its number is **1.0.0
(provisional)**, not 0.2.0, because RELEASE.md's own versioning rule says that a change to the
primitives is a major change, and the presence record is one. The major number records that the
primitive list changed; it does not mean the foundation is stable or complete.

## Revisions (110.REV1–11)

- **110.REV1 (V1).** Capacity as ability is **expressible in B given an outcome map** (and a B moment
  for the act), neither of which is in CORE: IE (the map) + DP over it. `canSee_abilityOf` is an
  unfolding; `ability_representable_iff` shows the two formalisms translate (for abilities whose
  options all have results); `bound_iff_ableB` is by construction. Markers in 106, 108, 109; CORE §2 C,
  row 15, the count sentence, §6 item 2; SYNTHESIS §11.3, §12; DEPENDENCIES.
- **110.REV2 (V2).** Coercion is **definable over B given an outcome map, an acceptable set (a reading
  of W, not formally tied to it), a refusal cell and a baseline**: IE + DP. Attribution, defined from
  the baseline in `toCoGround`, is by construction and then redundant (`coercedB_iff`). Same
  locations as REV1.
- **110.REV3 (V3, B5 residue).** "Exactly at splits / no choice at merges / at splits only" marked
  "among total rules" at 107 (summary and classification row), 108 (merging row), 81's marker, CORE §2 P
  and SYNTHESIS §9.
- **110.REV4 (V4, B2 residue).** "Understanding derives" marked as a reading set by construction at
  108 (summary, ARG1, standing check), 106 (THM5d–e) and SYNTHESIS §9.
- **110.REV5 (V5).** `baseline_free` is [by construction]: the baseline is an unconstrained argument;
  that the two cases are the gunman and the non-donor is argued (109.ARG1).
- **110.REV6 (V6).** Matrix recount: 27 cells cite a Lean theorem with case-specific content, 17 hold
  by construction (7/obligation moves to [bc]), 1 argued, 4 open. Of the 27, four (2/obligation,
  1/entitlement, 5/commitment, 6/entitlement) are by construction in their case-specific part.
- **110.REV7 (V7, V8).** Cross-references in 109 corrected by markers (THM3 → THM6; CEX6 → CEX7;
  CEX3 → CEX4; CEX7 → CEX8; THM8, CEX6 → THM11, CEX7). The Lean docstring labels VA.* and MX.* are
  internal; the table below maps them to 109's labels by theorem name.
- **110.REV8 (V9).** 109.THM7's "no revocation hypothesis needed" is by construction of `Dead`.
- **110.REV9 (V10–V12).** CORE and SYNTHESIS no longer say 108 classifies "every remaining question"
  without qualification. The classification table counts 213 genuine labels (06.OPEN-note is a
  pseudo-label; DP 90). 09.OPEN6 and 90.OPEN1 are marked NFC (historical); 106.OPEN2–3 and
  107.OPEN2, 107.OPEN5 are updated; 109.OPEN1–5 are added (IE, UPC, SV, OPEN-M → DP, NFC?). The stale
  "mis-recordings" section is marked historical.
- **110.REV10 (V13, V14, V18).** 108's "S2 ⇒ S3 only for c ≥ 0" row and 107's "1 join | knowledge" row
  are marked.
- **110.REV11 (V15–V17).** CORE §6 item 2 aligned with §2 C; SYNTHESIS gains §12 (109–110 results) and
  its §11.4 limits are updated; 107.OPEN2 and 107.OPEN5 carry "partly answered in 109" markers; 109's
  "the two notions agree exactly" is restricted to abilities whose options all have results.

## Cross-reference of Lean docstring labels (110.REV7)

| Lean label | Theorem | Log label |
|---|---|---|
| VA.THM1a | `canSee_abilityOf`, `abilityOf_nonempty` | 109.THM1a |
| VA.THM1b | `not_ableB_empty`, `canSee_of_empty_option` | 109.THM1b (part) |
| VA.THM1c | `canSee_iff_ableB` | 109.THM1b (part) |
| VA.THM1d | `ability_representable_iff` | 109.THM1b |
| VA.THM1e | `bound_iff_ableB` | 109.THM1c |
| VA.THM1f | `unable_of_preventable` | 109.THM1d |
| VA.THM2a–d | `coerced_toCoGround`, `coercedB_iff`, `coercedB_dm`, `not_coercedB_of_no_dm`, `coercedE_iff` | 109.THM2a–d |
| VA.THM2e | `baseline_free` | 109.CEX1 |
| MX.THM1 | `jconAt_congr` | 109.THM6 |
| MX.THM2 | `dead_promiser_bond` | 109.THM7 |
| MX.CEX1 | `dead_promiser_discharged` | 109.CEX4 |
| MX.* (rest) | `dead_claim_persists`, `dead_vs_left`, `roleAuth_*`, `absence_suspends_authority`, `ck_subgroup`, `ck_join_fails`, `no_claim_without_act`, `promisee_fission`, `merge_claims_accumulate`, `split_attitudes_diverge`, `merged_intends_conflict` | 109.THM8–14, CEX5–10, in the order of 109 §B |

The last row is coarse: 109 §B gives each theorem name beside its label, so the name is the reliable
key.

## The theory after 104–110, in one paragraph

The root is joint consistency; richer agreement is a conjunction of independent components; every
claim names its outcome space, grain and reading. Degrees of will are optional structure, with three
named strong agreements needing different comparisons. Commitment is attitude and bond; ext is the
user's preferred model, not a theorem; of the validity conditions, capacity as power is redundant,
capacity as ability and coercion are expressible in the agency structure given an outcome map (and,
for coercion, an acceptable set, a refusal cell and a baseline), understanding is a reading, and
genuineness is free. Changing membership needed one new datum, the presence record; splitting and
merging enter by an extension with a choice of heir rule. Nineteen primitive data (five conditional),
six stipulated laws, twenty-two kept forks.

## Standing check

- (a) Free vs derived: the outcome map, acceptable set, refusal cell and baseline are free data of
  an extension; the presence record is a primitive datum (row 19).
- (b) Hypotheses: as restored in 109; abilities with non-empty options for the representation.
- (c) No Greek or Hebrew.
- (d) Tags corrected: `baseline_free`, `coerced_toCoGround` [by construction]; `canSee_abilityOf`
  an unfolding; `coercedB_iff` immediate.
- (e) No new module.
- (f) `baseline_free`: every listed datum is fixed and only the baseline varies; it is by
  construction, as now tagged.
- (g) Not applicable.

## Doubts

- Two audit rounds have each found overstatements in the previous round's repairs. The pattern is
  the same each time: a construction that sets a field and reads it back is reported as a
  derivation. A third round might find more. The release is provisional for that reason.
- Whether an outcome map from B's histories to X belongs in the core (it would turn several IE + DP
  rows into DP) is a question about the frame (component F) and B together. It is not opened here;
  it is recorded as 110.OPEN1.

## OPEN

- **110.OPEN1.** Should the core contain a map from B's histories to the outcome space X? If so,
  capacity as ability becomes DP, and coercion's remaining data are the acceptable set, the refusal
  cell and the baseline. Class if added: NFC (a new link between F and B) or IE, depending on whether
  a current target needs it.
