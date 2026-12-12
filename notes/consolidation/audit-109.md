# Verification audit of stage 109 (repairs of audit-108; ValidityAgency; MembershipMatrix; open-classification)

## Verdict

**Not yet releasable as 0.2.0.** The Lean is sound: everything builds, there are 70 modules and 1423
theorems (`AxiomCheck.lean` has 1423 `#print axioms` lines, which matches the script's regex), and the
new theorems I sampled use only `propext`, `Classical.choice` and `Quot.sound`. Most repairs are in
place. Four problems remain blocking:

- Stage 109's two new headline claims repeat the fault that audit B1/B2 found. They call something
  "derived" when it needs data beyond the source it is said to come from:
  - "capacity as ability derived from B" needs an outcome map `out : H → X` and a link from the act to
    a B moment, and CORE has neither;
  - "coercion derived from B and W except a free baseline" needs a free acceptable set `ok` that Lean
    never ties to W, plus a designated refusal cell and another agent.
- Two of the original blocking findings (B2, B5) are still unrepaired at locations the audit listed by
  line.

Counts: 9 blocking findings of audit-108 → **5 REPAIRED, 4 PARTLY** (B2, B4, B5, B7). 24 non-blocking →
**22 REPAIRED, 2 PARTLY** (N2, N14). New findings: **4 blocking
(V1–V4), 14 non-blocking (V5–V18).**

I built three scratch checks
(a scratch file `Check109.lean`, not kept in the repository):
- (a) one choice structure `ch`, two outcome maps, opposite `AbleB` verdicts (V1);
- (b) one `ch`, `out`, baseline and history, with `ok = {true}` against `ok = univ`, opposite `CoercedB`
  verdicts (V2);
- (c) the bond half of `role_change` is `bond_role_invariant … rfl` (V6).

---

## 1. Audit-108 findings

| # | Verdict | Remaining (file:line) |
|---|---|---|
| B1 presence record | REPAIRED | Small residue only: CORE.md:568 heading "What is derived (no new primitive)" still contains the join/leave row. It is annotated at :590, not moved as the audit asked. DEPENDENCIES.md:249 "join/leave derived" is unqualified. The open-classification.md:354 bullet is stale (it says SYNTHESIS §8.1 and CORE §6 were not yet fixed; they were). |
| B2 understanding "derives" | **PARTLY** | Still unmarked: 108:43–44 (listed as "*Derived:* understanding a promise is knowing what it commits you to"; audit 108:36); 108:137 "one derives (understanding)" (audit 108:130; the REV at :145 covers only the NFC point); 108:169 "Understanding is derived" (audit 108:160); SYNTHESIS.md:768 "Understanding derives from knowledge" (§9); 106:191 and 106:196 ("Understanding derived from knowledge …", "the derived understanding"). |
| B3 coercion separation by construction | REPAIRED | CORE row 15, the count sentence (:537–541) and §7 (:708–709) are consistent. The 106 tags and the "three data" and "two conjuncts" wording are fixed. |
| B4 ability vs B | **PARTLY** | The work was done, but the result is overclaimed (V1, V2). Stale text that contradicts 109: 108:47–48 ("Independent extension: … capacity read as ability; coercion with a baseline"); SYNTHESIS.md:900–902 (§11.3: "as ability it needs a minimal `Ability` structure … `CoGround` (baseline plus attribution) is an extension"); DEPENDENCIES.md:35 ("independent extensions"); CORE.md:630–632 (§6 item 2: "needs a baseline-and-attribution extension"); open-classification.md 106.OPEN2 ("ability IE"), 106.OPEN3 and item 8 at :345 ("needs a counterfactual (intervention) structure"). |
| B5 "exactly at splits" | **PARTLY** | Still unqualified: 107:49–51 (the plain summary, an audit-listed location: "That choice arises **exactly** at splits … When two companies merge, no choice arises"); 107:334 ("merge \| obligation … (no rule choice)"); 108:101 ("merging \| succession, no rule choice"). The heir rule is still said to be needed "at splits only" at CORE.md:270, SYNTHESIS.md:744 and 81:141. |
| B6 `adequate_preserves_verdict` hypotheses | REPAIRED | CORE :98 and :111, SYNTHESIS §11.2, 105 (REV) and GLOSSARY. |
| B7 "every question" | **PARTLY** | 108:14 has a REV. CORE.md:16 ("108 classifies every remaining question") and SYNTHESIS.md:15 ("The five-way classification of every remaining question is in 108") are unmarked. 109:7 and 109:48 claim "every recorded open label (214)", but 109.OPEN1–5 are not classified (218 labels exist now). "214" counts the pseudo-label "06.OPEN-note"; the real `NN.OPENk` labels in the table number 213, and DP has 90 of them, not 91. |
| B8 7×7 matrix | REPAIRED | The matrix exists and its arithmetic is right (28 + 16 + 1 + 4 = 49; overview matches detail). Status quality: see V6. |
| B9 101 REV inverted | REPAIRED | The wrong text is kept and a corrected marker follows (101:136). |
| N1 | REPAIRED | 104:63 REV. |
| N2 | **PARTLY** | 108:71 "S2 ⇒ S3 only for c ≥ 0" has no marker. 104:40, 104:141, 104:222, CORE and SYNTHESIS are fixed. |
| N3 | REPAIRED | |
| N4 | REPAIRED | SYNTHESIS §11.1. |
| N5 | REPAIRED | 105:31 and DEPENDENCIES ranges. |
| N6 | REPAIRED | 105:31 REV; GLOSSARY. |
| N7 | REPAIRED | |
| N8 | REPAIRED | 106:24. |
| N9 | REPAIRED | |
| N10 | REPAIRED | `cap_power_vs_ability`; docstring. |
| N11 | REPAIRED | ValidityConditions docstring. |
| N12 | REPAIRED | 108:171. |
| N13 | REPAIRED | |
| N14 | **PARTLY** | 107:325 ("1 join \| knowledge \| ARG2 \| unresolved (argued)") is unmarked. It is covered only implicitly by the "superseded" REV row at 107:337. The other parts are fixed. |
| N15 | REPAIRED | Labels rewritten as "REV at 104 (label corrected by 109.REV10)". This is an in-place edit of marker text, but it is labelled. |
| N16 | REPAIRED | |
| N17 | REPAIRED | 107 REV; 109 restatement. |
| N18 | REPAIRED | Lean `stay_forgets_movers`; 107:194; SYNTHESIS; DEPENDENCIES:34. |
| N19 | REPAIRED | The conjunct is replaced with the same name; the change is recorded. |
| N20 | REPAIRED | 107 REV. |
| N21 | REPAIRED | |
| N22 | REPAIRED | DEPENDENCIES rows for 104–107 and 109. The ranges match the notes: 104.THM1–9/CEX1–4, 105.THM0–3, 5–11/CEX1–6, 107.THM1–10/CEX1–9, 109.THM1–14/CEX1–10. |
| N23 | REPAIRED | CORE:676. |
| N24 | REPAIRED | 106.OPEN3 REV; 109 "Decidability". |

---

## 2. New findings

### Blocking

**V1. "Capacity as ability is derived from B" needs data that B and CORE do not have. By 108.DEF1 it is IE (an outcome map) plus DP over it, the same pattern as B1.**
- *Where.*
  - 109:29–32, 109:111 ("So capacity as ability is derived from B"), 109:228 (class "derived mathematical property (corrects 106's IE)");
  - CORE.md:357–359 (§2 C, "**derived from B**"), CORE.md:530 (row 15), CORE.md:539 ("reduced … to B as ability");
  - 106:62–63 REV ("Capacity as ability is derived from B"), 106:263 REV ("DP from B");
  - DEPENDENCIES.md:98 and :250;
  - the commit message.
- *Evidence.*
  - `AbleB ch i out φ := ∃ h₀, Guarantees ch i (ch i h₀) (fun h => out h ∈ φ)`. The map `out : H → X` is a free argument. CORE has no map from B's histories to the content space X: §2 B has none, and 101's `World.out : ℕ → Option X` is indexed by time, not by B's histories.
  - Scratch check (a): one choice structure `fun _ h => h` on `Bool`. With `out = fun _ => true`, `AbleB … {true}` holds; with `out = fun _ => false`, it fails. So ability is not a function of B.
  - The note itself says the map "is needed (not a validity datum)". Under 108.DEF1, DP requires "no new datum", whatever layer the datum belongs to.
  - Nothing links 101's act time `t` to a B moment either. The `ch` in `ValidityAgency` is a single-moment `Moment` structure chosen freely.
- *Triviality and direction.*
  - `canSee_abilityOf` is an unfolding.
  - `ability_representable_iff` builds the choice structure from the `Ability` itself (`HistOf ab`). It shows the two formalisms translate into each other, not that a given promiser's ability is fixed by B's data.
  - `bound_iff_ableB` is by construction, as tagged.
  - None of the three shows that ability is fixed by B.
- *Repair.* Restate everywhere as: "capacity as ability is **expressible** in B's choice structure (`canSee_abilityOf`, `ability_representable_iff`), **given** an outcome map from histories to contents and a B moment for the act. Neither is in CORE. Class: IE (the outcome map) + DP over it; 106's `Ability` is replaced by B plus that map, not eliminated." Correct CORE §2 C, row 15, the count sentence, the 106 REVs and DEPENDENCIES to match.

**V2. "Coercion derived from B and W except a free baseline" overstates. W never enters the Lean, and the acceptable set, the refusal cell and the outcome map are free parameters too.**
- *Where.*
  - 109:33–38, 109:113–121, 109:229–230 (classes "derived mathematical property");
  - 109:557–559 (standing check (a): "coercion given a baseline are derived from B and W");
  - CORE.md:361–366 and CORE.md:530/539–540 ("coercion reduced to B and W but for a free baseline");
  - 106:263–264 REV ("Against B and W, coercion is DP given a baseline");
  - DEPENDENCIES.md:98 and :250;
  - the commit message.
- *Evidence.*
  - `RefuseOk ch out ok p Kr j Kj` takes `ok : Set X` as a free argument. The docstring says it is "read from the will W (for instance … `w.L p t`)", but no definition or theorem makes that link.
  - Scratch check (b): `CoercedB chT outT {true} false false true true (true,false)` holds and `CoercedB chT outT univ … ` fails. Coercion flips with `ok` alone, exactly as it does with the baseline in `baseline_free`.
  - The designation of `Kr` (which cell is "refusing") and of `j` (the coercing agent) are also free.
  - The attribution "derived" (THM2b–c) is a reading: `toCoGround` *defines* `byOther := decide (ch j h₁ ≠ Kb)`, and `coerced_toCoGround` reads it back. This is the same construction-then-readback that 109.REV2 calls "by construction" for understanding.
- *Repair.*
  - Restate as: "106's three coercion data are **definable** over B given an outcome map, an acceptable set (a reading of W, not formalised), a refusal cell and a baseline cell. Attribution is then redundant (`coercedB_iff`). Of these, the baseline is the datum argued to be normative (109.ARG1)."
  - Class: IE (outcome map, acceptable set, baseline) + DP over them. Do not say "derived from B and W".
  - In 109's table, tag THM2a and the attribution row [by construction of `toCoGround`].

**V3. B5 is unrepaired at its audit-listed plain-summary location and at two classification rows; the false "no choice at merges" stands.**
- 107:49–51, 107:334, 108:101 carry no marker.
- Scratch confirmation is already in Lean: `choice_without_split` (`mergeR` has no split, yet `mergeR ≠ extinct` and both are heir rules within it).
- CORE.md:270, SYNTHESIS.md:744 and 81:141 still say an heir rule is needed "at splits only".
- *Repair:* add `[REV 109.REV5 …]` markers at 107:49 and 107:334 and at 108:101 ("among total rules"). Add a [109] note at CORE:270 and SYNTHESIS:744 ("among total rules; with extinction, at every succession"), and a 109.REV5 clause in the 81:141 marker.

**V4. B2 is unrepaired at three audit-listed locations in 108 and in SYNTHESIS §9.**
- 108:43–44, 108:137, 108:169 and SYNTHESIS.md:768 still state that understanding derives from knowledge, without a marker.
- *Repair:* add 109.REV2 markers. For SYNTHESIS:768, add "[109] can be read as knowledge, set by construction; adoption UPC".
- Also mark 106:191/196 ("derived understanding" → "understanding read as knowledge").

### Non-blocking

**V5. `baseline_free` is tagged "[model; substantive (small)]" (109:178, 109:239) while CORE.md:540 calls it "a Padoa pair by construction". CORE is right.**
- `Kb` is an unconstrained argument of `CoercedB`. All other inputs are fixed, and `CoercedB` reads `Kb`. So the pair shows only that the predicate depends on its free argument. That matches CORE §4.1:506–510's definition of "definitional" (a non-definability that holds "merely because the datum is a free field").
- The "gunman" and the "non-donor" are literally the same structure (`chT`, `outT`), differing only in the label `Kb`. That they are the gunman and the non-donor is argued (ARG1), not modelled.
- Standing check (f) at 109:566–567 ("each … can vary in other models, so the pair is not vacuous") does not address whether the pair is by construction.
- *Repair:* tag CEX1 [model; by construction], and say what the content is: the identification of the two cases is argued.

**V6. Matrix: some "✓L" cells are by construction under the matrix's own standard, so "28 proved" overstates.**
- **7/obligation** ("Bonds follow the party", ✓L `role_change`, `bond_role_invariant`). The bond conjunct of `role_change` is `wDep_bound` for one world shared by `orgKeep` and `orgSwap`. Scratch check (c): it is an instance of `bond_role_invariant … rfl`. The matrix itself marks `bond_role_invariant` [bc] at 7/identity and 2/commitment. This cell should be [bc] (count 27/17).
- **2/obligation** ("Bond persists", ✓L `departure_two_ways`). It holds because `Bound` has no presence argument, which is exactly the reason given for [bc] at 2/commitment.
- **1/entitlement** ("Joining confers no claim", `no_claim_without_act`). Presence occurs nowhere in the statement, so the "joining" content is by construction.
- **5/commitment** (`split_attitudes_diverge`). `wSplitK` never uses `splitR`; `SplitsAt splitR 0` is merely conjoined. Divergence holds because `K` is free per party.
- **6/entitlement** (`merge_claims_accumulate`). Admitted [by construction of `HoldsClaimH`] at 109:483, yet counted ✓L.
- *Repair:* recount, either "28 cells cite a Lean theorem; of them N hold by construction", or move 7/obligation to [bc] and tag the other four "✓L (bc for the case-specific part)". Correct the commit-message and summary counts.

**V7. Wrong internal cross-references in 109.**
- :419 "coincide for agreement (THM3)" should read THM6 (`jconAt_congr`); THM3 is `cap_power_vs_ability`.
- :510 "by the same mechanism as CEX6" should read CEX7 (`ck_join_fails`); CEX6 is `absence_suspends_authority`.
- :540 "(CEX3)" should read CEX4.
- :541 "107.OPEN2 is partly answered by CEX7" should read CEX8 (`promisee_fission`).
- :542 "by THM8 and CEX6" should read THM11 and CEX7.

**V8. Lean docstring labels do not match the note labels** (the class of fault in N16).
- ValidityAgency uses VA.THM1a–f and VA.THM2a–e:
  - VA.THM1c = `canSee_iff_ableB` (note: part of 109.THM1b);
  - VA.THM1e = `bound_iff_ableB` (note: 109.THM1c);
  - VA.THM1f = `unable_of_preventable` (note: 109.THM1d);
  - VA.THM2e = `baseline_free` (note: 109.CEX1).
- MembershipMatrix uses MX.THM1–9 and MX.CEX1–7 (MX.THM1 = 109.THM6, MX.CEX1 = 109.CEX4, …).
- `not_ableB_empty` is "[immediate]" in Lean and inside "THM1b [general; small]" in the note.
- *Repair:* make the docstrings cite 109 labels.

**V9. 109.THM7 (`dead_promiser_bond`) is tagged "[general; from 101.THM9]".**
- "No hypothesis on revocation is needed: … the dead perform none" holds because `Dead` includes "performs no act".
- That clause is [by construction], as 109.THM9 says for its analogue. Tag it the same way.

**V10. Remaining B7 residue: CORE.md:16 and SYNTHESIS.md:15.** Add a [109] marker restricting "every remaining question". The 109.OPEN1–5 labels are not classified.

**V11. open-classification.md is stale against 109 in several rows.**
- The "Apparent mis-recordings" section (:348–360) lists items that 109 has since fixed:
  - SYNTHESIS §8.1/§8.4 on 81.OPEN1;
  - CORE §6 scope text;
  - "SYNTHESIS has not been updated";
  - "open-classification.md does not exist yet";
  - the "(working tree)" wording.
- 106.OPEN2 ("ability IE"), 106.OPEN3 and item 8 contradict 109 §A.
- 107.OPEN2 (status OPEN) and 107.OPEN5 (status OPEN, OPEN-M) are partly answered by 109.CEX8 and answered for the static model by 109.THM11/CEX7. Their statuses should read PARTLY.
- Its count line (:310, :333) counts "06.OPEN-note" as an `NN.OPEN` label. Without it there are 213 labels and DP is 90.

**V12. Spot-check of open-classification.md (25 rows).**
- Correct (19): 06.OPEN4, 08.OPEN2, 10.OPEN1, 11.OPEN3, 24.OPEN1, 25.OPEN1, 32.OPEN3, 36.OPEN1, 58.OPEN2, 59.OPEN7, 63.OPEN2, 68.OPEN2, 70.OPEN3, 85.OPEN2, 104.OPEN1, 105.OPEN4, 107.OPEN3, 107.OPEN6, 108.OPEN1.
- Misclassified or questionable (6):
  - **09.OPEN6** (SV). Its answer (12) introduced the primitive shared will P4ˢ, now CORE row 12. By the file's own rule for "NFC (historical)" it should be NFC (historical), or SV with that note.
  - **90.OPEN1** (IE, marked uncertain). Its answer (92's `eff`) is now CORE N's operational semantics. By the file's own rule, NFC (historical).
  - **106.OPEN2, 106.OPEN3.** Their justifications are stale against 109 (see V11).
  - **107.OPEN2, 107.OPEN5.** Status should be PARTLY (see V11).
  - **16.OPEN1** (UPC). It is an open-ended search for counterexamples to sufficiency, so OPEN-M is at least as apt. It is flagged "uncertain"; acceptable.

**V13. N2 residue.** 108:71 "S2 ⇒ S3 only for c ≥ 0" has no marker.

**V14. N14 residue.** 107:325 is unmarked. 109's matrix (3/knowledge, 1/knowledge) supersedes it, but the row is not pointed there.

**V15. CORE §6 item 2 (CORE.md:630–632) contradicts CORE §2 C after 109.**
- It still says "uncoerced" "needs a baseline-and-attribution extension".
- It also says "coercion and genuineness remain free normative data in C". Either align it with §2 C, or (after V2) with the restated claim.

**V16. SYNTHESIS has no summary of 109's new results** (§A, §B).
- §11.4 "Limits" (SYNTHESIS.md:930–931) still says "knowledge and attitude under splits are argued". 109 proves the attitude half (`split_attitudes_diverge`) and leaving/joining for knowledge (`ck_subgroup`, `ck_join_fails`).
- 107.OPEN2 and 107.OPEN5 in 107 carry no "[REV] partly answered in 109" markers, although the log's convention (e.g. 32.OPEN3) adds them.

**V17. 109 §A plain summary (:107–111) says "The two notions agree exactly".**
- They agree only for abilities whose options all have results (`ability_representable_iff`). The Results section says so; the plain summary should too.

**V18. 109.REV13 (:89–95) claims the 107/108 misclassifications are "split or corrected".** 107:325 and 107:334 are not (V3, V14).

---

## 3. Checks requested

**(a) Capacity as ability.** It is not justified as "derived from B" (V1).
- `canSee_abilityOf` is an unfolding.
- `ability_representable_iff` is a representation theorem whose witness is built from the `Ability` (`HistOf ab`).
- `bound_iff_ableB` is by construction.
- All three need `out : H → X`, a datum absent from CORE, and a choice of B moment for the act.

**(b) Coercion.**
- `coerced_toCoGround` holds by construction of `toCoGround`.
- `coercedB_iff` is a correct, immediate redundancy lemma, given that `byOther` is *defined* as baseline deviation.
- `baseline_free` is a valid Padoa pair, but definitional (V5).
- "Except a free baseline" omits the free `ok`, `Kr` and `out` (V2).

**(c) Matrix.**
- Every ✓L cell cites a theorem that exists, builds and matches its cell text. Statement checks: `jconAt_congr`, `dead_promiser_bond` (m ≠ cont, Dead, no release or realisation), `dead_claim_persists` (m ≠ cont, ¬rv, Dead promisee, no realisation), `dead_vs_left`, `dead_promiser_discharged`, `ck_subgroup`, `ck_join_fails`, `promisee_fission` (duplication: any ∧ ¬every; designations agree; extinction ¬any ∧ every), `heir_choice_iff_nonempty`, `extinct_total_iff`, `choice_without_split`, `merge_claims_accumulate` and `merged_intends_conflict`.
- The counts 28/16/1/4 are arithmetically right and the overview matches the detailed table.
- The ✓L/[bc] split is inconsistent: 7/obligation should be [bc], and four more cells are by construction in their case-specific part (V6).

**Consistency (task 3).**
- "No necessary foundational correction" without a marker: none left. 108:27, 107:338 and CORE:17 are all marked.
- Understanding "derives": 108:43, 108:137, 108:169, SYNTHESIS:768 and 106:191/196 (V4).
- Coercion as genuine separation: none left.
- "Exactly at splits" without "among total rules": 107:49–51 and the "no rule choice" rows (V3).
- CORE §4.1 count sentence and §7: consistent with rows 15 and 19, except that the count sentence and row 15 inherit V1/V2's "reduced to B" / "derived from B and W".
- 1423 and 70 hold in SYNTHESIS:18, DEPENDENCIES:193 and the commit message. SYNTHESIS:16 keeps the historical 1379, labelled as of 108.
- DEPENDENCIES ranges `109.THM1–14, CEX1–10` match the note.

---

## 4. Release readiness (0.2.0, stages ≤ 109): would repeat a false or overstated claim unless fixed

1. "Capacity as ability is derived from B" (CORE §2 C, row 15, count sentence; 106 REVs; DEPENDENCIES; 109). It needs an outcome map and an act-to-moment link not in CORE (V1).
2. "Coercion derived from B and W except a free baseline". `ok` is not tied to W, and `Kr` and `out` are free; attribution is by construction of `toCoGround` (V2).
3. "Heir-rule choice exactly at splits / no choice at merges" in 107's plain summary, 107:334 and 108:101; "at splits only" in CORE:270, SYNTHESIS:744 and 81:141 (V3).
4. "Understanding derives / is derived" in 108:43, 108:137, 108:169 and SYNTHESIS:768 (V4).
5. "28 of 49 cells proved in Lean". At least one cell is by construction under the matrix's own standard, and four more are by construction in their case-specific part (V6).
6. `baseline_free` presented as substantive in 109 against CORE's "by construction" (V5).
7. "Every recorded open label (214) classified". It excludes 109.OPEN1–5 and counts a pseudo-label; CORE:16 and SYNTHESIS:15 still say "every remaining question" (V10, V11).
8. Stale contradictions that a reader of the release will meet:
   - SYNTHESIS §11.3 (ability "needs a minimal `Ability` structure"; `CoGround` "is an extension");
   - SYNTHESIS §11.4 Limits;
   - CORE §6 item 2;
   - DEPENDENCIES:35;
   - 108:47;
   - open-classification "mis-recordings" section and rows 106.OPEN2/3, 107.OPEN2/5 (V11, V15, V16).
9. Wrong cross-references in 109 (V7) and docstring/note label mismatches (V8).
