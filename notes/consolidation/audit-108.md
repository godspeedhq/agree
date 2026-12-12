# Adversarial audit of stages 104–108 (for the 109 record)

## Verdict

**Not releasable as written.** The Lean is sound: all four modules build, the theorem count (1379) and
module count (68) match, and the axioms are standard. Of about 150 theorem-vs-prose checks, most are
faithful. The problems are in what the prose and the classification make of the Lean:

- three "derivations" are by construction, or rest on new data;
- one non-derivability claim is by construction, and CORE counts it as a genuine separation;
- one "exactly at splits" claim silently assumes totality, which excludes a branch the same rows keep;
- one guarantee in CORE drops a hypothesis it needs;
- two user decisions (4 and 5) are only partly carried out, and decision 3's "derive from agency" was
  not attempted, although the needed structure already exists.

108.ARG1's "no necessary foundational correction" holds only because 108 does not apply its own
DEF1 tests to the presence record.

**Counts: 9 blocking (B1–B9), 24 non-blocking (N1–N24).**

Scratch Lean (built with `lake env lean`, not in the repository) confirmed three of the findings:
- a heir-rule choice exists without any split once extinction is admitted (B5);
- `stay {0} univ = stay {0} {0}` (N18);
- the `adequate_preserves_verdict` conclusion fails without surjectivity (B6).

---

## Blocking findings

### B1. The presence record is a new datum, but it is called "derived / no new primitive / DP", and 108 contradicts itself on it

**Where.**
- 107:12 "Joining and leaving need no new primitive".
- 107:115 "*Status:* derived; **no new primitive**".
- 107:318, 322, 324 (class "derived").
- 107:336–337 "a datum of the same kind as the wills, not new structure".
- 108:88 (row "81.OPEN1 joining, leaving | … | DP").
- 108:133 and 108:138 ("Its primitive list gains one conditional datum").
- 108:177–178 ("The count therefore rises by one, while the theory's assumptions do not grow").
- CORE §4.3:576, under the heading "What is derived (no new primitive)".
- CORE §6:655 "statable as derived notions".
- CORE §4.1 row 19 (the same datum counted as a primitive).
- SYNTHESIS §8.1:588 "derived over a presence record".
- 81:141 REV ("presence record (derived)").
- DEPENDENCIES:33 ("not new structure").

**Problem.**
- 108.DEF1 defines DP as "proved … from existing primitives, **with no new datum**". `Pres : ℕ → Set ι`
  is a new free datum: 107.OPEN6 says so, and CORE §4.1 adds it as primitive row 19.
- By 107's own `jcon_iff_fill`, at a single time presence collapses into the wills. Over time it does
  not: THM2c's "has just joined", `MemberDuty`, and CEX2 all read `Pres`, not the wills. So it is
  information that the existing data do not carry.
- Under 108.DEF1's own NFC test ("a CORE statement … was false or **missing**, and a target cannot be
  stated without changing it"), adding row 19 to CORE's primitive list for variable-population
  targets meets the test. 108.ARG1's "no necessary foundational correction" is reached by calling
  the change "scope text" even though the primitive table changed.
- 108:178 ("the theory's assumptions do not grow") contradicts 108:138 ("primitive list gains one
  datum").
- The same pattern recurs elsewhere:
  - role change is classed "DP [by construction]" (108:96), but `Org.role` is a new time-indexed datum
    (107:332 itself says "roles a separate time-indexed datum");
  - "membership duties pass" (108:89) is DP, but `MemberDuty Pres i t := i ∈ Pres t` is the presence
    predicate renamed.

**Evidence.**
- `def JCon (S : Set ι) (P : Profile ι X) : Prop := ∃ x, ∀ i ∈ S, x ∈ P i`, with `Pres` a free argument
  everywhere.
- `def MemberDuty (Pres : ℕ → Set ι) (i : ι) (t : ℕ) : Prop := i ∈ Pres t`.
- `structure Org … where pres : ℕ → Set ι; role : ℕ → ι → R; w : World ι X`.

**Repair.**
1. Classify joining, leaving and absence as **IE (a conditional datum) + DP over it**, or state openly
   that it is a minimal NFC to CORE's primitive list, and amend 108.ARG1 and the 108 headline to match.
2. Delete "no new primitive" and "not new structure" in 107, 108, CORE §4.3/§6, SYNTHESIS §8.1,
   81 REV and DEPENDENCIES:33, and move the CORE §4.3 row out of the "no new primitive" table.
3. Delete 108:178's "assumptions do not grow".
4. Reclass role change and membership duties as IE (+ DP by construction).

### B2. "Understanding derives from knowledge" is a stipulated reading, set by construction; the same documents call its adoption an unresolved choice

**Where.**
- 106:68 "derives cleanly from knowledge".
- 106:265 (class DP).
- 108:36, 108:86 ("understanding | derived from knowledge | DP"), 108:130, 108:160.
- CORE:344–349 ("*Understanding* derives from I").
- CORE §4.1 row 15 ("understanding **reduces** to I … understanding derived").
- CORE §4.3:575.
- CORE §6 item 2:615 ("'Understood' does belong to I").
- SYNTHESIS §11.3 ("Understanding derives from knowledge").
- 101:136 REV.
- DEPENDENCIES:35.

**Problem.**
- Nothing shows that the `und` field must equal knowledge. The only link is a model in which the field
  is *set* to it:
  `noncomputable def Wund (ω) := wG ⟨true, true, decide (UndK readX cur ω), true⟩ (cur ω)`.
- `und_derived` then reads the field back. 106 itself tags this "matching by construction" (106:195,
  232).
- `UndK` is one proposed reading ("knows which content"), with the promiser's information `readX` as a
  model-level choice.
- 106.OPEN1 and 108:82 classify "objective vs subjective understanding" as **UPC**. A reading whose
  adoption is unresolved cannot also be the "derived" answer to what understanding is. CORE's
  "reduces to I" goes further than any cited result.

**Repair.**
- Reword everywhere to: "understanding **can be read** as the promiser's knowledge of the content
  (a definable reading, by construction: `und_derived`); its consequences (self-transparency,
  `undK_cell`; privacy, `und_private`) are DP; adopting the subjective reading is UPC (106.OPEN1)".
- In CORE §4.1 row 15, change "reduces to I" to "admits a reading in I (by construction)".
- Remove understanding from the CORE §4.3 "derived" table, or mark it conditional on the reading.

### B3. "Coercion is not derivable from 34's freedoms" holds by construction, but CORE counts it as a genuine separation

**Where.**
- 106:64–67 and 106:183–189 (THM5c, CEX6 tagged [model]).
- 106:264 (class DP "independence").
- 108:85 ("DP (non-derivability)").
- CORE §4.1 row 15 ("coercion is **separated** from 34's freedoms").
- CORE §4.1:526 ("one separated").
- CORE §7:691–692 ("the validity record partly (coercion …)" listed among the data **with genuine
  separation results**).
- SYNTHESIS §11.3.

**Problem.**
- `Coerced` never reads the freedom data `M`:
  `def Coerced (g : CoGround) : Prop := g.byOther = true ∧ g.refuseOk0 = true ∧ g.refuseOk1 = false`.
- So `coerced_with_all_freedoms` and `coercion_not_from_freedoms` hold for every `M` because `M` is an
  idle free field. This is exactly what CORE §4.1:493–496 defines as **definitional**, not genuine
  ("a non-definability result that does not hold merely because the datum is a free field").
- `Freedoms.model true true true true true` is an arbitrary all-true toy, not a model of the gunman
  case. The claim "the gunman's victim has every freedom" is argued, not proved.
- "No single further datum decides it" is trivial for a conjunction of three Booleans.
- The prose is also wrong in two details:
  - 106:65 says coercion needs "**two** further data", but `CoGround` adds three (`refuseOk0`,
    `refuseOk1`, `byOther`);
  - 106:67 says the needy borrower is "one datum short of coercion", but `needLoan M = ⟨M, false,
    false, false⟩` fails two conjuncts (`byOther` and `refuseOk0`).

**Repair.**
- Tag THM5c and CEX6 [by construction] and say what they show: coercion is a free field relative to
  34's data; the non-derivability is argued.
- In CORE §4.1 row 15, change "separated" to "definitional (by construction)", and update the 526
  count sentence and §7:691–692 (drop the validity record from the genuine-separation list).
- Fix "two further data" and "one datum short".

### B4. Decision 3 (prefer derivation from agency) was not tried; "ability" duplicates B's existing choice-cell guarantee and is misclassified as an extension

**Where.**
- 106:62–63 ("needs a small new structure (options and their results)").
- 106:247 ("`Ability` and `CoGround` are new minimal structures, not reused ones").
- 106:263 (IE).
- 108:84 ("IE (ability)").
- CORE:349–350.
- DEPENDENCIES:35.
- 106.OPEN3 ("Neither [counterfactual baseline nor attribution] exists in the core").

**Problem.**
- The user asked for capacity, coercion, understanding and genuineness to be derived where possible
  from freedom, **agency** and knowledge. Component B already has the agency notion that ability needs:
  - `Moment.Guarantees ch i K φ := ∀ h, ch i h = K → φ h` (14.THM5);
  - `Consolidate.CanEnsure` ("i can ensure … by a real cell; the basis of difference-making and
    dstit");
  - `Collective.CanA`.
- `CanSee ab φ := ∃ a ∈ ab.opts, ab.res a ⊆ φ` is the same shape: some cell inside φ. So "capacity as
  ability" is a candidate **derivation from B** (DP), not an IE, and it was never compared with B.
- CORE §6 item 2 (pre-108 text, still at CORE:613–614) itself proposed that "uncoerced" may belong to
  B's choice structure. 106 tested only 34's `Freedoms`, not B's choice partitions (other agents'
  choices, which would supply the attribution `byOther`) or `Intervene`'s mechanisms (a candidate
  counterfactual baseline).

**Repair.**
- Define ability as `Guarantees` over B's choice partitions at the act's moment, and prove a bridge to
  `CanSee`. Reclassify capacity-as-ability as DP (from B), or document why B does not suffice.
- Test coercion's attribution against B's multi-agent choice partitions and its baseline against
  `Intervene` before declaring them an extension.
- Correct 106.OPEN3's "neither exists in the core".

### B5. "The rule choice arises exactly at splits; no choice at merges" silently assumes totality, which excludes the extinction branch the same rows keep

**Where.**
- 107:46–50 ("Both firms … one … or neither (extinction) are all consistent"; "That choice arises
  **exactly** at splits … When two companies merge, no choice arises").
- 107:198–200 (THM6b).
- CORE §2 P:274–275 ("A split is exactly where an heir rule must be chosen").
- SYNTHESIS §6 row "heir rule at a split" (branches "duplicate / designate one / extinguish"; "no
  rule choice without a split").
- SYNTHESIS §11.4 ("A rule choice exists iff there is a split").
- 108:93–94; GLOSSARY:414–417.

**Problem.**
- `split_iff_rule_choice` and `heir_unique` quantify only over `TotalHeir` rules. Extinction
  (`noHeir`) is **not total** (`split_rules` proves `¬ TotalHeir splitR noHeir`), yet the SYNTHESIS
  fork row and 107's summary keep it as a branch.
- Once extinction is admissible, a choice ("carry" vs "extinguish") exists at **every** non-empty
  succession relation, including merges and 81's bijections. Scratch Lean check (built): for
  `R = permGraph 1` on `Fin 2`, `¬ ∃ i, SplitsAt R i`, while both `R` and `fun _ _ => False` are heir
  rules within `R`, and they differ.
- So the unqualified "exactly at splits / no choice at merges" is false under the documents' own list
  of branches.

**Repair.** Restate as "among **total** heir rules, a choice arises exactly at splits
(`split_iff_rule_choice`)", and add that admitting extinction (a non-total rule) makes carry vs
extinguish a choice at every succession, merges and bijections included. Alternatively, drop
extinction from the fork row and say why.

### B6. CORE states `adequate_preserves_verdict` without the hypotheses it needs; the statement as written is false

**Where.**
- CORE §2 F:106–108 ("An adequate grain preserves every verdict for wills that draw only
  purpose-required distinctions").
- SYNTHESIS §11.2 ("Adequate grains preserve verdicts for p-saturated wills").
- 105:61–62 (plain summary).

**Lean.**
```
theorem adequate_preserves_verdict [Nonempty ι] {q : X → Y} {p : X → Z}
    (hq : Function.Surjective q) (h : Adequate q p) {P : Profile ι X}
    (hs : ∀ i, Saturated p (P i)) (r : Reading) : rverdict r q P = verdict (ofProfile P)
```

**Problem.** Surjectivity and nonemptiness are dropped (standard (b)). Without surjectivity the claim
fails. Scratch check (built): with `q = p = fun _ : Unit => true`, the grain is adequate, `emptyWills`
is p-saturated, and the strict reading says agree (`strict_respecting_needs_surjective`), while the
fine verdict is disagree.

**Repair.** Add "(surjective grain, at least one party)" in CORE, SYNTHESIS §11.2 and the 105
summary. Also add `[Nonempty ι]` where CORE:95–96 restates `respecting_fine_or_incomparable`.

### B7. Decision 5 not carried out as claimed: 108 says it classifies "every question still recorded anywhere in the log"

**Where.** 108:14 ("every question still recorded anywhere in the log"); 108.THM2 (about 14 rows).

**Problem.**
- The log has **213 distinct `NN.OPENk` labels**.
- 108.THM2 lists about 14 items. Of the 21 OPEN items opened by 104–107 themselves (104.OPEN1–5,
  105.OPEN1–4, 106.OPEN1–6, 107.OPEN1–6), only 107.OPEN6 is cited and 106.OPEN1 is covered
  implicitly.
- Unclassified examples:
  - 106.OPEN2 (drop capacity?), 106.OPEN3 (add a counterfactual structure?);
  - 107.OPEN2 (promisee fission), 107.OPEN4 (covenants with later generations);
  - 105.OPEN1 (default admissible set), 104.OPEN3 (level references ordinal or hidden calibration?).
- Several rows use labels that are not among the five classes: "DP (argued, not proved)" (108:110),
  "housekeeping", "deferred by instruction", "UPC, or unrepresentable by construction"; also 107:330's
  "bijective case recovers P exactly".

**Repair.** Either restrict the claim ("the questions decided after 103 and the foundational items of
SYNTHESIS §8"), or add a full table covering at least every OPEN item of 104–107 and the SYNTHESIS §8
items, each with exactly one of the five codes (or an explicit "not a theory question").

### B8. Decision 4 only partly carried out: the 7 cases × 7 consequences matrix has large unexamined cells

**Where.** 107 classification table (107:316–333); 108:88–96.

**Problem.** The user asked for the consequences of each of the seven cases for identity, agreement,
authority, knowledge, entitlement, obligation and commitment. The table covers about 15 of 49 cells.
- **Authority** is treated only for role change. Under join or leave, `RoleAuth` requires presence, so
  leaving ends role authority by definition; this is not stated.
- **Knowledge** is only argued (ARG2), and only for join and leave.
- **Commitment** is only argued (ARG3).
- **Ceasing to exist** is treated only for a promisee's silence (`orphan_bond`). The promiser's death,
  agreement after death (is it leaving?), and the claims of the dead are not.
- **Merging** is treated only for obligation.
- **Entitlement** under a split is deferred (107.OPEN2).

108 nevertheless presents changing parties as resolved.

**Repair.** Add an explicit 7×7 matrix to 107 or 108, marking each cell as proved (cite), by
construction, argued, or open. Do not present 81.OPEN1 as answered beyond the cells actually proved.

### B9. The 101 REV marker inverts 106's result on capacity

**Where.** 101-attitude-and-bond.md:136: "Q4: understanding derives from knowledge; capacity
**derives only as ability (as power it is idle)**".

**Problem.** 106 and 108 say the reverse:
- as power, capacity is redundant with E (`cap_power_idle`; DP);
- as ability, it "needs a small new structure" (106:62–63; IE at 106:263 and 108:84).

So "derives only as ability" is false by the project's own account. It also repeats B2's overclaim
("understanding derives").

**Repair.** "Q4: capacity read as power is redundant with E (106.THM5a); read as ability it is a real
condition (106.THM5b; see B4); understanding admits a reading as knowledge (106.THM5d–f); coercion
and genuineness stay free data."

---

## Non-blocking findings

- **N1.** 104:63–64. The plain summary cites "(104.THM8)" for agreement on the space of mappings; that
  is THM9 (THM8 is S2 ⇒ S3).
- **N2.** The "only for c ≥ 0" family of overstatements.
  - Places: 104:40–41 ("only if the bar is not negative"), 104:220, 108:64, CORE:178, SYNTHESIS
    §11.1 ("not otherwise").
  - Problem: `sumStrong_of_minStrong_nonneg` is a sufficient condition. With one party, S2 ⇔ S3 for
    every c. For n ≥ 2 the implication fails for every c < 0. So "only for c ≥ 0 / not otherwise" is
    false at n = 1.
  - Repair: say "at the same threshold, guaranteed for c ≥ 0, and failing for every c < 0 when
    n ≥ 2".
- **N3.** 104:141 and 104:144. CEX1 and CEX2 are proved (`minStrong_not_sumStrong_neg`,
  `sumStrong_not_minStrong`) but lack ✓L.
- **N4.** SYNTHESIS §11.1 tags `anchorStrong_ordinal` [substantive, small]. Its proof is `Iff.rfl`
  (weak) and `not_le.symm` (strict): near-immediate.
- **N5.** 105.THM4 does not exist. 105:31 cites "105.THM1–4", and DEPENDENCIES:242 gives the range
  "105.THM0–11".
- **N6.** Dropped surjectivity / nonemptiness hypotheses in 105 and the GLOSSARY.
  - 105:32–38: "defined exactly when strict and lenient coincide"; "all three coincide exactly when …";
    "Under a bijective grain they always coincide".
  - GLOSSARY:390–394: "and then all three agree".
  - All need a surjective grain (and ≥ 1 party), as `strict_respecting_needs_surjective` shows.
- **N7.** 105.THM7. With one admissible reading, (a) and (b) coincide, so "(c) independent of both"
  never exhibits (c) together with (a)-without-(b). Say so, or add the case.
- **N8.** `core_selects_no_mode` is modus ponens over a hand-picked `CoreLaws`. "Every law of the shared
  core holds in each" (106:23–25) is relative to that list, not to CORE's L1–L6 or its component
  guarantees. Say "the five laws collected in `CoreLaws`".
- **N9.** `cap_power_idle` is tagged [general] and listed as "substantive (small)" (106:171, 235). It is
  immediate: `Creates` already contains `x ∈ N.E t`, so `cap := decide (x ∈ N.E t)` is redundant by
  `simp`.
- **N10.** `cap_ability_reading`'s third conjunct
  (`Bound m NP (wV ⟨decide (false ∈ NP.E 0), …⟩ true) …`) does not mention any `Ability`. "An unable
  holder is bound on the power reading" (106:180–181) is not in the statement (standard (g)).
- **N11.** ValidityConditions.lean:605. The docstring says "derived understanding is private to the
  **promisee**"; it should be the promiser.
- **N12.** 108:162 standing check (b) attributes `m ≠ .cont` to 106.THM1. `coreLaws_hold` holds for
  every mode, with no such hypothesis.
- **N13.** 108:66 cites "99.THM5 (act law sees only the ordering)". That is 99.THM4 `guidesG_rescale`
  (CORE L line 201); 99.THM5 is `role_from_law`.
- **N14.** Misclassifications in 108 and 107.
  - 108:110 "DP (argued, not proved)" contradicts DEF1's "proved".
  - 108:91 "absence vs leaving | UPC" is missing data, not a philosophical choice (IE if added).
  - 107:320 "knowledge | unresolved (argued)" is open mathematics (107.OPEN5).
  - 105:215/217 give two classes to one row without the DP/SV split 108.DEF1 asks for.
- **N15.** REV labels 104.REV1, 105.REV1, 106.REV1 and 107.REV1 (in 81:141, 95:130/133, 99:136,
  100:151, 101:136) do not exist. Notes 104–107 contain no REV paragraphs, while the log's convention
  (94.REV2, 100.REV1, 101.REV1) is a labelled paragraph in the revising note. Also, 81:141 cites
  107.THM6b for "breach is relative to the heir rule"; that is 107.CEX5′.
- **N16.** 107:330 cites "THM8′", which is not a label in the note (it appears only in a Lean
  docstring).
- **N17.** 107.THM8 (107:228–233) omits the hypothesis `hR : ∀ i j, R i j → i ∈ S` (every predecessor
  was present earlier).
- **N18.** `sub_id_eq_stay` / `stay_pInj` are overread.
  - The prose: 107:191–193 ("Its leavers are S \ T and its joiners T \ S"; "join/leave = succession
    inside 'same name'"), CORE P, SYNTHESIS §11.4 and DEPENDENCIES:34.
  - Problem: `stay S T = stay (S ∩ T) (S ∩ T)` (scratch check: `stay {0} univ = stay {0} {0}`). The
    relation does not record who joined or left. `stay_pInj` proves only that domain and codomain are
    S ∩ T, so leavers cannot be told apart from never-members. Join and leave need `Pres`, not R.
  - Repair: say "the succession relation of a join/leave step is the identity on the stayers; joiners
    and leavers are read from `Pres`".
- **N19.** `inheritance_needs_assumption`'s first conjunct `presNew 1 = presNew 1` is a tautology.
  "Same population" is not a statement, because `Pres` is not part of `World`. The membership-duty
  halves of CEX3 and CEX4 are by definition (`MemberDuty` = presence) and should be tagged [by
  construction].
- **N20.** `orphan_bond` (107:147–156). "Ceasing to exist is not an extinguishing event" holds because
  the model has no representation of death. Tag it [by construction] for that clause.
- **N21.** SYNTHESIS §6 rows.
  - "Collective continuity", "both allow two successors (`collective_fission`)": only `Chain` is used
    there, not `SameConst`.
  - The same row's "fixed-set identity fails … for both (`ship_identity`)": `ship_identity` does not
    involve constitution.
  - Row "bond read from fact or assessment": `warranted_bound` is about the actual bond, so it is not a
    point where the two branches agree.
- **N22.** DEPENDENCIES' theorem-by-note table (rows down to `101.THM1–7`, `100.THM0–19`) has no rows for
  104–107, though §6's file table does.
- **N23.** CORE §6:660–661 says "Inheritance by a successor is statable there". 107:307–308 says heir
  rules are not wired into `Bound` and the successor bond "was not formalised". Add "(not
  formalised)".
- **N24.** Decision 3 asked that validity be "not always decidable or observable". Observability is
  treated (`validity_unobservable`); decidability is not mentioned. Note it as open, or drop the word.

---

## Checked and found correct (brief)

**104 (`StrongAgreement`, all 43 theorems read).**
- `refStrong_rescale`, `anchorStrong_rescale`, `anchorStrong_alignment_free`,
  `refStrong_weak_monotone`, `refStrong_strict_not_weakMono` and `anchorStrong_ordinal` (both readings).
- The four `exists_*` links (directions and readings match), `refStrong_bool`,
  `exists_refStrong_bool_iff_jc`, `minStrong_iff_forall`, `minStrong_iff_refStrong_const` (Iff
  correctly stated), `minStrong_of_refStrong` / `refStrong_of_minStrong` / `_calibrated` (≥, ≤, =
  hypotheses as stated), and `minStrong_iff_anchorStrong_common_anchor`.
- `minStrong_common_rescale`; `minStrong_not_perParty_translation` (genuinely "no c′", strict reading).
- `sumStrong_translation` (common factor a > 0, per-party shifts, threshold a·c + Σb),
  `sumStrong_not_perParty_scale`, `sumStrong_not_common_monotone`, `sumStrong_of_minStrong` (n·c, both
  readings), `_nonneg` (c ≥ 0, `Nonempty`), `minStrong_not_sumStrong_neg` and
  `sumStrong_not_minStrong` (S1 and S2 both fail, both readings).
- `alignment_matters` (same `OrdOf`, both alignments strictly monotone), the Padoa corollaries,
  `agreedMin_iff_jc`, `jc_of_agreedMin`, `external_without_agreement` (correctly tagged near by
  construction), `alignment_agreement_scale_free` and `agreed_not_robust`.
- Claim (iv): S2 is invariant under C-SM and not PP-Tr; S3 under CUC-type maps and not C-SM or PP-Aff.
  The invariance classes are incomparable as stated.

**105 (`Readings`, 57 theorems).**
- THM0 lemmas; `saturated_of_inner_eq_push` (no hypothesis); `_iff_` and `respects_iff_` (surjective);
  `respecting_isSome_iff`; `defined_needs_surjective`.
- The verdict-ordering lemmas (hypotheses match the note's list), `respecting_agree_iff_fine` (no
  surjectivity) and `respecting_fine_or_incomparable`. Claim (iii) is correct with `[Nonempty ι]`;
  ARG1 itself concedes the forced "incomparable".
- `readings_coincide_of_respects`, `readings_coincide_iff`, `_of_bijective`, `three_readings_diverge`,
  `reading_not_droppable` (every pair) and `grain_not_droppable` (every reading).
- The DEF3 lemmas, `under_not_all`, `all_two_grains`, `knowsComparableRel_unit`,
  `undetermined_independent` (four combinations as listed in THM7) and `undetermined_by_wills`.
- `Adequate` = ker q ⊆ ker p; `factor_of_adequate` (Nonempty Z); `adequate_id_iff_injective` (Iff.rfl,
  correctly tagged); `adequate_preserves_concord`; `manufacture_requires_merge` /
  `_merges_required`; `adequate_iff_no_false_agree` (two-party ⇐, as stated); CEX5–6.

**106 (`ValidityConditions`, 42 theorems).**
- `coreLaws_hold`, `modes_realisable`, `modes_differ` and `wV_bound`.
- `ugs_realise` / `ugs_rest_fixed` (K varies, as it must; L, M, h, out, cap and free fixed) and the
  lying borrower.
- `warranted_bound`, `assessment_errs`, `fact_vs_knowledge` (all eight conjuncts), `validity_unobservable`,
  `assess_variant_cellwise` (ext only, as stated) and `assess_variant_diverges`.
- `boundV_ofMode`, `maintains_faithful_intends`, `wIM_boundV` (all 16 variants),
  `intent_without_resolve`, `resolve_without_intent` (same K, different bond) and
  `lapse_intent_vs_resolve`.
- `undK_cell`, `undK_introspect`, `und_private` (L, K, M, h and out equal; bond differs) and `gen_free`.
- Claim (vi): the preferred model is nowhere presented as a mathematical necessity. CORE:362–365,
  SYNTHESIS §6/§11.3 and 108:77–78 all say it is not forced.

**107 (`Membership`, 37 theorems).**
- `jcon_univ_iff`, `jcon_iff_subtype`, `jcon_iff_fill`, `jcon_relabel` and `jcon_anti`.
- `join_ends_leave_creates` (wills constant), `covenant_endures_pop` (specific witness x, as the note
  says) and `end_needs_narrowing_or_joining`.
- The absence Padoa pair; `orphan_bond` (m ≠ cont, ¬rv, no promisee act, no realisation: matches 107:147–151).
- `departure_two_ways` (claim via `claim_iff_bound`), `no_inheritance_without_act` (clean start, same φ)
  and `pInj_iff`.
- `heir_unique`, `split_iff_rule_choice` (correct for total rules), `breachH_permGraph`,
  `breachH_recovers_81`, `split_rules`, `breach_needs_rule` and `merge_conflict`.
- `covenant_step_succ` / `_permGraph`, `ship_identity`, `continuity_criteria_differ`,
  `collective_fission`, `bond_role_invariant` and `role_change`.
- The "axiom-free" claims for `covenant_step_succ`, `jcon_anti`, `stay_pInj` and `bond_role_invariant`
  are verified with `#print axioms`.

**Counts and cross-references.**
- 68 modules and 1379 theorems: the axiom script's regex gives 1379.
- CORE §4.1: nineteen rows; the kind tallies (12 + 2 + 1 + 1 + 3) and the five conditional data are
  arithmetically consistent.
- SYNTHESIS §6 has exactly 22 rows (four new).
- DEPENDENCIES ranges for 104, 106 and 107 exist; 105's does not (N5).
- The REV markers' content matches 104–106 except B9; the labels do not exist (N15).

**Fidelity carried out.**
- Decision 1: all points.
- Decision 2: all points (legitimacy relative to a stated purpose; coarsening not illegitimate as such).
- Decision 3: preference, the U/G/S distinctions, fact vs assessment, and intention vs resolve.
- Decision 4: no automatic transfer or duplication; join and leave kept apart from split and merge;
  split and merge as an extension.
