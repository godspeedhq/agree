# 106 — Validity, sincerity and the preferred model of promising

*Stage 106. Date: 2026-12-12. This stage carries out the user's decisions on 101.Q1–Q4:*
- *adopt ext (an otherwise valid promise binds without sincere intent) as the preferred normative
  model, keeping sinc and cont as identified alternatives, and record that the preference is not
  forced by the mathematics;*
- *distinguish understanding, genuineness and sincerity;*
- *distinguish the actual satisfaction of validity conditions from anyone's knowledge or assessment
  of it;*
- *in sincerity-requiring models, distinguish sincerity of present intention from sincerity of the
  resolve to keep it;*
- *test whether capacity, freedom from coercion, understanding and genuineness can be derived from
  existing structure, without forcing them into one structure.*

*Lean: `ValidityConditions.lean` (imports `AttitudeBond`, `Knowledge`, `Freedoms`). Forgiveness is
not entered. Work by an independent research agent; scrutinised at integration (classification
adjusted where marked) and in the stage-108 audit.*

## Plain-language summary

Take one running example. Ade promises Bola to repay a loan.

**The preferred model is a choice, not a theorem (106.THM1).** Every law of the shared core holds in
each of ext, sinc and cont *[REV 109.REV13: "every law of the shared core" means the five laws collected in `CoreLaws`, not CORE's L1–L6]*, and each is a consistent model in which some promises bind and some do
not. So no core theorem picks ext. The three really are different: if Ade promises with no
intention to repay, ext binds him and sinc and cont do not; if Ade's intention lapses later, sinc
keeps the bond and cont drops it. Preferring ext is a normative decision, recorded as such.

**Understanding, genuineness and sincerity are three different things (106.THM2).**
- *Understanding*: Ade knows what he is committing to (say, repayment in pounds).
- *Genuineness*: Ade's act is a real promise, not a line in a play or a quotation.
- *Sincerity*: Ade intends to repay.

All eight combinations occur. The case the user asked about is the **lying borrower**: Ade
understands, genuinely promises, and has no intention of repaying. Under ext he is bound; under
sinc and cont he is not (106.CEX1).

**Whether the promise was valid is one thing; whether Bola knows it is another (106.THM3).**
Suppose someone out of Bola's sight threatened Ade. Then:
- the bond follows the facts, so if there was no threat Ade is bound, whatever Bola can see;
- Bola's *warranted reliance* (knowing that Ade is bound) can fail even when Ade is bound;
- any judgement Bola can form from what she sees is wrong in one of the two cases: trusting, she is
  wrong when there was a threat; sceptical, she is wrong when there was none.

Validity can even be invisible to everyone. Suppose Ade signs for a company whose board, at a
meeting none of them knows of, has withdrawn his authority. No party can tell; the bond is still
settled by the facts. Making the bond depend on Bola's assessment is possible as a named variant
(not adopted). It makes the bond follow Bola's view and come apart from the facts.

**Present intention and resolve are different sincerities (106.THM4).** If sincerity is required,
it can attach to:
- Ade's present intention to repay (a will about his own will, second order); or
- his resolve to keep that intention (third order).

Each can be present without the other. Resolve without present intention is coherent, but only if
Ade's will is in conflict with itself: he resolves to be someone who intends to repay, but right
now does not. The two also lapse independently: if Ade's intention fades but the resolve stays,
the bond lapses under one lapse rule and not the other.

**Which validity conditions come from existing structure (106.THM5).**
- **Capacity as power** duplicates the self-binding rule E exactly: reading it that way changes
  nothing. **Capacity as ability** (Ade can actually bring about repayment) is a real further
  condition, but it needs a small new structure (options and their results). *[REV 109.REV4: not so. Ability is B's choice structure in another form: a real cell of the promiser's partition guaranteeing the content, given the map from histories to outcomes (`canSee_abilityOf`, `ability_representable_iff`, 109). Capacity as ability is derived from B.]* *[REV 110.REV1: overstated: it is expressible in B **given** an outcome map from histories to contents and a B moment for the act, neither in CORE; IE (the map) + DP over it.]*
- **Freedom from coercion** is not fixed by the five freedoms of 34. The gunman's victim has every
  freedom; he could refuse. Coercion needs two further data *[REV 109.REV3: three Boolean data in `CoGround`: `refuseOk0`, `refuseOk1`, `byOther`; and "not fixed by the five freedoms" holds by construction, since `Coerced` does not read 34's data]*: what would have been acceptable
  without the other's intervention, and whether the change was caused by another. A needy borrower
  facing no loan, a flood, and an idle threat are each one datum short of coercion *[REV 109.REV3: the needy borrower fails two conditions (`byOther`, `refuseOk0`)]*.
- **Understanding** derives cleanly from knowledge (27) *[REV 109.REV2: overstated. Understanding **can be read** as knowledge of the content; the model sets the `und` field to that reading by construction (`und_derived`). Adopting the reading is an unresolved choice (106.OPEN1)]*: Ade knows which content his act commits
  him to. Two surprises follow. Ade always knows whether he understands (an artefact of the
  partition model). And Bola may not know it: so even under ext the bond depends on something
  private to Ade, namely his information, though not his intention.
- **Genuineness** does not derive from anything in the model. It is independent of every
  attitude. Even if it were read as "intent to undertake" (a will about the act), that would still
  differ from sincerity (a will about the outcome).

---

## Results

**106.DEF1.**
- `CoreLaws m`: correlativity of claim and bond; acquisition needs a valid undertaking by a holder;
  a validity defect blocks creation; an extinguishing event without new creation ends the bond;
  from a clean start every bond traces to an earlier valid undertaking.
- `ValidSet`, `BoundSet`: the states at which the act is valid, and at which the bond holds.
- `Warranted π`: the party with information π knows the bond (27.DEF1).
- An *assessment* is any verdict `a : C → Prop` read through the assessor's information.
- `BoundAssess` (named variant, not adopted): the bond computed from an assessed validity record.
- `SVar` (sincerity variant): which attitudes the act needs (`reqI` intention, `reqM` resolve) and
  on whose lapse the bond lapses (`lapI`, `lapM`). `BoundV` is the bond under a variant.
- `Ability`, `CanSee`: available options, each with the outcomes it leaves open; able to see to φ.
- `CoGround`, `Coerced`: 34's freedom data plus `refuseOk0` (refusing acceptable absent
  intervention), `refuseOk1` (refusing acceptable now), `byOther` (the change is due to another).
- `UndK π c`: the promiser knows which content `c` its act commits it to.
- `WillsAct`: the promiser's will about its own act allows only the act performed.

**106.THM1 (`coreLaws_hold`, `core_selects_no_mode`, `modes_realisable`, `modes_differ`)
[general; repackaging; models].** ✓L
- The core laws hold in every mode. *Immediate repackaging* of 101's mode-general results.
- Hence whatever follows from them holds of every mode. *Immediate.*
- Each mode is realised: a valid sincere promise binds; a history with no act binds no one.
- The modes are pairwise distinct: an insincere promise separates ext from sinc and cont; a private
  lapse separates sinc from cont (101's witnesses).

**106.PHIL1.** The preference for ext is a normative choice. The mathematics fixes its exact cost
(101's trajectory table) and its exact gain (attitude-invariance, 101.THM2), but no core law selects
it. sinc and cont stay as identified alternatives; `sinc_eq_ext_fold` still shows sinc is ext with
sincerity counted as one more validity condition.

**106.THM2 (`ugs_realise`, `ugs_rest_fixed`) [model; independence by construction].** ✓L All eight
combinations of understanding, genuineness and sincerity occur. Capacity, freedom, the act, every
first- and third-order will and the outcomes are fixed. The bond is `u ∧ g` under ext and
`u ∧ g ∧ s` under sinc and cont. None of the combinations is incoherent: one can intend to repay
without understanding the terms, and one can understand and genuinely promise while intending
nothing.

**106.CEX1 (`genuine_understood_insincere`) [model].** ✓L The lying borrower: understood, genuine,
no intention; bound under ext, not under sinc or cont.

**106.THM3a (`warranted_bound`) [immediate; factivity].** ✓L Warranted reliance implies the bond.
The converse fails (THM3c).

**106.THM3b (`assessment_errs`) [general, small].** ✓L If the assessor cannot tell apart a state where
the act is valid from one where it is not, every assessment it can make is wrong at one of them.

**106.THM3c (`fact_vs_knowledge`) [model].** ✓L Coercion out of the promisee's sight. At the valid
state:
- the promiser is bound;
- the promisee neither knows the act valid nor has warranted reliance;
- the promiser (full information) knows both.

The credulous assessment is wrong at the coerced state (assessed valid; not valid; no bond).

**106.THM3d (`validity_unobservable`) [general over partition families].** ✓L A capacity defect that
no party's partition separates: the validity predicate is measurable for no party, no party knows
it or its negation, and the bond is still fixed state by state.

**106.THM3e (`assess_variant_cellwise`) [general].** ✓L Under the assessment variant with ext, the
bond is constant on the promisee's information cells (given the act and outcome records are).

**106.CEX2 (`assess_variant_diverges`) [model].** ✓L With a credulous assessment, the coerced act
binds under the variant and not in fact.

**106.PHIL2.** The bond depends on actual validity; warranted reliance depends on knowledge. They
are different notions and both are needed. The record `vd` in 101 was already a record of fact;
this stage makes that reading explicit and names the alternative.

**106.THM4a (`boundV_ofMode`) [general].** ✓L The sincerity variants extend 101's modes
conservatively: ext, sinc and cont are the variants (no requirement), (intention required) and
(intention required, lapse with intention).

**106.THM4b (`maintains_faithful_intends`) [immediate].** ✓L A resolve one is faithful to (the
actual second-order will lies in the third-order will) yields the present intention.

**106.THM4c (`wIM_boundV`) [model, general over all 16 variants].** ✓L On a family with intention
and resolve given separately at the act and one step later, the bond is exactly: each required
attitude present at the act, and each lapse-relevant attitude present later.

**106.CEX3 (`intent_without_resolve`) [model].** ✓L Intention without resolve: bound under the
intention variant (= sinc), not under the resolve variant.

**106.CEX4 (`resolve_without_intent`) [model].** ✓L Resolve without intention: coherent, but only
with a conflict between the second and third levels (THM4b). Bound under the resolve variant, not
under sinc. Two worlds with the same second-order will at every time differ in bond under the
resolve variant: resolve sincerity is a further private fact, beyond sinc's.

**106.CEX5 (`lapse_intent_vs_resolve`) [model].** ✓L
- Intention lapses while resolve stays: the bond lapses under cont and persists under the
  resolve-lapse variant.
- Resolve lapses while intention stays: the reverse.

**106.THM5a (`cap_power_idle`) [general]** *[REV 109.REV12: [immediate]: `Creates` already contains `x ∈ N.E t`]*. ✓L Reading capacity at a promise as holding the
self-binding power (`x ∈ E t`) creates exactly the same bonds as setting capacity true. This
confirms 101's doubt: capacity so read duplicates E. It covers promising only; release and
revocation would need their own power.

**106.THM5b (`cap_ability_bound`, `cap_ability_reading`) [model; matching by construction].** ✓L
With capacity read as ability:
- the bond follows ability exactly ("bound only if able at the act");
- the reading is non-trivial;
- it differs from the power reading: an unable holder is bound on the power reading and not on
  the ability reading. *[REV 109.REV13: the Lean conjunct for the power reading does not mention an `Ability`; the combined claim is now `cap_power_vs_ability` (109).]*

**106.THM5c (`free_reading`, `coercion_not_from_freedoms`) [model, for every freedom model]** *[REV 109.REV3: [by construction]: `Coerced` never reads the freedom data, so the result shows coercion is a free field relative to 34's data; that it cannot be derived from them is argued. "No single further datum decides it" is trivial for a conjunction of three Booleans.]*. ✓L
- With 34's freedom data fixed, coercion varies, and so does the bond.
- No single further datum decides it. "Refusing is unacceptable" holds for the borrower and the
  flood, who are not coerced. "Another intervened" holds for the idle threat, also not coercion.
  The baseline alone does not decide either (flood).

**106.CEX6 (`coerced_with_all_freedoms`) [model]** *[REV 109.REV3: [by construction]; the all-true freedom model is a toy, not a model of the gunman case]*. ✓L A coerced promise with all five freedoms of 34.

**106.THM5d (`undK_cell`, `undK_introspect`) [general].** ✓L Understanding derived from knowledge *[REV 110.REV4: read "understanding read as knowledge"]* is
constant on the promiser's cells. The promiser always knows whether it understands. This is an
artefact of the partition (S5) model; a non-introspective model would lose it.

**106.THM5e (`undK_read`, `und_derived`) [model; matching by construction]** *[REV 109.REV2: a definable reading, not a derivation]*. ✓L In the loan example
(currency unknown unless the document was read), the derived understanding *[REV 110.REV4: the reading]* sits in the `und` field.
It is non-trivial, and the bond follows it in every mode.

**106.THM5f (`und_private`) [model].** ✓L Two states the promisee cannot tell apart share the act,
every attitude and the outcomes, yet differ in bond under ext. The promisee has no warranted
reliance even when the promiser is bound. The promiser knows whether it understood. This answers
101.Q2 conditionally: **if understanding is read as the promiser's knowledge, ext inherits a privacy
like sinc's**, about the promiser's information rather than its intention. An objective reading
(what a reasonable party would take the terms to be) would keep ext public.

**106.THM5g (`gen_free`) [general; by construction].** ✓L Flipping genuineness leaves every will of
every agent at every time, the act, the outcomes and the other three fields unchanged, and blocks
creation. Genuineness is independent of every attitude in the model.

**106.THM5h (`actWill_vs_sincerity`) [model; by construction].** ✓L Even read as intent to undertake
(a will about the act), genuineness is independent of sincerity: all four combinations occur.

**106.ARG1 (genuineness does not reduce to intent to undertake).**
- An actor on stage wills the very words of a promise; a will about the *utterance* is not enough.
- A will about the *undertaking* presupposes that the act is classified as a promise, which is what
  genuineness was to settle. The reduction is circular unless the record separates utterances from
  undertakings.
- Context (stage, quotation, example in a lecture) seems to settle genuineness without any attitude.

So genuineness stays free data. Read objectively it is public; read as intent to undertake it is
private.

---

## Standing check

- **Immediate or by construction:**
  - `core_selects_no_mode`, `warranted_bound`, `maintains_faithful_intends`;
  - `coreLaws_hold` (a repackaging);
  - `ugs_realise`, `gen_free` and `actWill_vs_sincerity`: the fields are free data, so independence
    is by construction;
  - the matching halves of `cap_ability_bound`, `free_reading` and `und_derived`.
  In each, the claimed distinction appears in the statement: different fields or attitudes with
  different bond verdicts.
- **Substantive (small):** `cap_power_idle` *[REV 109.REV12: immediate]*, `assessment_errs`, `validity_unobservable`,
  `assess_variant_cellwise` (uses 101's attitude-invariance), `boundV_ofMode`, `wIM_boundV`,
  `undK_cell`, `und_private`.
- **(f) "every criterion holds" checks:**
  - CEX1: und and gen hold and could fail (THM2 varies them).
  - CEX6: each of the five freedoms could fail (34.THM1 varies each).
  - THM5f: the act, the attitudes and the outcomes are shown equal, and the bond differs.
- **Full hypotheses:** THM3d assumes only that no party's partition separates the two states; THM3e
  assumes equal act and outcome records on the cell; THM5a holds for every mode, norm, world and
  time.
- **Doubts:**
  - all models are over Bool, with one act;
  - `Ability` and `CoGround` are new minimal structures, not reused ones; *[REV 109.REV4: `Ability` is B's choice structure in another form; `CoGround`'s fields are computed from B and W except the baseline, which stays free (`coerced_toCoGround`, `baseline_free`, 109)]*
  - the coercion baseline is a counterfactual, taken as data;
  - understanding inherits S5 introspection;
  - THM4 covers only lapse at one later time.

## Classification

| result | class |
|---|---|
| THM1: the core is neutral among modes; ext preferred | derived mathematical property (neutrality); unresolved philosophical choice, settled by the user's normative decision (ext) |
| sinc, cont kept | supported model variation |
| THM2 / CEX1: understanding, genuineness, sincerity independent | derived mathematical property (by construction) |
| THM3: actual validity vs knowledge and assessment; warranted reliance | derived mathematical property: the validity record was already fact, not view; THM3 makes this explicit without changing a definition. *[Adjusted on review: the draft said "necessary foundational correction", but nothing in the foundation changes.]* |
| `BoundAssess` | supported model variation (named, not adopted) |
| THM4: intention vs resolve sincerity, lapse forms | supported model variation (conservative extension of 101's modes) |
| THM5a: capacity as power duplicates E | derived mathematical property: under the power reading, `cap` is redundant with E; so if `cap` is to do work it must be read otherwise (e.g. ability, THM5b). Nothing in the foundation is false. *[Adjusted on review: the draft said "necessary foundational correction (minor)".]* |
| THM5b: capacity as ability | independent extension (new minimal structure); which reading is right is an unresolved philosophical choice *[REV 109.REV4: capacity as ability is DP from B (109.THM1); which reading of capacity is right remains UPC]* *[REV 110.REV1: IE (outcome map) + DP over it]* |
| THM5c / CEX6: coercion not from 34's freedoms | derived mathematical property (independence); the baseline-and-attribution derivation is an independent extension *[REV 109.REV3/REV4: the independence from 34 is by construction (free field). Against B and W, coercion is DP given a baseline; the baseline is free (`baseline_free`): adding it is IE, choosing it UPC (109.THM2)]* *[REV 110.REV2: overstated: 106's coercion data are definable over B given an outcome map, an acceptable set (a reading of W, not formalised), a refusal cell and a baseline; attribution is then redundant. IE (those data) + DP over them.]* |
| THM5d–f: understanding from knowledge | derived mathematical property; whether to adopt the subjective reading is an unresolved philosophical choice *[REV 109.REV2: the reading itself is by construction; its consequences are DP; its adoption UPC]* |
| THM5g–h, ARG1: genuineness | unresolved philosophical choice; stays free data |

## Open items

- **106.OPEN1.** Objective versus subjective readings of understanding and genuineness. The
  objective reading keeps ext's bond public; the subjective reading makes it partly private
  (THM5f). Which does the user prefer?
- **106.OPEN2.** Should capacity be dropped for promising (it duplicates E as power), or kept as
  ability, or as something else (legal status independent of both)?
- **106.OPEN3.** Coercion needs a counterfactual baseline and an attribution to another agent.
  Neither exists in the core. *[REV 109.REV4: attribution exists in B (another agent's choice cells) and is redundant given a baseline; the baseline is the one missing datum (`baseline_free`). Decidability in the computability sense is not addressed; in the sense "settled by some party's information" it is observability (`validity_unobservable`) (109.REV13).]* Should the core gain a counterfactual (intervention) structure, or
  should coercion stay free data?
- **106.OPEN4.** Lapse of resolve over longer stretches, and whether cont with a resolve condition
  can make a bond survive intention lapses that the promiser itself regrets.
- **106.OPEN5.** Release and revocation also carry validity records; their capacity is not E. Not
  investigated.
- **106.OPEN6.** A non-introspective model of understanding (the promiser does not know that it
  misunderstands) would remove THM5d. Not investigated.
