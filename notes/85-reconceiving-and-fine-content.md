# 85 — Coming to see a new possibility; contents finer than possibilities (63.OPEN1, 25.OPEN3)

*Stage 85. Date: 2026-12-10. Two foundational items from the census (79). Both concern the
**material** of the theory. P1a fixes the space of possibilities, and P5 makes content a set of
possibilities. Work by an independent research agent; I scrutinised it before admitting it. Lean:
`Reconceive.lean` (layer 2, Mathlib only).*

## Plain-language summary

**1. Coming to see a possibility one had not considered (63.OPEN1).**
- **The setup.** Ann trusts Ben. She has thought of two kinds of person: reliable, or simply
  unreliable. Ben has always performed, so she expects him to perform tomorrow. Then it occurs to her
  that Ben might be **strategic**: someone who performs until it matters and then stops. Nothing new
  has happened, but her expectation changes. The record and her ranking of kinds are both unchanged.
- **Is this ordinary learning?**
  - **Sometimes, yes.** Suppose new kinds come to mind only when everything she had considered has
    been ruled out, and in a fixed order. Then it **is** learning with a finer plausibility ranking,
    one in which "not yet thought of" sits below everything considered but can still be revived by
    evidence (85.THM2). This is unlike "ruled out for good", which evidence never revives.
  - **In general, no.** If a new kind comes to mind while the old belief still fits the evidence, no
    fixed ranking of a fixed space produces the agent's beliefs (85.THM3). It is also impossible when
    the order of preference reverses between two situations.
  - So reconceiving needs **no new kind of material**: it is still a set of points. It does need a
    **new law of change**: awareness growing, which is not conditioning (85.CEX1–2). Being unaware of
    something and having ruled it out look identical at a moment, and come apart over time.
- **Earlier results.** *[REV 91.REV12: only 63.THM1 checked (THM4); 60 and 70 argued.]* They survive when read relative to what the agent is aware of. The exception
  is "expectation changes only if knowledge does" (60), which holds only if awareness itself changes
  only with observation.

**2. Contents finer than possibilities (25.OPEN3).**
- **Agreement on what to do never needs finer content.** *[REV 91.REV12: given wills as sets of
  points (A7); willing under a description is not excluded.]* Overlap of wills depends only on which
  possibilities are acceptable (85.THM5).
- **Agreement *that* something is so sometimes does.** Ann and Ben may both believe every truth of
  arithmetic, yet Ben accepts a proof under one description and not under another. Their beliefs as
  sets of possibilities are the same, but "do they agree that d₁?" gets different answers (85.CEX3).
  So the senses of agreement that involve knowledge (J4, M2 on necessary matters) need finer content.
- **The cheap fixes fail.**
  - "Add an impossible world for each party" works by building the space out of the attitudes, which
    is 82.CEX3's trivialisation (85.CEX4).
  - "Every description is its own point" collapses content into syntax (85.THM6).
- **The honest minimal addition** is a layer of descriptions, mapped into possible and impossible
  points by a **fixed** weak logic. This is a new parameter, not definable from P5, and it lives in
  an optional layer. Which logic to choose is a philosophical choice. It is recorded here and not
  made, since nothing in the core needs it.

---

**85.DEF1.**
- `BelA A r F θ`: θ is aware, fits, and is r-minimal among aware fitting kinds. With A = univ this is
  63's `Believed`.
- `BelK κ F θ`: a Spohn-style rank κ : Θ → ℕ ∪ {⊤}.
- A reconceiving agent's beliefs b(record, n) are **learning** iff b = BelA A r (Fits rec n) for some
  fixed (A, r).
- Hyperintensional layer: descriptions D, intension `int : D → Set Ω`, and a free acceptance
  relation `acc`.

**85.THM1 (`filter_eq_top`, `believed_persists`, `fits_antitone`) [general; first immediate].**
✓L
- An awareness filter is rank ⊤ on unaware kinds.
- Under fixed (A, r), a believed kind stays believed while it fits.

**85.THM2 (`surprise_driven_is_lex`) [general].** ✓L
- *Hypotheses:* kinds enter awareness in a fixed queue (stage), and awareness grows only when every
  aware kind is refuted.
- *Conclusion:* filtered belief equals unfiltered belief under the lexicographic rank (stage, r).
- *Reading:* "unaware" means rank ≥ ω (revivable); "excluded" means ⊤.

**85.THM3 (`unsurprised_switch_not_learning`, `reversal_not_learning`) [general].** ✓L
- Dropping a still-fitting believed kind is learning under no fixed (A, r).
- Neither is a reversal between menus that both contain the two kinds, in any preorder. This is the
  revealed-preference obstruction (Arrow 1959, REF?).

**85.CEX1 (`unsurprised_model`) [model].** ✓L
- *Kinds:* perfect, unreliable, strategic. The record is "always performed".
- *Unaware of strategic:* the agent expects performance in round 2. *Aware:* it does not.
- The record and ranks are the same in both, and "unreliable" is refuted throughout (not vacuous).

**85.CEX2 (`aware_vs_excluded`) [model; by construction].** Same effective rank. The unaware agent
later believes X; the excluding agent never does. ✓L So awareness is not definable from effective
plausibility, except via an ordinal rank in THM2's case.

**85.THM4 (`restore_needs_aware_fallible`) [general].** 63.THM1 survives: restoration needs an
**aware** fallible kind. ✓L

**85.THM5 (`agrThat_intensional`, `overlap_intensional`) [general; immediate].** ✓L
- Agreement-that cannot separate intensionally equal descriptions.
- Overlap of wills depends only on intensions.

**85.CEX3 (`hyper_padoa`) [model; by construction].** One world, two descriptions of the tautology:
the same intensions and belief sets, but different acceptance verdicts on d₁. ✓L

**85.CEX4 (`impossible_points_trivial`) [general; by construction].** Any sound acceptance relation
becomes plain inclusion after adding one impossible point per party, which builds the space from the
attitudes (82.CEX3). ✓L

**85.THM6 (`syntactic_points`) [immediate].** With all valuations as points, distinct descriptions
have incomparable contents. Content becomes syntax. ✓L

**85.PHIL1 (verdict on 63.OPEN1).**
- **No new static primitive.** The material is a set of points, and awareness is a subset of it.
- **One new update law.** Awareness growth is derivable from conditioning only when it is
  surprise-driven and follows a fixed queue (THM2).
- This is 25.THM3's pattern again: one material, different laws.
- The **space** need not be fixed in advance (all prediction functions exist). The **plausibility
  order** cannot always be fixed in advance.

**85.PHIL2 (verdict on 25.OPEN3).**
- P5 suffices for agreement of wills and for agreement-that on contingent matters.
- Knowledge-involving agreement on necessary matters needs a description layer (D, ext, logic), which
  is optional.
- The two questions may share one layer. Fagin–Halpern awareness is itself syntactic (SEP "Epistemic
  Logic", REF✓ as secondary; the original is dated 1987). But the semantic set A suffices for
  reconceiving possibilities.

**85.ARG1 (status in DEPENDENCIES).**
- P1a: the space of possibilities is fixed **per model**. Awareness growth is a law over it, not a
  new primitive.
- P5: unchanged for the core. A description layer is an optional extension, needed only for
  agreement-that on necessary matters.

*Standing check.*
- **By construction:** CEX1–4, because awareness and acceptance are free parameters.
- **Derived content:** THM2, THM3 and THM5.
- **Argued, not formalised:**
  - that richer kind spaces don't escape THM3 (shown for prediction-preserving refinements;
    conceded for awareness signals correlated with kinds, which trivialise as CEX4 does);
  - the effects on 60.THM7 and 70.THM6;
  - whether J4 and M2 actually fail in an existing repo model.
- **References:**
  - REF✓: SEP "Impossible Worlds" (2023); Karni–Vierø, AER 103(7), 2013 (bibliographic details and
    abstract only).
  - REF?: Heifetz–Meier–Schipper, Berto–Jago, Rantala and Spohn originals.

**85.OPEN1.** Is there a reconceiving law that is neither surprise-driven nor arbitrary, prompted by
the specific surprise, and that has a representation?

**85.OPEN2.** Which weak logic for the description layer? This is a philosophical choice, deferred
until some result needs it.
