*Consolidation review report (stage 94), written by an independent agent and kept verbatim as evidence. Repairs and responses are in notes/94-consolidation-review.md.*

# AGREE: back to the inspiration. The Father–Son–Spirit passages and what the mathematics kept

*Consolidation report, 2026-12-11. Read-only with respect to the repository: no repo file was modified or
committed. It covers notes 00–93 and the Lean in `lean/Agree/`.*

**Ground rules followed.**
- This is not theology. Nothing here claims that the mathematics proves, supports or refutes a doctrine.
  Where a structure "fits" a text, the fit is one of **shape** only. Where a structure fails to fit,
  that is a limit of the framework. It is not a claim about what the text describes.
- Tags follow the log: **[LING]** marks an observation about wording or grammar, **[PHIL]** an
  interpretation or an observation of fit, and **[MATH]** a result in the log, cited by stage and Lean
  name.
- **REF✓** marks a source that was fetched and read in this session. Anything carried over from the
  log without being re-fetched is marked *(from log, not re-fetched)*.
- The number three is given no significance unless the mathematics forces it (§5.4: it does not).
- Scholarship is cited as nothing more than context, never as authority.

---

## 0. Summary of findings

1. **The textual record fixes three corrections in wording.**
   - The phrase "one will" is the user's own formulation (00 §4). It does not occur in the passages.
     The passages that name a will name **two**, each with a possessive: John 5:30 τὸ θέλημα τὸ ἐμόν /
     τὸ θέλημα τοῦ πέμψαντός με; Luke 22:42 τὸ θέλημά μου / τὸ σόν.
   - "One" in John 10:30 and 17:11, 21–22 is the neuter ἕν with a plural verb. The text does not say
     **what** is one.
   - The only verse that says "three… one" outright (1 John 5:7, "these three are one") is in the
     Textus Receptus (Scrivener 1894) and **absent from Nestle 1904**. The log never relied on it.
2. **The framework separates readings that the motivating vocabulary runs together.** The clearest
   cases:
   - "one will" vs "necessarily coinciding wills" (12.THM2: indistinguishable on possibilities alone;
     distinguishable only by interventions, role restriction or change rules);
   - "common source" vs "one-way derivation" (12.THM3, 80.CEX4). John 10:30 and John 5:19 have the
     shapes of **different** mechanisms, and these produce identical possible profiles;
   - "equal" vs "greater" (03.THM1, 26.THM4);
   - divergence vs departure vs breach vs error (88.CEX3). In 88's vocabulary, Luke 22:42 has the shape
     of divergence without departure, on one of two readings;
   - love as regard for a person's will vs love as aiming at their good (73.CEX4, 86.CEX5, 86.THM5);
   - a fundamental relationship vs an established one (69.THM6, THM8).
3. **What the framework cannot represent, and why:**
   - **Persons.** Parties are indices carrying attitudes. Distinctness reduces to a monadic difference,
     an asymmetric or irreflexive relation, or a bare index (30.THM1). The framework even shows that
     the **number** of agents is description-relative (81.THM5).
   - **Nature or substance.** There is no sort for natures. "Of one substance" can only be modelled as
     the same value of a feature (qualitative sameness) or as a relation to a common object. The
     framework has no structural way to tell sharing a substance from being related to the same thing.
   - **Eternity.** ℤ-time is still a successor series. 69's "no first moment" results need determinism
     and finitely many states, which removes the free choice the framework uses to define agency.
   - **Love.** The framework has love only as a ranking rule. It has nothing for love as a ground of
     giving and showing, love "in" persons, or "God is love".
   - **Indwelling.** The framework has indwelling only as relations between information and wills. It
     has nothing for presence (73.LIM1).
4. **What was lost or flattened:**
   - **The intrinsic leg of "one will".** It survives only statically: in 12.COR2 (common source), in
     22.COR1, and in the optional mechanisms of 80. Every dynamic joint-will construction (88's `Wof`,
     92's `Wsel`) is **formed**: it starts from an overlap at time 0, or enters through a chooser's
     free act. By the user's 00 §4 wording, that is "negotiated", not "intrinsic".
   - **Giving and receiving, and reciprocal purpose (59.PHIL8, 59.PHIL9).** 59 recorded both as missing
     but never opened them as OPEN items. So the closing census (79, 93) never considered them. This is
     the clearest case of a motivating feature dropped by bookkeeping, not by argument.
   - **Conferral of authority.** "Hath given him authority", John 5:22, 27, 17:2, Matt 28:18, is
     delegation. 92 explicitly lacks it (92.OPEN1). Acting "in my name" (John 14:26) was never modelled.
   - **T_S on ℤ-time.** 92 defines T_S as reachability from a starting state with no duties and no
     powers over others. On time without a first moment there is no starting state. So the log's
     formal T_S is not available for the very relationship 69 modelled.
   - **One verb, three structures.** μένω ("abide/dwell") covers indwelling (14:10), continuing
     presence (14:16 TR, 14:17) and abiding in love (15:10). The framework splits these into three
     unrelated structures (73, 81, 58).
   - **What was kept.** The log kept every fork it opened (F-S/F-I, I1–I6, T_S/T_N, the readings of
     "because" and "learned"). The flattening is one of **emphasis and development**, not of logical
     loss. The exception is the two 59 items above, which were lost.

---

## 1. Sources

### 1.1 KJV

- **BibleGateway, version=KJV. REF✓.** Fetched directly (raw HTML) and parsed into verses. The page
  labels the text "King James Version (KJV)… Public Domain" and does not name the edition (1611, 1769
  or another). BibleGateway does **not** render the KJV's italics (supplied words), so supplied words
  are identified below from the Greek, not from the English. Passages fetched:
  - John 1:1–3, 1:18, 3:34–35, 5:16–30, 6:38, 8:28–29, 10:15–18, 10:24–38, 13:16, 14:6–31, 15:9–10,
    15:26–27, 16:5–15, 16:28–32, 17:1–26, 20:17;
  - Matt 3:13–17, 26:39, 28:16–20;
  - Mark 13:32, 14:36, 15:34;
  - Luke 22:20, 22:39–46;
  - 1 Cor 11:3, 15:24–28;
  - Gal 4:4–6; Phil 2:1–11; Heb 1:1–3, 5:5–10;
  - 1 John 4:8–16, 5:6–8;
  - Deut 6:4.
- **Bible Hub, "King James Bible" line on each `biblehub.com/text/...` page. REF✓.** Used as a second
  witness for 43 verses. The text matched BibleGateway word for word, apart from:
  - orthography: John 14:9 "Show" (BibleGateway) vs "Shew" (Bible Hub);
  - punctuation: John 1:18, Heb 1:3;
  - Bible Hub marks the KJV italic in Deut 6:4: "The LORD our God **[is]** one LORD".
- **kingjamesbibleonline.org.** Refused automated access (HTTP 403), as it did in stage 03. It was not
  used.

### 1.2 Greek and Hebrew

- **Bible Hub text pages, `biblehub.com/text/<book>/<ch>-<v>.htm`. REF✓.** Each page prints several
  named editions. I used **Nestle 1904** and **Scrivener's Textus Receptus 1894** (the TR the KJV
  follows), with **Westcott–Hort 1881** where noted. Verses fetched:
  - John 1:18, 5:19, 5:20, 5:22, 5:26, 5:27, 5:30, 10:18, 10:30, 10:38, 14:9, 14:10, 14:11, 14:16,
    14:17, 14:26, 14:28, 14:31, 15:26, 16:13, 16:14, 16:15, 17:3, 17:5, 17:10, 17:11, 17:21, 17:22,
    17:23, 17:24;
  - Luke 22:20, 22:42;
  - Heb 1:3, 5:5, 5:8;
  - Phil 2:2, 2:6, 2:7, 2:8;
  - 1 Cor 15:28; Matt 3:16, 3:17, 28:18, 28:19; Mark 13:32; 1 John 5:7; Deut 6:4.
- **Morphology tags.** The "Text Analysis" block at the top of each Bible Hub page gives parsing tags,
  such as V-FIP-3S. **Its base text is not named, and it is demonstrably not either named edition.** At
  John 16:13 it reads ἐν τῇ ἀληθείᾳ πάσῃ … ἀκούσει, which matches neither Nestle 1904 (εἰς τὴν
  ἀλήθειαν πᾶσαν … ἀκούει) nor Scrivener 1894 (εἰς πᾶσαν τὴν ἀλήθειαν … ἂν ἀκούσῃ). So a parsing tag
  is quoted **only** where the word's form is identical in Nestle 1904 and Scrivener 1894. The tag is
  labelled "Bible Hub analysis (base unnamed)".
- **Deut 6:4 Hebrew.** Bible Hub's Hebrew analysis gives אֶחָֽד tagged "Number-ms" (base unnamed). Stage
  04 parsed it from the Westminster Leningrad Codex *(from log, not re-fetched)*.

### 1.3 The repository

Read in full or in the relevant parts:
- 00, 02 (grep), 03, 04 (first 140 lines and grep), 12, 20 (parts), 22, 23 (summary), 26 (summary and
  THM4), 30.THM1, 53 (summary), 59, 60.REV1, 69, 73, 79 (grep), 80 (summary), 81 (summary), 84, 86,
  88, 89 (summary), 92, 93, GLOSSARY (index);
- Lean theorem names were checked to exist by grep in `lean/Agree/*.lean`.

---

## 2. The textual data

Each passage below gives the KJV (REF✓, BibleGateway, cross-checked against Bible Hub), the Greek
where wording matters (REF✓, edition named), the context, and the edition differences.

### 2.1 John 5:19–30: the Son "can do nothing of himself"; judgement committed

**KJV.**
- 5:19 "The Son can do nothing of himself, but what he seeth the Father do: for what things soever he
  doeth, these also doeth the Son likewise."
- 5:20 "For the Father loveth the Son, and sheweth him all things that himself doeth: and he will shew
  him greater works than these".
- 5:21 "even so the Son quickeneth whom he will."
- 5:22 "the Father judgeth no man, but hath committed all judgment unto the Son".
- 5:23 "That all men should honour the Son, even as they honour the Father."
- 5:26 "as the Father hath life in himself; so hath he given to the Son to have life in himself".
- 5:27 "hath given him authority to execute judgment also, because he is the Son of man."
- 5:30 "I can of mine own self do nothing: as I hear, I judge… because I seek not mine own will, but
  the will of the Father which hath sent me."

**Context.** The passage answers a charge (5:16–18) that he "said also that God was his Father, making
himself equal with God". "Equal" (ἴσον) is in the narrator's account of the opponents' reason. 5:17:
"My Father worketh hitherto, and I work."

**Greek [LING].**
- **5:19.** Both editions read οὐ δύναται ὁ υἱὸς ποιεῖν ἀφ' ἑαυτοῦ οὐδέν … ἃ γὰρ ἂν ἐκεῖνος ποιῇ,
  ταῦτα καὶ ὁ υἱὸς ὁμοίως ποιεῖ. ἀφ' ἑαυτοῦ means "from himself", the phrase of origin (04.LING1).
  ὁμοίως is "likewise". The text says the same works are done "likewise". It does not say the same
  act is done.
- **5:20.** φιλεῖ (not ἀγαπᾷ, cf. 3:35) and δείκνυσιν ("shows"), in both editions.
- **5:22.** τὴν κρίσιν πᾶσαν δέδωκεν (Nestle) / δέδωκε (TR): "has **given** all judgement". The KJV's
  "committed" translates a perfect of δίδωμι, the ordinary verb "give".
- **5:26.** ἔδωκεν… ζωὴν ἔχειν ἐν ἑαυτῷ: "gave… to have life in himself". Both editions have it. The
  word order differs (TR οὕτως ἔδωκε καὶ τῷ υἱῷ).
- **5:27.** ἐξουσίαν ἔδωκεν, "gave **authority**". TR adds καὶ before κρίσιν ("judgment **also**", as
  in the KJV).
- **5:30.** The two editions differ.
  - Nestle 1904: τὸ θέλημα τοῦ πέμψαντός με ("the will of him who sent me").
  - Scrivener 1894: … τοῦ πέμψαντός με **πατρός** ("of the **Father** who sent me").
  - The KJV's explicit "the Father" here **depends on the edition**. In both editions the two will
    terms are possessives of one noun: τὸ θέλημα τὸ ἐμόν vs τὸ θέλημα τοῦ πέμψαντός με.

### 2.2 John 10:30 and its context

**KJV.**
- 10:28–29 "neither shall any man pluck them out of my hand. My Father, which gave them me, is greater
  than all; and no man is able to pluck them out of my Father's hand."
- 10:30 "I and my Father are one."
- 10:33 "thou, being a man, makest thyself God."
- 10:38 "the Father is in me, and I in him."

**Greek [LING].**
- **10:30.** Both editions read ἐγὼ καὶ ὁ πατὴρ ἕν ἐσμεν. Bible Hub analysis (base unnamed) tags ἕν
  Adj-NNS (neuter singular) and ἐσμεν V-PIA-1P (first person plural). The subject is plural ("we
  are") and the predicate is a neuter "one (thing)". The text does not name what is one: will, work,
  holding (10:28–29), or something else.
- **10:38.**
  - Nestle 1904: ἐν ἐμοὶ ὁ πατὴρ κἀγὼ ἐν τῷ πατρί ("in the Father").
  - Scrivener 1894: κἀγὼ ἐν αὐτῷ ("in him", as in the KJV).
- **10:18 (context).** Both editions read ἐξουσίαν ἔχω θεῖναι αὐτήν, καὶ ἐξουσίαν ἔχω πάλιν λαβεῖν
  αὐτήν· ταύτην τὴν ἐντολὴν ἔλαβον παρὰ τοῦ πατρός μου. The first verb differs:
  - Nestle 1904: οὐδεὶς **ἦρεν** (aorist, "no one **took**");
  - Scrivener 1894: οὐδεὶς **αἴρει** (present, "no man **taketh**", as in the KJV).

### 2.3 John 14:9–11, 16–17, 26, 28

**KJV.**
- 14:9 "he that hath seen me hath seen the Father".
- 14:10 "I am in the Father, and the Father in me… the words that I speak unto you I speak not of
  myself: but the Father that dwelleth in me, he doeth the works."
- 14:16–17 "I will pray the Father, and he shall give you another Comforter, that he may abide with
  you for ever; Even the Spirit of truth… he dwelleth with you, and shall be in you."
- 14:20 "I am in my Father, and ye in me, and I in you."
- 14:26 "the Holy Ghost, whom the Father will send in my name, he shall teach you all things, and bring
  all things to your remembrance".
- 14:28 "If ye loved me, ye would rejoice, because I said, I go unto the Father: for my Father is
  greater than I."
- 14:31 "that the world may know that I love the Father; and as the Father gave me commandment, even so
  I do."

**Greek and edition differences [LING].**
- **14:9.** ὁ ἑωρακὼς ἐμὲ ἑώρακε(ν) τὸν πατέρα: two perfects of ὁράω, in both editions.
- **14:10.** ἐγὼ ἐν τῷ πατρὶ καὶ ὁ πατὴρ ἐν ἐμοί ἐστιν is the same in both. The rest differs:
  - Nestle 1904: τὰ ῥήματα ἃ ἐγὼ **λέγω** … ὁ δὲ πατὴρ ἐν ἐμοὶ μένων **ποιεῖ τὰ ἔργα αὐτοῦ** ("does
    **his** works");
  - Scrivener 1894: ἃ ἐγὼ **λαλῶ** … ὁ δὲ πατὴρ **ὁ** ἐν ἐμοὶ μένων, **αὐτὸς ποιεῖ τὰ ἔργα** ("**he**
    doeth the works");
  - in both, "dwelleth" is μένων, the participle of μένω ("abide, remain").
- **14:16.**
  - Nestle 1904: ἵνα **ᾖ** μεθ' ὑμῶν ("that he may **be** with you");
  - Scrivener 1894: ἵνα **μένῃ** ("that he may **abide**", as in the KJV).
  - In both, the Comforter is ἄλλον παράκλητον, "another Comforter".
- **14:17.** παρ' ὑμῖν μένει καὶ ἐν ὑμῖν **ἔσται** ("shall be in you") in Nestle 1904 and Scrivener
  1894. Westcott–Hort 1881 has ἐν ὑμῖν **ἐστίν** ("is in you"). The tense of the Spirit's being "in"
  the disciples depends on the edition.
- **14:26.** ὃ πέμψει ὁ πατὴρ ἐν τῷ ὀνόματί μου ("in my name"), in both. Nestle adds ἐγώ at the end.
- **14:28.**
  - Nestle 1904: ὅτι πορεύομαι πρὸς τὸν Πατέρα, ὅτι ὁ Πατὴρ μείζων μού ἐστιν;
  - Scrivener 1894: ὅτι **εἶπον**, Πορεύομαι … ὅτι ὁ πατήρ **μου** μείζων μού ἐστι.
  - The KJV's "because I said" and "**my** Father" follow the TR.
  - μείζων (comparative of μέγας; Bible Hub analysis, base unnamed: Adj-NMS-C) is the same in both.
- **14:31.** καθὼς ἐνετείλατό μοι ὁ πατήρ, οὕτως ποιῶ: "as the Father commanded me, so I do". Both
  editions have it, apart from οὕτως/οὕτω.

### 2.4 John 15:26; 16:13–15: the Spirit "shall not speak of himself"

**KJV.**
- 15:26 "the Comforter… whom I will send unto you from the Father, even the Spirit of truth, which
  proceedeth from the Father, he shall testify of me".
- 16:7 "if I depart, I will send him unto you."
- 16:13 "he shall not speak of himself; but whatsoever he shall hear, that shall he speak: and he will
  shew you things to come."
- 16:14 "He shall glorify me: for he shall receive of mine, and shall shew it unto you."
- 16:15 "All things that the Father hath are mine: therefore said I, that he shall take of mine, and
  shall shew it unto you."

**Greek and edition differences [LING].**
- **15:26.** Both editions read ὃν ἐγὼ πέμψω ὑμῖν παρὰ τοῦ πατρός … ὃ παρὰ τοῦ πατρὸς ἐκπορεύεται.
  Bible Hub analysis (base unnamed) tags ἐκπορεύεται V-PIM/P-3S: present tense, middle or passive. The
  tense is present. The sending (πέμψω) is future.
- **16:13.**
  - Both editions have οὐ γὰρ λαλήσει ἀφ' ἑαυτοῦ, the same phrase of origin as in 5:19.
  - What he hears differs. Nestle 1904 reads ὅσα **ἀκούει** (present indicative, "whatever he
    **hears**"). Scrivener 1894 reads ὅσα **ἂν ἀκούσῃ** (aorist subjunctive, "whatsoever he **shall**
    hear", as in the KJV).
  - The masculine demonstrative ἐκεῖνος stands in apposition to neuter τὸ πνεῦμα in both. This is
    recorded only. Its significance is disputed, and nothing is drawn from it.
- **16:14.** ἐκ τοῦ ἐμοῦ λήμψεται / λήψεται (future), in both.
- **16:15.**
  - Nestle 1904 and Westcott–Hort 1881: ἐκ τοῦ ἐμοῦ **λαμβάνει** (present, "**takes** of mine").
  - Scrivener 1894: **λήψεται** (future, "**shall** take", as in the KJV).
  - In Nestle, the Spirit's taking is presented as ongoing. In the TR it is a future event.

### 2.5 John 17: "that they may be one, as we are"; "before the world was"

**KJV** (whole chapter fetched). Key verses:
- 17:2 "As thou hast given him power over all flesh";
- 17:4 "I have finished the work which thou gavest me to do";
- 17:5 "glorify thou me with thine own self with the glory which I had with thee before the world was";
- 17:10 "all mine are thine, and thine are mine";
- 17:11 "keep through thine own name those whom thou hast given me, that they may be one, as we are";
- 17:21 "That they all may be one; as thou, Father, art in me, and I in thee, that they also may be one
  in us";
- 17:22 "the glory which thou gavest me I have given them; that they may be one, even as we are one";
- 17:23 "I in them, and thou in me, that they may be made perfect in one… and hast loved them, as thou
  hast loved me";
- 17:24 "for thou lovedst me before the foundation of the world";
- 17:26 "that the love wherewith thou hast loved me may be in them, and I in them."

**Greek and edition differences [LING].**
- **17:5.** πρὸ τοῦ τὸν κόσμον εἶναι παρὰ σοί, "before the world's being, with you", identical in both.
  εἶχον is an imperfect ("I was having"; Bible Hub analysis, base unnamed: V-IIA-1S).
- **17:10.** τὰ ἐμὰ πάντα σά ἐστιν καὶ τὰ σὰ ἐμά, in both.
- **17:11.**
  - Nestle 1904: τήρησον αὐτοὺς ἐν τῷ ὀνόματί σου **ᾧ** δέδωκάς μοι ("keep them in your name **which**
    you have given me": **the name** is what is given).
  - Scrivener 1894: … **οὓς** δέδωκάς μοι ("**those whom** thou hast given me", as in the KJV).
  - Both editions: ἵνα ὦσιν ἓν καθὼς ἡμεῖς.
- **17:21.**
  - Nestle 1904: ἵνα καὶ αὐτοὶ ἐν ἡμῖν ὦσιν ("may be in us").
  - Scrivener 1894: ἐν ἡμῖν **ἓν** ὦσιν ("may be **one** in us", as in the KJV).
  - In 17:21 the KJV's "art" is supplied. There is no verb in καθὼς σύ, πάτερ, ἐν ἐμοί.
- **17:22.**
  - Nestle 1904: καθὼς ἡμεῖς ἕν (no verb).
  - Scrivener 1894: καθὼς ἡμεῖς ἕν **ἐσμεν**.
- **17:23.** ἵνα ὦσιν τετελειωμένοι εἰς ἕν, a perfect passive participle ("having been made complete,
  into one"), in both.
- **17:24.**
  - Nestle 1904: **ὃ** δέδωκάς μοι (neuter singular, "**that which** you have given me").
  - Scrivener 1894: **οὓς** ("they… whom").
  - Both: ἠγάπησάς με πρὸ καταβολῆς κόσμου.

**Context.** John 17 is a prayer. The unity of the disciples is **asked for**: it is introduced by
ἵνα, "that", and described with a perfect passive, "made complete into one". It is compared (καθώς)
with the unity of Father and Son, which is stated in the present ("as we are"). The same neuter ἕν is
used for both.

### 2.6 Luke 22:42 (and its parallels): "not my will, but thine"

**KJV.**
- Luke 22:42: "Father, if thou be willing, remove this cup from me: nevertheless not my will, but
  thine, be done." Context, 22:43–44: an angel strengthening him; "being in an agony he prayed more
  earnestly".
- Mark 14:36: "Abba, Father, all things are possible unto thee; take away this cup from me:
  nevertheless not what I will, but what thou wilt."
- Matt 26:39: "O my Father, if it be possible, let this cup pass from me: nevertheless not as I will,
  but as thou wilt."

**Greek [LING].** Luke 22:42:
- Nestle 1904: εἰ **βούλει** παρένεγκε τοῦτο τὸ ποτήριον ἀπ' ἐμοῦ· πλὴν μὴ τὸ **θέλημά μου** ἀλλὰ τὸ
  σὸν **γινέσθω** (present imperative).
- Scrivener 1894: … τὸ ποτήριον τοῦτο … **γενέσθω** (aorist imperative).
- "If thou be willing" uses βούλομαι. "My will" and "thine" use θέλημα: one noun, two possessors.
- The request is itself **conditioned** on the Father's βούλησις.

**Context.** Luke 22:20, the same chapter: "This cup is the new testament (ἡ καινὴ **διαθήκη**) in
my blood, which is shed for you." Both editions have it. It is the only διαθήκη ("covenant/testament")
in the passages fetched. It is said by the Son to the disciples, not of the Father and the Son.

### 2.7 Hebrews 5:8 (and 5:5)

**KJV.**
- 5:5 "Christ glorified not himself to be made an high priest; but he that said unto him, Thou art my
  Son, to day have I begotten thee."
- 5:7 "with strong crying and tears… and was heard in that he feared".
- 5:8 "Though he were a Son, yet learned he obedience by the things which he suffered".
- 5:9 "And being made perfect…".

**Greek [LING].**
- **5:8.** καίπερ ὢν υἱός, ἔμαθεν ἀφ' ὧν ἔπαθεν (Nestle) / ἔπαθε (TR) τὴν ὑπακοήν. Bible Hub analysis
  (base unnamed) tags ἔμαθεν V-AIA-3S (aorist active).
- **5:5.** ἐγὼ **σήμερον** γεγέννηκά σε ("today I have begotten you", quoting Ps 2:7), in both. A
  **dated** begetting-word is applied to the Son. This is listed under challenges (§2.12).

### 2.8 Philippians 2:5–8 (with 2:1–4)

**KJV.**
- 2:2 "that ye be likeminded, having the same love, being of one accord, of one mind."
- 2:5–8 "Let this mind be in you, which was also in Christ Jesus: Who, being in the form of God,
  thought it not robbery to be equal with God: But made himself of no reputation, and took upon him
  the form of a servant, and was made in the likeness of men: And being found in fashion as a man, he
  humbled himself, and became obedient unto death, even the death of the cross."
- 2:9 "Wherefore God also hath highly exalted him".

**Greek [LING].**
- **2:6.** ἐν μορφῇ Θεοῦ ὑπάρχων οὐχ ἁρπαγμὸν ἡγήσατο τὸ εἶναι ἴσα Θεῷ, in both. ἴσα is a neuter
  plural adjective. ἁρπαγμός is contested in sense (04.LING7).
- **2:7.** ἑαυτὸν ἐκένωσεν: reflexive and active ("emptied **himself**"). μορφὴν δούλου λαβών.
- **2:8.** ἐταπείνωσεν ἑαυτὸν γενόμενος ὑπήκοος μέχρι θανάτου.
- **Verse division differs by edition.** Nestle 1904 puts καὶ σχήματι εὑρεθεὶς ὡς ἄνθρωπος at the end of
  2:7. Scrivener 1894 opens 2:8 with it, as the KJV does.
- **2:2.** ἵνα **τὸ αὐτὸ** φρονῆτε … σύμψυχοι (TR) / σύνψυχοι (Nestle), **τὸ ἓν** φρονοῦντες. "Think
  **the same thing**… thinking **the one thing**." Both "same" and "one" appear, of people.

**Context.** The hymn of 2:6–11 is introduced as a pattern for people ("Let this mind be in you").
2:1–4 is an exhortation to human **agreement**. So the passage's own setting is the log's topic,
agreement among distinct persons. Per 08's scope policy, passages about people are illustrations only.

### 2.9 1 Corinthians 15:28 (with 15:24–27)

**KJV.**
- 15:24 "when he shall have delivered up the kingdom to God, even the Father".
- 15:27 "it is manifest that he is excepted, which did put all things under him."
- 15:28 "then shall the Son also himself be subject unto him that put all things under him, that God
  may be all in all."

**Greek [LING].**
- τότε καὶ αὐτὸς ὁ υἱὸς ὑποταγήσεται τῷ ὑποτάξαντι αὐτῷ τὰ πάντα, in both.
- Bible Hub analysis (base unnamed) tags ὑποταγήσεται V-FIP-3S: future, **passive** in form. Whether it
  has a middle sense ("shall subject himself") is a matter of interpretation (04.LING8).
- The final phrase differs: Nestle 1904 πάντα ἐν πᾶσιν; Scrivener 1894 **τὰ** πάντα ἐν πᾶσιν.
- The subjection is dated: τότε ("then"), after "all things shall be subdued".

### 2.10 Matthew 3:16–17

**KJV.** "the heavens were opened unto him, and he saw the Spirit of God descending like a dove, and
lighting upon him: And lo a voice from heaven, saying, This is my beloved Son, in whom I am well
pleased."

**Greek [LING].**
- **3:16.**
  - Scrivener 1894: ἀνεῴχθησαν **αὐτῷ** οἱ οὐρανοί ("opened **unto him**", as in the KJV) … τὸ Πνεῦμα
    τοῦ θεοῦ … **καὶ** ἐρχόμενον.
  - Nestle 1904 lacks αὐτῷ and the articles.
- **3:17.** ὁ υἱός μου ὁ ἀγαπητός, ἐν ᾧ εὐδόκησα, in both. Bible Hub analysis (base unnamed) tags
  εὐδόκησα V-AIA-1S (aorist). The KJV renders it with a present, "I am well pleased".

**Context [PHIL].** In one scene, three are presented as distinct **at once**: the one baptised, the
Spirit descending on him, and the voice speaking of him. Their distinctness here is not a succession of
roles over time.

### 2.11 Matthew 28:19

**KJV.** "baptizing them in the name of the Father, and of the Son, and of the Holy Ghost". Context,
28:18: "All power is given unto me in heaven and in earth."

**Greek [LING].**
- εἰς τὸ ὄνομα τοῦ Πατρὸς καὶ τοῦ Υἱοῦ καὶ τοῦ Ἁγίου Πνεύματος, in both editions.
- ὄνομα is singular (Bible Hub analysis, base unnamed: N-ANS). The article is repeated before each
  genitive.
- 28:18: Ἐδόθη μοι πᾶσα **ἐξουσία** (Nestle 1904 and Scrivener 1894, REF✓). The KJV's "power" is
  ἐξουσία, "authority", as in John 5:27 and 10:18 (04.LING2).

### 2.12 Passages that challenge readings

All KJV, REF✓. Greek REF✓ where given.

| Ref | Text | What it presses on |
|---|---|---|
| John 14:28 | "my Father is greater than I" (μείζων) | any reading of "equal" with no asymmetric relation (03.THM1) |
| John 13:16 | "neither he that is sent greater than he that sent him" | sending and "greater" |
| 1 Cor 11:3 | "the head of Christ is God" | asymmetry |
| 1 Cor 15:28 | "then shall the Son also himself be subject" | a **future**, dated asymmetry, not only a permanent or static one |
| Mark 13:32 | "neither the Son, but the Father" (οὐδὲ ὁ υἱός, εἰ μὴ ὁ πατήρ, both editions) | equal information (73.THM1 MutualIn); John 5:20 "sheweth him all things" |
| Luke 22:42; Mark 14:36; Matt 26:39 | "not my will, but thine" | any "one will" reading in which no differing will-term can be named (03.PHIL1, 20.THM5) |
| Mark 15:34 | "why hast thou forsaken me?" | unbreakable unity; cf. John 8:29 "the Father hath not left me alone", 16:32 "I am not alone, because the Father is with me" |
| Heb 5:5 | "to day have I begotten thee" (σήμερον γεγέννηκα) | "no first moment" readings of the relationship (69); dated language in a Father–Son statement |
| Heb 5:8 | "learned he obedience" | static pictures of perfect agreement |
| John 20:17 | "my Father, and your Father; and to my God, and your God" | asymmetric relation shared with the disciples |
| John 1:18 | Nestle μονογενὴς **Θεός** vs Scrivener ὁ μονογενὴς **υἱός** (KJV "the only begotten Son") | the very term for the Son's relation depends on the edition |
| 1 John 5:7 | Scrivener 1894: "in heaven, the Father, the Word, and the Holy Ghost: and these three are one" (οὗτοι οἱ τρεῖς ἕν εἰσι). Nestle 1904: only ὅτι τρεῖς εἰσιν οἱ μαρτυροῦντες | the one explicit "three… one" statement is **edition-dependent**. The log never used it (grep: no occurrence in notes/). It is not used here. |
| Deut 6:4 | "The LORD our God [is] one LORD" ("is" italic, supplied; אֶחָד) | "one" applied to God; 04.LING5 notes the same word in Gen 2:24 of two persons |
| Heb 1:3 | "the express image of his person" (χαρακτὴρ τῆς **ὑποστάσεως** αὐτοῦ, both editions) | the KJV's "person" here translates ὑπόστασις. The later technical use of that word is doctrinal history, not this verse's definition. The verse names a relation of **image**, which no AGREE structure models. |

---

## 3. Distinction by distinction

For each distinction there are five parts: (a) the texts; (b) the AGREE structures that bear on it;
(c) what the mathematics illuminates; (d) what it cannot represent, and why; (e) what was lost or
flattened.

### 3.1 One will vs agreement of wills

**(a) Texts [LING].**
- No fetched passage says "one will". John 10:30 says ἕν ἐσμεν, a neuter "one" with a plural "we
  are", and leaves its respect unnamed.
- Two passages name two θελήματα with possessives: John 5:30 and Luke 22:42. Luke also uses βούλομαι
  for the Father's "willing", and Mark 14:36 uses θέλω for both.
- John 6:38 is the same pattern: "not to do mine own will, but the will of him that sent me".
- The user's 00 §4 wording ("one divine will") is therefore a **formulation**, as 02.REV1–REV2 already
  record. It is not a quotation.

**(b) AGREE structures.**
- **12 (one will).**
  - 12.DEF1 sets out cases (a) to (d).
  - 12.THM2: necessary coincidence (c) and a shared will (d) are **representationally equivalent**
    under possibility-only semantics.
  - 12.THM3 / COR2: under interventions, necessary coincidence is one-way, common source or mutual. In
    an anonymous, determinate model only a **common source** remains.
  - 12.THM4: role wills generate only rectangles. Machine-checked as `rect_iff_product` in
    `JointWill.lean`.
  - 12.THM8: each conditional expression carries the whole.
  - 12.THM9: a purely shared will cannot express disagreement.
- **20.THM5.** One will with differing **preferences** is consistent. 20.LING1 notes that the Greek
  uses θέλω for both.
- **22, the interpretations I1–I6.**
  - The triggers T-JC, T-JO and T-DW decide when the interpretations differ (22.THM1).
  - 22.COR1: under I4, a shared will that is J6⁺ for every participant must be **unchosen**. Under I6 it
    can be chosen.
- **84.** Overlap is the primary sense. The shared will (F-S) is a "second bearer" (84.CEX4,
  `shared_padoa`).
- **88.** The emergent joint will `Wof`:
  - it persists between revisions (`emergent_persists`);
  - it is history-dependent (`hysteresis_padoa`);
  - F-I is the case of revision at every step (`fi_special`, `collapse_iff`);
  - a member keeps agency under dissent (`agency_kept`);
  - under F-I no one departs (`fi_no_departure`);
  - divergence, error, breach and legitimate revision are separated (`four_way`).
- **92.** Free selection gives a linking joint will (`wsel_linking`). It is irreducible to the will
  history only relative to a record that excludes choices (`wsel_irreducible`).
- **80.** Among linked parties no individual is a difference-maker (`single_variation_trivial`).
  Mechanisms with identical possible profiles differ on who makes a difference (80.CEX4,
  `padoa_mechanisms`).

**(c) Where the mathematics illuminates [MATH → PHIL].**
1. **The motivating contrast is invisible at the level of what could happen.** "One will, not an
   agreement of wills" and "wills that could never differ" say the same about every possible state
   (12.THM2).
   - The contrast becomes real only with one of three additions: interventions (12.THM3), role-restricted
     wills (12.THM4), or a joint change rule (12.THM6–7).
   - This is the single most important clarification the log offers the inspiration. Whoever asserts
     the contrast is committed to **one of those three** structures, whether or not they say so.
2. **The two readings of Luke 22:42 are not equivalent, and 88 says how they differ.**
   - **Reading A** (20.THM5): one will W, and a differing **preference**. The cup-wish is a ranking, not
     a will. Nothing diverges at the level of will.
   - **Reading B** (04's ε, 20's costly restraint): two wills.
     - The Son's will L admits both outcomes, and his preference ranks "remove" first. The Father's
       will is W = {not remove}. Then W ⊆ L: in 88's terms the case is **divergence without departure**
       (`Diverges` but not `Departs`), with neither error nor breach.
     - If instead L = {remove}, the case is departure. The text's πλήν ("nevertheless") and the
       imperative "be done" then mark a **revision** of L. Under T_S that revision is legitimate
       (88.THM9, `legitS_iff`).
   - The vocabulary assigns these cases different classifications. The text's own wording ("my
     θέλημα", not "my wish") fits B's naming better than A's. This is [LING]: A relabels the text's
     θέλημα as "preference", which 20.LING1 already flags as a technical label, not a translation.
3. **"Given" vs "chosen" shared will (22.COR1).**
   - Under I4, a shared will that is every participant's own is necessarily **not made by any agent**.
     Under I6 it may be jointly made and still one's own.
   - The texts contain "given" language for nearly everything in the relation (5:22, 26, 27; 17:2, 4,
     22, 24) and also "whom he will" (5:21).
   - The mathematics shows these two families of reading come apart. It does not choose.

**(d) Where it cannot represent [PHIL].**
- **Will belonging to a nature.** The classical position recorded in 00.PHIL2 attaches will to
  **nature**. The framework has two kinds of will bearer only: indexed parties (P2) and, under F-S, a
  group bearer W.
  - It has no third sort, "nature", that is numerically one, is borne by several parties, and owns a
    will.
  - The common-source W of 12.THM3(ii) is the nearest shape. But in 80 it is an exogenous input to a
    mechanism, an optional layer-2 structure. It is not a bearer of attitudes.
  - 12.OPEN2 ("Is W a will or a cause of wills?") remains classed X (a reading residue).
- **Freedom inside one will.** Under F-S proper, the framework can say a member diverges in will only
  by adding individual wills (12.THM9). The text's pairing of "one" (10:30) with "my will / thine"
  (Luke 22:42) is therefore representable only in the **mixed** model. That is a fit, not a gap. But it
  means the framework cannot represent a unity in which there is **no** individual will at all and yet
  a will-term can be named, as 03.PHIL1 already required.

**(e) Lost or flattened? Partly, by emphasis.**
- The forks F-S/F-I and I1–I6 were all kept (88.PHIL2, 93 table).
- What was flattened is **which side was developed**:
  - The core settled on overlap (84). Overlap is F-I-shaped.
  - Every **dynamic** joint will built later is **formed**. 88's `Wof` starts as the overlap at time 0
    and is reset by joint revision. 92's `Wsel` links only through a chooser's free act, the exercise
    of a power.
  - Neither is the user's "intrinsic, not negotiated" unity (00 §4). Both are formed, and 92's is in
    effect decided.
- The intrinsic option exists only in the **static** results of 12, 22 and 80, which were not developed
  further after stage 80.
- 91.REV1 already found that the emergent W "never links under role wills". So the persistent F-S of
  88 is not the linking F-S of 12.THM4.
- **Assessment:** "one will" as a **common-source**, **unformed** structure was not lost, but it was
  left at stage-12 depth, while the formed variants were built to stage-92 depth.

### 3.2 Unity without loss of distinctness

**(a) Texts [LING / PHIL].**
- A plural verb with a neuter "one" (10:30; 17:22 TR).
- Distinct agents in one scene (Matt 3:16–17).
- One ὄνομα with three articular genitives (Matt 28:19).
- "**Another** Comforter" (ἄλλον, 14:16).
- "With God… was God" (John 1:1, KJV REF✓; Greek from 04.LING11, not re-fetched).
- 17:21–23 extends the same ἕν to the disciples, as something asked for and "made complete".

**(b) AGREE structures.**
- **00.THM1 (identity collapse).** Total agreement plus individuation by state forces identity.
- **23.** Unity and agreement are independent. Identity is matter-relative.
- **30.THM1 (exhaustive grounds).** Under necessary alignment, distinctness requires one of three
  things: differing will content; another differing attribute (evaluation, capability, information,
  role); or an asymmetric or irreflexive relation. Failing all three, it requires a bare index.
- **10.THM7.** A symmetric irreflexive relation weakly discerns.
- **73.THM4** (`reflexive_never_discerns`). A reflexive "in" never discerns.
- **88.CEX1** (`diag_freedom`). "We do the same" is swap-symmetric, so W does not individuate.
- **26.THM4** (`assignments_swap_closed`, `no_assignment_swap_fixed`). Equal standing is compatible
  with asymmetric roles.
- **81.THM5.** The **number** of agents is not fixed by the branching: the same tree is one chooser or
  two.
- **81.PHIL2.** Full disclosure makes memory useless for individuation.
- **69.THM3** (`twins` in `Persons.lean`).

**(c) Illuminates [PHIL].**
- 30.THM1 turns "unity without loss of distinctness" into an exhaustive checklist.
  - If the parties necessarily agree in will, their distinctness must come from somewhere else: a
    difference in some other attribute, an asymmetric or irreflexive **relation** (sending,
    proceeding, begetting have this shape), or a primitive index.
  - 73.THM4 adds that mutual indwelling, if reflexive, **cannot** be what distinguishes them.
  - So the mathematics shows that, in any model of the texts' unity-plus-distinctness, the
    distinguishing work must be done by the **asymmetric** relations (sent, proceedeth, gave) or by
    bare identity. It cannot be done by the symmetric ones ("in", "all mine are thine").
  - This is a precise, non-theological statement of which textual relations **could** carry
    distinctness in a model.
- Matt 3:16–17 shows the parties distinct **at one moment, in different acts**. That is case (b) or (c)
  of 30.THM1, not distinctness by succession over time.

**(d) Cannot represent [PHIL].**
- **Persons.** A party is an index carrying partitions, wills, evaluations and acts. Nothing in the
  framework is a **person** over and above that bundle plus an index. 69.LIM1 and 73.LIM1 say so
  explicitly: there is no presence and no co-inherence.
  - 81.THM5 sharpens this. Whether a branching structure has one agent or two is a **choice of
    description**. In the framework, "how many?" is not answered by the structure of choices. It
    belongs with the indexing (P2).
  - This is a limit, not an insight about the texts. It means the framework cannot ask the "how many"
    question in the texts' terms at all.
- **"Of one substance."** The word ὁμοούσιος is creedal. It is **not** in any fetched passage. It is
  discussed because the brief asks. Set-theoretically there are only three options:
  1. **Qualitative sameness.** The same value of a feature π: "agreement on an aspect", 00.THM1 option
     (a), and 84's sameness, a special case of overlap. This makes the unity a shared **property**.
  2. **Numerical identity of indices.** This collapses the parties (00.THM1).
  3. **A relation to one common object.** A two-sorted model with a single object n and a "bears"
     relation from each party to n. This is the shape of the common source, 12.THM3(ii).
  - Option 3 is the closest. But the framework has no means of telling "bearing the same nature"
    apart from "being related to the same object" (an owner, a referent, a cause). Every such model
    makes the unity a **relation**.
  - So the framework cannot represent whatever "of one substance" asserts beyond a shared property or
    a shared relatum. That is a limit of extensional set theory, not a finding about the doctrine.
- **ὑπόστασις (Heb 1:3).** The KJV renders it "person". The verse speaks of **image** (χαρακτήρ) and
  **radiance** (ἀπαύγασμα). There is no AGREE structure for "image of": no map from one party's
  structure onto another's that is not sameness of some feature.

**(e) Lost or flattened?** Largely **preserved** as a question, and sharpened (30.THM1, 73.THM4). One
tension is under-noted. 81.PHIL2 found that agreement pushes toward full mutual knowledge, and full
mutual knowledge makes persistence primitive. The texts' exclusive mutual knowledge of Father and Son
(Matt 11:27; John 10:15) is exactly the full-disclosure case. In that case the framework must take
distinctness, and even persistence, as **primitive** (H8). The log recorded 81.PHIL2 abstractly. It did
not carry it back to the inspiration.

### 3.3 Mutual indwelling

**(a) Texts [LING].**
- ἐγὼ ἐν τῷ πατρὶ καὶ ὁ πατὴρ ἐν ἐμοί (14:10, 14:11). 10:38 has the same structure: TR "in him",
  Nestle "in the Father".
- "Dwelleth" is μένων (14:10), the same verb as:
  - "abide" (14:16 TR μένῃ; Nestle has ᾖ);
  - "dwelleth with you" (14:17 μένει);
  - "abide in his love" (15:10).
- The Spirit "shall be in you" (14:17 ἔσται, TR and Nestle) / "is in you" (Westcott–Hort ἐστίν).
- The relation is extended to the disciples in 14:20 and 17:21, 23, 26. 1 John 4:13–16 is
  illustration only.

**(b) AGREE structures.**
- **03.ARG1.** Containment both ways forces equality. Membership both ways violates foundation.
- **73.DEF1, THM1–4, CEX1–2** (`mutualIn_iff_same_partition`, `in_antisymm_collapse`,
  `will_containment_collapse`, `codetermined_wills_compatible`, `mutual_provenance_twins`,
  `reflexive_never_discerns`).
  - Four readings: equal information, mutual will-containment, mutual will-determination, mutual
    provenance.
  - "In without loss" = equal partitions plus mutual provenance.
- **03.PHIL4 / 03.OPEN5.** Joint authorship of one act (14:10). Partly answered: 14.THM6, 16.OPEN2;
  class E in 79.
- **53** (`exec_not_origin`). Execution without origin is overdetermination.

**(c) Illuminates [MATH → PHIL].**
- **Two impossibilities.**
  - Any antisymmetric "in" (an order) collapses the parties when it holds both ways
    (`in_antisymm_collapse`).
  - Any reflexive "in" cannot tell them apart (`reflexive_never_discerns`).
  - So a symmetric indwelling that keeps distinctness must be non-antisymmetric. It must also get its
    discerning power from **elsewhere**: an irreflexive "through", as in mutual provenance, or the
    asymmetric relations of §3.2.
  - This sharpens 03.ARG1's informal point into a theorem.
- **The edition difference at 14:10 meets 53 exactly.**
  - In the TR, "the Father… **he** doeth the works" (αὐτὸς ποιεῖ), alongside "I speak". In Nestle, the
    Father "does **his** works".
  - Read as one act with two executors, 53.THM1 says: if both executed it, neither is a but-for
    origin; execution without origin is **overdetermination**.
  - So "one act, two agents" can be stated in the framework only by giving up the counterfactual sense
    of origin for at least one agent. Under the Nestle wording the works are "his", the Father's. Under
    the TR wording the emphatic αὐτός can be read the same way.
  - This is a fit of shape. It shows a cost, and it is not an interpretation.

**(d) Cannot represent.**
- Every candidate reading of "in" relates **features**: partitions, wills, channels. The Greek ἐν is
  locative and relational. Nothing models **presence** or **dwelling** (73.LIM1).
- The texts extend the same "in" to the disciples. Every candidate **extends** to many parties, and none
  **explains** the extension (73.PHIL1).

**(e) Flattened? Yes, in one respect: the shared verb μένω.**
- The texts use one verb for three things:
  - indwelling (14:10);
  - continuing presence (14:16 TR, 14:17);
  - continuing in love and commandment (15:10).
- The framework places them in three unrelated structures: 73's MutualIn and provenance; 81's
  persistence (P6) and 58's non-narrowing commitment; 73's Tracks.
- It has no result connecting **indwelling** to **constancy over time**.
- Whether that split is a clarification or a loss is a matter of reading. Either way, it was never
  examined.

### 3.4 Sending and obedience without inferiority of nature

**(a) Texts [LING].**
- **Asymmetric:**
  - sent (5:30; 6:38; 17:18);
  - "greater than I" (14:28, μείζων);
  - "he that is sent [not] greater" (13:16);
  - "head of Christ is God" (1 Cor 11:3);
  - "shall be subject" (1 Cor 15:28, future passive in form);
  - "learned obedience" (Heb 5:8);
  - "obedient unto death" (Phil 2:8, ὑπήκοος);
  - "glorified not himself" (Heb 5:5).
- **Symmetric or equalising:**
  - "honour the Son, even as they honour the Father" (5:23);
  - "equal with God" (Phil 2:6 ἴσα Θεῷ; John 5:18 as the narrator's report of the charge);
  - "all mine are thine" (17:10).
- **Conferral:**
  - "hath given (δέδωκεν) all judgment" (5:22);
  - "given him authority (ἐξουσίαν ἔδωκεν)" (5:27);
  - "given him power (ἐξουσίαν) over all flesh" (17:2);
  - "All power (ἐξουσία) is given unto me" (Matt 28:18).
- **Self-directed acts:**
  - ἑαυτὸν ἐκένωσεν, ἐταπείνωσεν ἑαυτόν (Phil 2:7–8, reflexive active);
  - "I lay it down of myself (ἀπ' ἐμαυτοῦ)… This commandment have I received (ἔλαβον)" (10:18).

**(b) AGREE structures.**
- **03.THM1.** "Equal" and "greater" need two relations.
- **26.THM4.** Equal standing, defined as invariance of the role assignment set under swaps, is
  compatible with every realised assignment being asymmetric.
- **53.** Execution, origin and authorisation come apart (`exec_not_origin`; `all_combinations` in
  `Source.lean`).
- **90, 92.** Hohfeld's positions and powers as state-changing acts (`ts_traced`, `ts_reachable_iff`,
  `tn_padoa`, `tn_natural_power`, `immunity_preserved`, `prospective_exit`).
- **89.** Accepting a procedure binds one to its in-scope decisions.
- **20.** Costly restraint.
- **58.** Commitment as self-restriction.
- **73.CEX6** (`learning_vs_exercise`). Three readings of Heb 5:8.

**(c) Illuminates [PHIL].**
1. **"Without inferiority" gets a precise, testable sense:** symmetry of **standing**, with asymmetry
   of **role** (26.THM4).
   - The structure of possible assignments is invariant under swapping the parties. The actual
     assignment is not.
   - 03.THM1 shows that some such two-level structure is **required** if the "equal" and "greater"
     texts are to be read together without contradiction. It does not say this is the right reading.
2. **The texts' authority words fall under the framework's sharpest normative distinction.**
   - **Under T_S** (92.THM1, `ts_traced`), every power over another traces to that other's acceptance.
     A command that binds the Son would need the Son's prior acceptance. 10:18 ἔλαβον ("received")
     has an active verb. That is [LING] only: λαμβάνω covers both "take" and "receive".
   - **Under T_N(obl)**, the bond is independent.
   - **Under an "unconferred natural power"** (92.CEX2, `tn_natural_power`), T_S fails.
   - The framework separates these three readings and shows they are not equivalent: they differ in
     reachability from the empty state. The texts do not choose among them.
3. **Phil 2:6–8 has the shape of costly restraint plus self-directed acts.**
   - In 20's sense, costly restraint means not taking up an option that is ranked or held: "thought it
     not robbery to be equal". The self-directed acts are "emptied himself", "humbled himself".
   - Both are **T_S-shaped**: obligations and changes from one's own acts. The reflexive active
     grammar ([LING]) matches the T_S picture of self-originated restriction.
   - This is a fit of shape, and the passage presents it as a pattern for people (2:5).
4. **1 Cor 15:28 is future and dated** (τότε). In 92's terms a future subjection could be any of:
   - acceptance of a power at a later time (T_S, prospective, revocable unless entrenched);
   - a T_N bond that becomes applicable;
   - a natural power.
   - The passive form does not name an agent. The framework shows the readings differ in whether the
     subjection is an act of the Son's own (92.THM4, `immunity_preserved`: only x's own acceptance
     gives p power over x).
5. **Heb 5:8.** 73 separates three readings: learning information (R1), a changed disposition (R2),
   and a constant disposition first exercised (R3). It also shows behaviour cannot tell R2 from R3
   (`learning_vs_exercise`). καίπερ ὢν υἱός fits R1 or R3 at least as well as R2 (73.PHIL4).

**(d) Cannot represent.**
- **Nature.**
  - Equal standing in 26 is a **symmetry of the arrangement**, not an intrinsic attribute.
  - "In the form (μορφῇ) of God… took the form of a servant" is a change of **form**. The framework
    has change of will, information and disposition only. It has nothing for change of form or
    nature, or for taking a nature on.
  - So "without inferiority **of nature**" is represented only as "without asymmetry of standing". The
    word "nature" has no counterpart.
- **Suffering.** It exists only as a cost in an evaluation ranking. "Obedience learned by the things
  which he suffered" is modelled as an update rule, not as suffering lived (73.LIM1).
- **Conferral of authority (delegation).**
  - "Hath given him authority" is a power **over third parties** (judgement of all), conferred by one
    party on another.
  - 92 lists "no second-order powers (delegation)" among its doubts. 92.OPEN1 classes delegation as
    extensible (E).
  - So the textual structure most characteristic of the Father–Son relation in John 5 and 17 sits in
    a gap the log knows about, but never connected to these texts.
- **"In my name" (14:26; also 5:43, 10:25).** Acting or sending in another's name, i.e.
  representation, was never modelled. 92's sources are self, proc and indep. There is no "in the name
  of".

**(e) Flattened? Yes, partly.**
- The sending graph of 03.REV3 had labelled edges ("in my name") and converging senders: the Father
  sends the Spirit (14:26), the Son sends the Spirit (15:26, 16:7), and the Spirit "proceedeth"
  (15:26).
- The label and the convergence were never formalised. 92's powers model has single holders and no
  delegation.
- **03.OPEN4**, constituted vs continual dependence, remains open (79: class E).
  - It is the formal home of 5:26 ("given to the Son to have life **in himself**") as against 5:19
    ("what he **seeth** the Father do").
  - The edition differences at 16:13 and 16:15 bear on it directly. In Nestle, the present ἀκούει /
    λαμβάνει fits continual dependence. In the TR, the future ἂν ἀκούσῃ / λήψεται fits a future
    event.

### 3.5 Relationship without a first moment

**(a) Texts [LING].**
- πρὸ τοῦ τὸν κόσμον εἶναι (17:5), with the imperfect εἶχον.
- πρὸ καταβολῆς κόσμου (17:24).
- "In the beginning was" (John 1:1–2, KJV REF✓).
- **Challenge:** Heb 5:5, σήμερον γεγέννηκά σε, "to day have I begotten thee".
- 5:26 "hath given to the Son to have life in himself" gives no time.
- 16:28 "I came forth from the Father" is said of coming into the world.

**(b) AGREE structures.**
- **59.THM1–2** (`covenant_endures_order`, `agreement_without_beginning`). Covenant results hold over
  any ordered time. An agreement with no beginning is representable.
- **69.THM5–8, CEX2–3** (`no_first_moment`, `persistent_fundamental`, `backward_unique`,
  `andCopy_two`, `cross_alternate`, `event_establishes`).
  - Over ℤ, with deterministic dynamics and finitely many states, nothing is ever established. A
    relationship is fundamental or recurrent.
  - Selection survives, as "this history and not another".

**(c) Illuminates [PHIL].**
- The distinction between a **fundamental** relationship (holds at every time) and an **established**
  one (fails, then holds) is exact. Under 69's hypotheses the two cannot come apart (69.THM6).
- 69.THM8 shows something non-obvious: an endless past forces the parties to **move together**, but
  does not force **which** joint history is actual. So "a relationship never formed" still requires
  something to play the role the log calls the anchor or selecting event. It is no longer an event.
- 17:24 names no founding event. The model shows such a relationship is representable, and says what it
  still owes: a fact about the whole history.

**(d) Cannot represent.**
- **Eternity vs ℤ-time.** ℤ is a successor series without a first element. It is still **time**: one
  moment after another.
  - "Before the world was" is relative to the **world's being**. It may not be temporal at all
    (59.PHIL10).
  - Non-temporal priority ("proceedeth from", present tense) can be written only as a static directed
    relation. The framework has **no means** of distinguishing temporal "before" from priority of
    origin.
- **Freedom.** 69.THM5–7 need determinism and finitely many states.
  - Elsewhere, the framework defines genuine agreement through **free** choice on a branching tree
    (00.ARG1–2: agreement vs coincidence needs counterfactuals; P1/P2).
  - With branching, a choice **can** establish (69.PHIL3).
  - So within the framework, a relationship can be **unformed** only on deterministic dynamics, where
    nothing is a free choice. If it is among free choosers, it can be **formed** by a choice.
  - The framework cannot represent a relationship that is both unformed and an agreement of free
    agents in its own sense. This is a sharp limit, not a theological claim.
- **Heb 5:5** applies dated language ("today") to begetting, in a context about appointment as high
  priest. The framework cannot take a side on whether this is temporal. It only notes that a
  **first-moment** reading and a **no-first-moment** reading give different models (69 vs 58).

**(e) Flattened? Yes: T_S is defined by a first moment.**
- 92.PHIL1 defines T_S as reachability from `empty`, an R_0 with no duties and no powers over others.
  T_N is "a richer R_0".
- On ℤ-time **there is no R_0**. So the log's formal statement of its central normative fork **does
  not apply** to a relationship without a first moment.
- To apply it, T_S would need restating, e.g. "every bond is traced to an earlier act of its bearer".
  On ℤ that permits infinite regress, which brings in the infinite-chain issues of 50 and 62.
- Likewise:
  - 88's `Wof` starts at W(0) = ⋂L(0) on ℕ;
  - 58's commitments run on ℕ, generalised to any order only in 59.THM1;
  - the powers model `run` iterates from R_0.
- So the normative and joint-will layers built after 69 were all built on a first moment. The log did
  not revisit 69 when building them.

### 3.6 Speaking not of oneself (derived communication)

**(a) Texts [LING].**
- ἀφ' ἑαυτοῦ / ἀπ' ἐμαυτοῦ is one construction across 5:19, 5:30, 8:28, 14:10, 16:13, and 10:18
  affirmed (04.LING1).
- "Whatsoever he shall hear, that shall he speak" (16:13: TR future-subjunctive, Nestle present).
- "Receive of mine" (16:14). "All things that the Father hath are mine… he shall take (TR λήψεται) /
  takes (Nestle λαμβάνει) of mine" (16:15).
- "Shall testify of me" (15:26). "Teach you… bring… to your remembrance" (14:26).
- "The word which ye hear is not mine, but the Father's" (14:24).

**(b) AGREE structures.**
- **02.THM5.** Faithful transmission composes.
- **27.** Witness vs determiner. A witness's report depends on the fact (27.DEF4).
- **53.** Origin as but-for difference-making (`exec_not_origin`).
- **69.DEF2, THM4** (`provenance_not_definable`, `one_twin`). Knowledge through a particular party's
  act is not definable from information and profiles.
- **80.THM1, CEX4** (`single_variation_trivial`, `padoa_mechanisms`).
- **12.THM3.** One-way vs common source.

**(c) Illuminates [PHIL].**
1. **"Not of himself" = "not the origin."** In 53's sense, the origin is the party whose alternative
   choice would have made the difference. "Whatsoever he shall hear, that shall he speak" is a
   **witness** profile in 27's sense: the report depends on the fact heard. So the framework renders
   "speaking not of oneself" as **testimony without origination**, and it can state this precisely.
2. **The derived chain is a provenance chain.** In 16:14–15, the disciples' knowledge comes through the
   Spirit's act. Its content is "of mine", the Son's, and the Son's is "the Father's".
   - 69 shows provenance is extra structure, **not definable** from what is known. So "derived
     communication" is a genuinely different thing from "having the same information".
   - The framework separates the two exactly, and that is the distinction the texts insist on.
3. **John 5:19 and John 10:30 have the shapes of different mechanisms.** This is the most useful
   separation found in this review.
   - 80.CEX4 shows that a **one-way** mechanism (the Son's will copies the Father's) and a **common
     source** (both from W) can yield **identical** possible profiles and still differ on who makes a
     difference.
   - 5:19 ("can do nothing of himself, but what he seeth the Father do") states an asymmetry of
     derivation. That is the **one-way** shape, which 12 identified with following (i).
   - 10:30 ("one") has no direction. An even-handed, determinate "one" is the **common-source** shape,
     12.COR2 (ii).
   - In the framework both cannot hold of the **same** variables. One-way would make the Father an
     individual difference-maker under surgery; common source makes neither one.
   - So reading them together requires that they concern **different layers**: for instance, will by
     common source, and act or disclosure one-way (5:20, "sheweth him"). The two-relation pattern of
     03.THM1 recurs.
   - The texts do not say this. The mathematics shows that some such layering is **forced** if both
     shapes are read at the level of will.
   - Also, under necessary linkage **no** party is an individual difference-maker
     (`single_variation_trivial`), so "can do nothing of himself" would be equally true of each.
     The text asserts it of the Son and the Spirit, not of the Father. **Linkage alone does not capture
     the asymmetry**, and a mechanism (layer 2) is needed.

**(d) Cannot represent.**
- Communication is information transfer, i.e. partitions refined. The framework has no representation
  of:
  - "glorify me" (16:14), i.e. purpose (59.PHIL9);
  - remembering, as the Spirit's act on the disciples' memory (14:26);
  - the Spirit as speaker in any sense beyond an index with acts.
- Provenance is a **single** channel `src : E → E` in `Persons.lean` and `Indwelling.lean`. **Chains**
  of provenance (Father → Son → Spirit → disciples) are not composed in the Lean. Only faithfulness
  composes (02.THM5).

**(e) Flattened? Little.** This distinction is the best preserved. 04.LING1, 27, 53 and 69 all bear on
it directly. Two items remain: chained provenance, and the edition-dependent tense of hearing and
taking, which bears on 03.OPEN4.

### 3.7 Love

**(a) Texts [LING].**
- "Loveth the Son, and hath given" (3:35 ἀγαπᾷ); "loveth the Son, and sheweth him" (5:20 φιλεῖ):
  love as the ground of giving and showing.
- "Therefore doth my Father love me, because I lay down my life" (10:17): a ground for love.
- "That the world may know that I love the Father; and as the Father gave me commandment, even so I
  do" (14:31): love made visible as compliance.
- "My beloved Son, in whom I am well pleased" (Matt 3:17; ἀγαπητός, εὐδόκησα, aorist).
- "Hast loved them, as thou hast loved me" (17:23). "Thou lovedst me before the foundation of the
  world" (17:24). "That the love wherewith thou hast loved me may be **in them**" (17:26).
- Illustration only: 1 John 4:8, 16, "God is love".

**(b) AGREE structures.**
- **06.THM7(c).** Mutual full regard leaves content undetermined.
- **73.DEF2, CEX3–4, THM5** (`love_not_from_acts`, `regard_not_from_actual`,
  `mutual_regard_any_content`). Love as **Tracks**: a counterfactual rule from the other's will to
  one's evaluation.
- **86.CEX5, THM5** (`good_not_from_will`, `regard_conflict`). Love as regard for will vs love as aiming
  at good. The second needs a standard g, which is T_N(good). The two can conflict.
- **73.THM6, CEX5** (`dependence_needs_contingent_act`, `ground_not_observable`). Readings of
  "because".

**(c) Illuminates [PHIL].**
- **Love cannot be read off acts.** The same giving act is consistent with love and with indifference
  (73.CEX3). Regard for **the person's will**, as against its present content, is a rule over
  counterfactual wills, invisible in any single situation (73.CEX4).
  - This gives a precise sense in which the texts' love is "more than" the giving it grounds. They
    present love as the ground and the giving or showing as what follows.
- **Two loves come apart exactly in an un-granted request.**
  - A love that tracks the other's will and a love that aims at a good beyond it give different
    verdicts when one party's expressed wish is not done (86.THM5).
  - The texts contain such a request (Luke 22:42), in a relation they describe as love (10:17; 15:9).
  - The framework can say which love-rule is consistent with which outcome. It cannot say which the
    texts describe. This is offered as a structural observation only.
- **"Because" (10:17).** If the act could not have been otherwise, "love depends on the act" reduces to
  "love is constant" (73.THM6). A **live** ground needs contingency.
  - The texts give grounds (10:17; 8:29 "for I do always those things that please him"). So either the
    acts are contingent, or "because" is a rule on act types, or it is explanation only.
  - The mathematics makes the trilemma exact and leaves it open.
- **εὐδόκησα ("well pleased")** is a word of approval, matching the framework's **evaluation** role
  (20). [LING]: it is an aorist. The KJV renders it with a present.

**(d) Cannot represent.**
- Love is a **ranking** (73.LIM1).
- The texts' love **is "in" persons** (17:26). In the framework a rule is not a thing that can be
  located in someone.
- Love's object is a **person**. In the framework, evaluations rank **outcomes**. "Loving the Son" is
  modelled only as valuing outcomes in a way indexed to the Son's will.
- "God is love" (illustration) is an identity predication. The framework has no means of identifying a
  party with an attitude-rule.
- Affect and delight are absent. εὐδόκησα becomes a ranking.

**(e) Flattened? Yes, in one important respect.** 59.PHIL5 recorded that the texts present love as the
**ground** of giving (3:35) and of disclosure (5:20). 73 answered "is love beyond its content?" with
Tracks. But **no result connects the love-rule to giving or to disclosure acts**:
- 69's provenance (disclosure) and 73's Tracks (love) sit side by side, unlinked;
- "giving" was never modelled (see 3.8(e) and §4).

So "love grounds giving and showing", which is the texts' most frequent pairing, survives only as
"love is not determined by acts". That is a negative half of the original observation.

### 3.8 Covenant

**(a) Texts [LING].**
- **No fetched Father–Son passage uses διαθήκη.** Its only occurrence in the passages fetched is Luke
  22:20, the Son to the disciples, "for you".
- The Father–Son vocabulary is:
  - **commandment**: ἐντολή, 10:18; ἐνετείλατο, 14:31; 12:49 per 59;
  - **giving and entrusting**: "the work which thou gavest me to do", 17:4; "those whom thou hast
    given me", 17:6, 9, 11 TR, 24 TR;
  - **keeping**: "I kept them in thy name", 17:12;
  - **finishing**: "I have finished the work", 17:4.
- The log's covenant notion came from God–people passages: 05.DEF6, and 59's Heb 6:13–20 and 2 Tim
  2:13. 59 scoped those as **illustrations only**.

**(b) AGREE structures.**
- **05.DEF6 / 60.REV1.** Covenant to j = commitment + direction to j + disclosure to j.
- **58** (`covenant_endures`). Non-narrowing wills keep an agreement.
- **59.THM1.**
- **86.** Covenant is T_S (argued; 91.REV9). Patterns suffice for sequential play
  (`copy_rect_links`). Simultaneous linking names no breacher (`mismatch_symmetric`).
- **89.** A collective covenant binds the pair. Individual duties come from a procedure.
- **88** (`four_way`).
- **92** (powers).

**(c) Illuminates [PHIL].**
- **Covenant needs contingency.** A commitment restricts a will that **could** narrow (58). Under
  necessary coincidence of wills (12 (c)/(d)), there is nothing to restrict. Covenant and breach are
  then idle, as is a **live** ground of love (73.THM6).
  - So the framework shows a trade-off. The more **necessary** the unity, the less work "covenant" can
    do in it.
- The texts place **alternatives** inside the relation: "I have authority (ἐξουσία) to lay it down,
  and… to take it again" (10:18). They also place commandment and compliance there.
  - In the framework, commandment and keeping presuppose a branching in which non-compliance is
    possible. So if the texts' commandment-language is read in AGREE's terms, the unity they describe
    cannot be **necessary at the level of act** (23, point 5: on a contested matter with independent
    agents, agreement in **act** cannot be necessary). Any necessity must sit in the will or in common
    content.
  - That is a precise statement of where covenant-language and necessity-language can coexist in a
    model. It is not a claim about the relationship.
- **88's four-way distinction** classifies the Gethsemane reading of §3.1: divergence, not breach. It
  also classifies "I have finished the work which thou gavest me" (17:4): a commitment kept, **if** the
  work was a commitment, which under T_S needs the Son's own act (`ts_traced`).

**(d) Cannot represent.**
- **Giving, as distinct from promising or deciding.** The texts' central relational verb in John 17 is
  δίδωμι: authority, work, words, glory, people, name.
- 92's act repertoire is promise, accept, decide, revoke, annul. It has **no "give"**. In particular
  it has no:
  - giving of **persons** ("those whom thou hast given me");
  - **entrusting**;
  - **keeping** of persons (17:12).
- **An entrusted name** (17:11, Nestle ᾧ). No structure.

**(e) Lost or flattened? Yes, this is the distinction most re-shaped by the investigation.**
- "Covenant" in AGREE was built on the promise paradigm (Ann and Ben). It is well developed: T_S/T_N,
  Hohfeld, powers, collective covenants, exit. But it rests on texts the log itself scoped as
  illustrations (God–people), not on the Father–Son passages.
- The Father–Son texts' own covenant-like vocabulary (commandment received, work given and finished,
  persons given and kept) maps only partly onto powers and promises.
- And "giving" itself was dropped (§4).

---

## 4. What was lost or flattened: consolidated

| # | Item | Where recorded | What happened | Kind |
|---|---|---|---|---|
| L1 | **Giving and receiving** (John 17: authority, work, words, glory, people; 3:35; 5:22, 26, 27) | 59.PHIL8 | Recorded as missing. **Never made an OPEN item**, so it is absent from the census (79) and from 93's "closed" verdict. No act "give" in 92. | **lost by bookkeeping** |
| L2 | **Reciprocal purpose** ("glorify thy Son, that thy Son also may glorify thee", 17:1; ἵνα throughout 17) | 59.PHIL9 | Same as L1: not an OPEN item, absent from the census. | **lost by bookkeeping** |
| L3 | **Intrinsic (unformed, common-source) one will** | 00 §4; 12.COR2; 22.COR1 | Kept as a fork, but every dynamic construction (88 `Wof`, 92 `Wsel`) is formed. The common source is an optional mechanism (80). | flattened by emphasis |
| L4 | **T_S without a first moment** | 69; 92.PHIL1 | T_S is defined as reachability from R_0, so it is unavailable on ℤ. 88 and 92 were built on ℕ after 69. | unexamined tension |
| L5 | **Conferral of authority / delegation; "in my name"** | 03.REV3; 92 doubts; 92.OPEN1 | Known gap, never connected to John 5:22, 27, 17:2, Matt 28:18, 14:26. | gap, not linked to texts |
| L6 | **Love as ground of giving and showing** | 59.PHIL5 | 73 shows love is not read off acts, but nothing links love to the acts it grounds. | half-answered |
| L7 | **μένω: indwelling, abiding presence and abiding in love as one word** | n/a | Split across 73, 81 and 58 with no connecting result. | unexamined |
| L8 | **Constituted vs continual dependence** (5:26 vs 5:19) | 03.OPEN4 | Open (E). The edition differences at 16:13 and 16:15 bear on it directly and were never noted. | open, under-informed |
| L9 | **Full mutual knowledge forces primitive persistence** | 81.PHIL2 | Not carried back to Matt 11:27 / John 10:15. | not carried back |
| L10 | **Chained provenance** (Father → Son → Spirit → disciples) | 69, 73 | Single-channel only. | extensible |

**Preserved well.**
- The separation of linguistic from interpretive claims ([LING]/[PHIL]).
- Every fork (F-S/F-I, I1–I6, T_S/T_N(good)/T_N(obl), the readings of "because" and of "learned").
- Equal standing with asymmetric roles.
- Execution, origin and authorisation.
- Testimony and provenance.
- The refusal to map θέλω/βούλομαι onto the log's technical "will" (59.LING8, 20.LING1).
- The log's habit of recording "what does not fit" (59, 69.PHIL2/4, 73.LIM1) is itself the main
  safeguard against flattening. It worked for everything except L1 and L2, which slipped through
  because a **PHIL** observation was never converted into an **OPEN** item.

---

## 5. Cross-cutting observations

### 5.1 Linguistic observations that bear on the framework but have not been recorded in the log

All [LING], REF✓ (Bible Hub, editions named).

- **The KJV follows the TR at several points where the TR makes the relation more explicit:**
  - 5:30 πατρός ("the Father which hath sent me");
  - 14:28 μου ("**my** Father"; and εἶπον);
  - 17:11 and 17:24 οὕς ("those whom"; Nestle: the **name**, or "that which", is given);
  - 17:21 ἓν ("one in us");
  - 17:22 ἐσμεν;
  - Matt 3:16 αὐτῷ ("unto him");
  - Heb 1:3 δι' ἑαυτοῦ;
  - 1 John 5:7 (the Comma).
  - An English-only reading will therefore find slightly more explicit Father–Son structure than the
    Nestle text supports. None of the log's results depends on these words. 73 §5 already noted that
    17:21 does not rest on ἓν.
- **Tense of the Spirit's dependence and indwelling varies by edition:**
  - 14:17: ἔσται (TR, Nestle) vs ἐστίν (Westcott–Hort);
  - 16:13: ἀκούσῃ vs ἀκούει;
  - 16:15: λήψεται vs λαμβάνει.
- **"Committed all judgment" (5:22) is δέδωκεν, "has given".** The KJV's verb hides that 5:22 belongs
  with the δίδωμι-family of John 17 (L1).

### 5.2 Where the mathematics illuminates: the short list

1. 12.THM2: "one will" vs "necessarily coinciding wills" has content only relative to interventions,
   role restriction or change rules.
2. 80.CEX4 with 12.COR2: 5:19's derivation and 10:30's oneness have the shapes of different mechanisms
   with identical profiles. Read at one layer, they force a layering.
3. 30.THM1 with 73.THM4: distinctness under unity must be carried by asymmetric relations or by bare
   index, never by a reflexive indwelling.
4. 03.THM1 with 26.THM4: "equal" and "greater" need two relations. Symmetric standing with asymmetric
   roles is consistent.
5. 88.CEX3: divergence, departure, error and breach are four things. Luke 22:42 is divergence without
   departure on one reading, and a legitimate revision on the other.
6. 92: a command between the parties is T_S (needs acceptance), T_N(obl), or a natural power. These
   are non-equivalent readings.
7. 73 / 86: love as tracking the will vs love as aiming at the good come apart in an un-granted
   request.
8. 69: fundamental vs established. An endless past forces co-movement, not which history.
9. 73.THM6 with 58: covenant and live grounds need contingency. The more necessary the unity, the less
   work they do.

### 5.3 Where it cannot: the short list, with reasons

- **Personhood.** A party is an index plus attitudes. The count of agents is description-relative
  (81.THM5).
- **Nature or substance.** Extensional set theory offers only qualitative sameness, numerical identity
  or a shared relatum. "Bearing one nature" cannot be told apart from "related to one object".
- **Eternity.** ℤ is successive time. Unformed relationships exist in the framework only under
  determinism (69), which excludes the free choice that defines agreement in 00.ARG1–2. "Before" as
  priority of origin is not distinguished from temporal "before".
- **Love.** It is a ranking rule. There is no affect, no love "in" persons, and no "God is love".
- **Indwelling.** It is relations between features. There is no presence (73.LIM1).
- **Giving, purpose, image (Heb 1:3), "in my name", change of form (Phil 2:7).** No structure.

### 5.4 The number three

- Nothing in the mathematics forces three.
- 00.CEX1 and 84.CEX1 (the hollow triangle) show that **n ≥ 3** is the threshold at which pairwise
  overlap can hold while joint overlap fails. The same holds for every larger n.
- 17's frustrated triangle is again an n ≥ 3 phenomenon.
- The texts:
  - Matt 28:19 lists three genitives under one singular ὄνομα.
  - Matt 3:16–17 presents three agents in one scene.
  - The one explicit "three… one" verse (1 John 5:7) is TR-only.
- Per the rules, nothing is drawn from the count, and the log draws nothing from it.

---

## 6. Answer to the brief's final question

**Has the mathematical framework preserved the conceptual distinctions that motivated the
investigation?**

- **Mostly yes, as distinctions.** Every motivating contrast has a precise, non-equivalent pair of
  structures in the log, with machine-checked separations:
  - one will vs agreement of wills;
  - unity vs identity;
  - symmetric "in" vs collapse;
  - standing vs role;
  - origin vs testimony;
  - love-as-tracking vs love-as-good;
  - fundamental vs established;
  - covenant vs self-consistency.
- The log also kept, deliberately, every fork it could not settle.
- **Not fully, as content.** Three things were lost or flattened:
  1. Two of the texts' most frequent relational features, **giving** and **reciprocal purpose**, were
     recorded as missing in stage 59 and then fell out of the census unexamined (L1, L2).
  2. The **intrinsic, unformed** sense of "one will" was kept only at stage-12 depth, while all later
     joint-will and normative machinery assumes formation and a first moment (L3, L4). This sits
     uneasily with 17:5 and 17:24, which the log itself modelled in 69.
  3. **Personhood, nature, eternity, love and presence** are beyond the framework's means by
     construction. The log says so honestly (69.LIM1, 73.LIM1). This review adds one precise case:
     "of one substance" cannot be distinguished from "related to one object" in any set-theoretic
     model.

None of this is a claim about the texts' meaning, and none of it is a claim about doctrine.

---

## 7. Sources (all REF✓ unless marked)

- BibleGateway KJV, `https://www.biblegateway.com/passage/?search=<ref>&version=KJV`, every passage
  listed in §1.1. REF✓.
- Bible Hub text pages, `https://biblehub.com/text/<book>/<ch>-<v>.htm`, every verse listed in §1.2
  (Nestle 1904, Scrivener 1894, Westcott–Hort 1881, and the KJV line). REF✓. The analysis-block
  morphology has an unnamed base text and is used only where both named editions agree on the form.
- kingjamesbibleonline.org: HTTP 403, not used.
- Repository notes and Lean as listed in §1.3. REF✓ (read locally).
- Carried over without re-fetching: John 1:1 Greek (04.LING11); Deut
  6:4 WLC parse (04.LING5); Matt 11:27 and John 10:15 Greek (59, 69). These are marked in the text
  where used.

*[REV 103 (audit-102 A16): "the passages that name a will name two" holds of the **fetched** passages
only; unfetched passages such as John 4:34 and 6:39–40 speak of one will.]*
