# 81 — Is "the same party over time" a primitive? (25.OPEN1, 14.OPEN3, 08.OPEN7)

*Stage 81. Date: 2026-12-10. The deepest foundational question in the census (79). P6, persistence
and plurality of agents, was the only primitive still marked "assumed". Work by an independent
research agent; I scrutinised it before admitting it. Lean: `Persistence.lean` (layer 2).*

## Plain-language summary

Everything so far assumed that a party at one time **is** a particular party at a later time: Ann
on Monday is Ann on Tuesday. Is that an extra assumption, or can it be worked out from something
else? Candidates: memory, the same available acts, causal links, a will that keeps faith.

**The answer depends on what is being asked about, and each part is now precise.**

1. **For agreement itself, persistence is idle.** Several things can be decided without knowing who
   is who across time (81.THM1):
   - whether parties agree at a time;
   - whether an agreement endures;
   - that **someone** narrowed when it ended.

   Only the set of parties present at each time matters.
2. **For attribution, persistence is load-bearing and cannot be derived.** Whether a **breach**
   happened, whether a commitment was **kept**, who is **entitled**, and whose **record** builds
   trust all change with who is identified with whom (81.CEX1–2).
   - In one model, every candidate criterion holds under **both** ways of matching the Monday
     parties to the Tuesday parties: memory, same acts, causal links and non-narrowing will.
     *[REV 83.REV1: in that model the act-type and will criteria cannot discriminate at all. The
     precise claim is that, **after full disclosure**, memory and causal links fail to fix who is
     who. Breach and keeping are ✓L; entitlement and records are argued (83.REV2).]*
   - Under one matching there is a breach. Under the other there is none.
   - So no combination of those criteria settles whether anyone broke their word.
3. **It can be derived only under special conditions.** For example, when each party remembers only
   their own private choices (81.THM3), or when each has an unchanging individuating feature
   (81.THM4). **Disclosure undoes this.** Once parties share all their information, memory no
   longer tells them apart (81.THM3).
4. **How many parties there are is not fixed by the choices either.** The same branching can be
   described as one chooser or as two, and in two different ways as two (81.THM5). What each can
   guarantee, and whether their choices are independent, depends on the description. So the count is
   load-bearing too. It belongs with the indexing of choices (P2).

**A tension worth recording (81.PHIL2).** Agreement pushes toward shared knowledge (16, 33).
Shared knowledge is exactly what stops memory from telling parties apart. The more fully parties
share information, the less memory individuates them, and the more persistence must be assumed.

**The status of P6 changes:**
- from "assumed";
- to "**primitive for attribution** (breach, keeping, entitlement, records); **idle** for agreement
  at a time and its endurance; **derivable** only where a criterion matches parties uniquely".

---

**81.DEF1.**
- A **trajectory model** gives each named holder i its slice data L i t at each time (will,
  information, acts). The names carry persistence.
- A **re-identification** π : ℕ → Perm ι renames holders separately at each time. `Relabel L π` has
  the same holders and slices at every time; only cross-time identity differs.
- A notion is **persistence-free** if it is invariant under every re-identification.
- **Candidate criteria** relate a time-0 holder i to a time-1 holder j:
  - (a) `Memory`: j's information refines i's;
  - (b) `ActTypes`: the same act types;
  - (c) `Causal`: the time-1 moment depends on i's choice;
  - (d) `WillCont`: non-narrowing from i's will to j's.

*Free:* slices and the identification. *Derived:* persistence-freeness, the criteria, breach.

**81.THM1 (`agr_relabel`, `covenant_endures_some_identification`, `end_needs_narrowing_every`)
[general].** ✓L
- Agreement at a time is persistence-free (immediate).
- 58.THM1 needs only that **some** identification makes everyone non-narrowing.
- If agreement ends, **every** identification has someone narrowing, though not the same someone.

**81.CEX1 (`nonNarrowing_not_persistence_free`, `kept_not_definable_from_slices`) [model; by
construction].** "Commitment kept" is not definable from slices. ✓L

**81.CEX2 (`criteria_admit_both_breach_differs`) [model].** The main pair. Two holders, two times,
public information at time 1. The identity and the swap both satisfy (a)–(d). Under the identity
there is a breach; under the swap there is none. ✓L
*Caveat (my review):* in this model the time-1 wills are unrestricted, so (d) holds trivially. A
stricter continuity ("the later will keeps the earlier commitment") would discriminate, but it is
exactly "commitment kept", so using it would be circular. Requiring the same will would forbid any
change of will (13). So the counterexample tests (a)–(c) seriously, and (d) only in its non-circular
form. *[REV 83.REV1: wrong. In this model (b) holds for every pairing (all holders have the same act
types), and `Causal` ignores the later holder, so (b)–(d) cannot discriminate here. Only memory (a)
can, and public information switches it off. Repaired in Lean: a causal criterion that reads the
later holder, `CausalInfo`, **discriminates** under private information
(`causalInfo_private_discriminates`) and does not under disclosure (`causalInfo_public_all`). The
strengthened pair is `disclosure_breaks_criteria`: under public information, memory and the
discriminating causal criterion admit both matchings, which differ on breach; under private
information they admit only one. The honest content of CEX2 is therefore: **after full disclosure,
memory and causal criteria cannot fix persistence**, in a two-holder, two-time model. Act types
would fix it if they individuated the holders (an instance of THM4).]*

**81.THM2 (`twins_not_separated`) [general].** No criterion computed from slices separates later
holders with identical slices. ✓L

**81.THM3 (`private_memory_unique`, `public_memory_total`) [model].** ✓L
- Private memory admits only the given identification.
- After full disclosure, memory relates every earlier holder to every later one.

**81.THM4 (`core_determines`) [general; elementary].** A preserved slice feature that is injective at
the later time admits at most one identification. ✓L

**81.THM5 (`plurality_underdetermined`, `guarantee_depends_on_description`, `ia_depends_on_count`,
`agr_two_iff_merged`) [model; general].** ✓L
- One tree, one joint partition, three IA descriptions: (fst, snd), (fst, xor), and one agent.
- What a single agent can guarantee differs between them.
- Perfectly correlated agents violate IA, while the same tree as one agent satisfies it.
- Agreement survives merging two wills into their intersection (immediate). What does not survive
  is the classification of failure: disagreement between two parties vs incoherence of one.

**81.PHIL1 (verdict on P6).**
- Not derivable as a theory-wide definition from (a)–(d) (CEX2, THM2; fission, 08 T5, informally).
- Idle for agreement at a time and for endurance (THM1).
- A genuine primitive for the **attributional** layer: breach, keeping, entitlement (60), and record
  trust (63). That last item is argued: re-identification permutes 63's per-agent records.
- Derivable in subclasses with a uniquely matching criterion (THM3, THM4), which excludes disclosure,
  twins and fission.

**81.PHIL2 (the disclosure tension).** See summary.

**81.PHIL3 (08.OPEN7, immutable core).**
- An injective preserved core suffices (THM4). Without one, slice criteria fail on twins (THM2).
- **Origin cannot be the core in the tree.** The past up to a moment is shared by every holder there,
  and "**my** past choice" reintroduces the index. This makes 08 §9c's circularity precise.
- So a non-circular derivation of persistence needs an individuating, unchanging slice feature.
  Private memory supplies one only until disclosure.

**81.ARG1 (plurality belongs with P2).** At a moment, several parties are supplied by P2's
**indexed** family of partitions, not by the tree (THM5). So the plurality half of P6 is part of P2.
The persistence half is what remains, and it is primitive only for attribution.

*Standing check.*
- **By construction:** CEX1.
- **Immediate:** `agr_relabel`, `agr_two_iff_merged`.
- **Elementary:** THM4.
- **Scope:** a two-time toy rather than `DTree`. The per-time bijection assumes equal numbers of
  holders, so fission and fusion fall outside it (81.OPEN1).

**81.OPEN1.** Fission and fusion: re-identification by relations rather than bijections. What
replaces "breach" when one earlier holder has two successors?
*[REV at 107 (label corrected by 109.REV10): investigated in 107. Joining and leaving need only a presence record (derived; *109.REV1: the presence record is itself a new conditional datum*); splitting and merging need a succession relation and, at splits only (*110.REV3: among total heir rules; with extinction, at every succession*), an heir rule (independent extension; the bijective case recovers this note). After a split, breach is relative to the heir rule (107.THM6b; *109.REV10: read 107.CEX5′*).]*

*[REV 94.REV2: THM1's "idle for agreement" holds for the whole group in a fixed population only;
for subgroups it fails (`Challenge.pair_endures_not_persistence_free`).]*
