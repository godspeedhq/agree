# 68 — The layers of the theory, and checking that they compose

*Stage 68. Date: 2026-12-10. The user's instruction after 66: distinguish foundational mathematics,
derived properties, optional extensions, specialised models and philosophical observations;
investigate whether the components can be understood, verified and composed independently.*

## Plain-language summary

The investigation has grown. Not everything in it belongs in the core. This stage sorts it into five
layers:

| Layer | What it is | Examples |
|---|---|---|
| **0. Foundational** | the basic structures everything else uses | choices and histories, information, wills, overlapping groups |
| **1. Derived** | results that follow from the foundations alone | common knowledge, roles, leaders, cyclic patterns, limit splits |
| **2. Optional extensions** | further structure, added only when wanted | commitment over time, trust, obligations (T_S, and T_N with independent obligations) |
| **3. Specialised models** | particular models built to test or separate notions | the messengers, the "fairly sure" threshold, the rebuilt tables |
| **4. Philosophical observations** | readings, not mathematics | everything tagged [PHIL] or [LING], including the Scripture work |

**Checks that are now automatic:**
1. **No foundational or derived piece depends on an extension or a model.** A script checks this for
   every Lean module (`lean/scripts/layer_check.py`). So the core's guarantees hold whether or not
   the trust or obligation layers are used.
2. **Where an extension re-states a core notion, the two are proved equal.** For example, the trust
   stage's "knows" is the core's "knows", and the commitment stage's "agreement" is the core's
   agreement set being non-empty (`Bridges.lean`). So results proved in an extension really are
   about the core notions.

**Finding.** Most Lean modules are self-contained: each states what it needs. That keeps them
independently checkable, but it means notions are duplicated. The bridges now connect the
duplicates that matter to the normative layer. Other duplicates remain unconnected (68.OPEN1).

---

## 1. The layer map

**68.DEF1 (layers).**
- **Layer 0, foundational:** P1a/P1b (tree, time), P2 (choice), P3 (information), P4a (will), P4b
  (evaluation), P5 (propositions), with the conditions A1–A12 (DEPENDENCIES §1–2).
  - Lean: `Kernel`, `Knowledge`, `Profiles`, `Gluing`, `Tree`, `Primitives`.
- **Layer 1, derived** (no new primitive):
  - agreement senses, difference-making, roles, common knowledge and belief, local vs collective
    agreement, the cyclic gadgets and embedding, infinite chains, limit splits;
  - Lean: `Common`, `Belief`, `Roles`, `Identity`, `Deference`, `Boundaries`, `Restraint`, `Outcome`,
    `Cyclic`, `Embedding`, `Infinite`, `Limits`.
  - *[REV 74.REV1] `Restraint` adds commitment, a primitive shown not definable there; it moves to layer 2.
    `Chains` (71) is a re-formalisation of P1/P2, not yet bridged to `Tree` (71.OPEN2) *[REV 83.REV13:
    bridged in 77; since `Tree` is an instance of `Chains`, `Chains` moves to layer 0]*, kept in layer 1
    on that understanding. See 74 for the current assignment.*
- **Layer 2, optional extensions** (extra structure or bridge principles, each conservative):
  *[REV 74.REV9] "each conservative" holds only for extensions without bridge principles (ARG1 below).*
  - commitment over time (58); trust, reliance and breach (60, 63); covenant networks (65–66); T_S/T_N
    obligations (67);
  - P4ˢ (shared wills) belongs here too: it is interpretation-dependent (19, 22);
  - Lean: `Commitment`, `Normative`, `Trust`, `Obligation`.
- **Layer 3, specialised models:**
  - the messenger channel (46), p-belief thresholds (49), the rebuilt independence tables (43–45,
    48, 52–54), the five freedoms (34);
  - Lean: `Messenger`, `PBelief`, `Perfections`, `Levels`, `Senses`, `Direction`, `Source`,
    `Witness`, `Freedoms`.
- **Layer 4, philosophical observations:** [PHIL], [LING] and the Scripture stages (03–08, 59).
  These are not mathematics and are never premises.
- **Integration (Lean only):** `Bridges`.

**68.DEF2 (the composition rule).** A module may import only modules of the same or a lower layer.

**68.THM1 (`layer_check.py`) [checked by script].** *[REV 74.REV1] The check is import-only: a module that
re-introduces a primitive without importing anything passes trivially. The script's layer 4
("integration") is not the notes' layer 4 (philosophy).* *([REV] 37 modules after 71: Persons, Unformed, Chains in layer 1; Threshold, Reputation in layer 2.)* All 32 Lean modules are assigned a layer, and no
module imports from a higher layer.

**68.THM2 (`Bridges.lean`) [✓L].**
- `normative_knows_eq`: 60's knowledge = 27's knowledge.
- `commitment_agr_eq`: 58's agreement = 09.DEF1's agreement set being non-empty.
- `no_knowledge_of_free_choice_core`: 60.THM1 for the core knowledge operator.
- `covenant_endures_core`: 58.THM1 for the core agreement set.
- `ts_network`: under T_S, 67.THM5 reduces to 66.THM1.

## 2. What the layering shows

**68.ARG1 (why extensions cannot break the core).** Two reasons:
- **Lean modules:** an extension adds definitions and theorems but never changes an imported
  definition. The layer rule then guarantees that no foundational or derived theorem depends on one.
- **Logically:** an extension that adds a component with no axioms linking it to the old vocabulary
  is conservative (67 §3(f)). An extension **with** bridge principles (compliance, priority,
  recognition) can add consequences in the old vocabulary. Each such result must name its bridge
  principle. 67 does so.

**68.ARG2 (what belongs in the core).** By the user's criterion ("not every interesting discovery
belongs in the core"), the core is layers 0 and 1. The candidate list of fundamental structures of
agreement, as the log now stands:
1. **overlap of wills** (agreement as non-empty intersection), anonymous and n-party (09);
2. **local vs collective:** the hypergraph condition (28, 41, 61);
3. **choice in branching time and independence of agents** (14, 32, 38, 50, 62);
4. **information:** knowledge, common knowledge and its sources (27, 33, 36, 43, 46);
5. **will vs evaluation** as two roles of one material (20, 25);
6. **difference-making and its symmetry constraints** (09, 39, 40, 55).

Everything else is derived, optional or a specialised model.

This is a description, not a declaration of a stable core (DEPENDENCIES §10 stands).

## 3. Open

- **68.OPEN1 (consolidation).** Duplicated notions remain unconnected, for example:
  - agreement in `Senses`, `Levels`, `Perfections`;
  - the tree of `Limits` (partial orders) vs `Tree` (inductive);
  - `Infinite`'s paths.

  Each should either import the core definition or have a bridge lemma.
- **68.OPEN2 (the tree, twice).** *([REV] answered in 77, given no dead ends.)* `Tree.lean` uses inductive finite trees; `Limits.lean` uses partial
  orders. A bridge showing that the inductive trees embed as partial-order trees satisfying 14.DEF1
  would let 32's theorems and 62's be read as one theory. This connects to the maximal-chain work in
  progress.
