# 88 — One will held jointly, or the overlap of many? Both, in one structure

*Stage 88. Date: 2026-12-11. The user's answer after 87 was to keep F-S (a joint will as its own
bearer) and F-I (shared will = overlap of individual wills) as separately identifiable models. The
user asked whether they fit inside one more general structure, and to separate divergence, error,
breach and legitimate revision. Work by an independent research agent; I scrutinised it before
admitting it. Lean: `JointWill.lean` (layer 2). Models are two-party with Bool acts.*

## Plain-language summary

**One structure holds both.** *[REV 91.REV1: only partly. The emergent W is always an intersection of past individual wills, so
under role-restricted wills (I1/I2) it is a rectangle and can never be a linking will such as "we
match". The structure contains F-S in its **persistent** (hysteretic) form, not in its **linking**
form. Linking F-S lives only in the static `Mixed` structure with a free W.]* Picture a group with a joint will W (what "we" will) and each member's
own will Lᵢ, at every time. The group can **revise** W together. When it does, W is reset to what
everyone currently accepts. Between revisions, W stays as it was.

- **F-I is the special case** where the group revises at every moment. Then W is always just the
  current overlap (88.THM5).
- **F-S shows up when revisions are occasional.** W formed from the members' wills, and it **persists**
  when those wills change (88.THM4). Two groups whose members now will exactly the same things can
  have different joint wills, because their histories differ (88.CEX2). In that sense the joint will
  is **not reducible to the current overlap**.
- **The two coincide exactly when** the overlap changes only at the moments the group revises
  (88.THM5).
- **Taking part does not cost a member their agency or identity.**
  - *[REV 91.REV15: shown with W = everything, outside
    the pure-participation case Ident; under Ident a member cannot change without diverging. "Identity" is
    argued.]* A member can change their own will. That alters the overlap but not W, and W survives the dissent
    (88.THM6).
  - Linking costs a member only **conditional** freedom: what they may do once the other's act is
    fixed (88.THM3). It costs neither freedom of will nor overall freedom of act. *[REV 91.REV10: overall freedom
    shown only for "we do the same" (CEX1).]*
  - The joint will needs no account of who is who over time. Saying **who** departed from it does
    (88.THM7; 81).
- **A caveat on how far this goes.** The joint will is a function of the members' will **history**
  plus the record of joint revisions. So it is irreducible to the *current* overlap, but not to
  overlap altogether. Two things would make the residue genuinely F-S: the revision record being
  itself joint content (12.THM7), or W at formation not being the overlap. Neither is modelled.
  **Both roots are kept.**

**Divergence, error, breach and legitimate revision are four different things (88.CEX3).**
- **Divergence:** a member's will differs from W. Nothing more.
- **Error:** departing from a W that has **standing**, meaning established authority or correctness.
  Without standing, departure is mere divergence.
- **Breach:** failing an applicable **commitment** (or obligation). It is independent of departure
  from W, in both directions. One can breach without departing at all, by narrowing a commitment to
  exactly W (88.CEX4).
- **Legitimate revision:** changing one's will without breach (T_S), and also without violating any
  independent obligation (T_N). It is compatible with error: a revision can be legitimate yet depart
  from a W with standing.
- **Under F-I alone, no one can ever depart from the shared will,** since the overlap is inside
  everyone's will (88.THM8). Departure, and hence error, needs a W that is not the current overlap.
  "Departure from an overlap" makes sense only over time, as departure from a **past** overlap. That
  is breach only if one committed to it (88.CEX5).

**One argued point (88.PHIL1).** Under T_S, suppose W's standing over a member comes only from that
member's own commitment to defer. Then error collapses into breach. Error stays distinct from breach
only if the standing is correctness (T_N(good)) or authority not created by the member's commitment
(T_N(obl), or 89's prior acceptance of a procedure).

---

**88.DEF1.**
- `Mixed`: W ⊆ X together with Lᵢ ⊆ X.
- The relations on it:
  - `FI`: W = ⋂Lᵢ;
  - `Ident`: Lᵢ = W;
  - `Frame`: Lᵢ ⊆ W;
  - `Choice`: W ⊆ Lᵢ.
- `condA W b`: A's freedom given B's act b.

**88.DEF2 (emergent joint will).**
- `Wof L c`: W(0) = ⋂L(0).
- W(t+1) = ⋂L(t+1) if there is a joint revision at t (c t), and W(t+1) = W(t) otherwise.
- *Free:* L, c. *Derived:* W.

**88.DEF3 (the record).** `Rec` = (L, c, standing, K, O): standing is W's authority or correctness;
K i t is an applicable commitment (T_S); O i t is an independent requirement (T_N(obl)). The derived
notions are:
- `Diverges`: Lᵢ ≠ W.
- `Departs`: W ⊄ Lᵢ.
- `Error`: standing ∧ Departs.
- `Breach`: K i t ⊄ Lᵢ(t+1).
- `LegitS`: the will changes ∧ ¬Breach.
- `LegitN`: LegitS ∧ O i t ⊆ Lᵢ(t+1).

*Free:* standing, K, O.

**88.THM1 (`ident_FI`, `FI_choice`, `lattice_strict`).** ✓L
- Ident ⇒ FI ⇒ Choice, given at least one party.
- Both inclusions are strict.
- Frame does not imply Choice.

The implications are immediate; the witnesses are models.

**88.THM2 (`fi_to_mixed`, `fs_to_fi`) [immediate; 12.THM5].** With joint-content wills, each model
embeds in the other at a time. ✓L

**88.THM3 (`rect_iff_product`, `rect_iff_condFree`) [general, two parties].** ✓L
- W comes from role wills iff it is a rectangle (12.THM4, now machine-checked).
- It is a rectangle iff conditional freedom equals overall freedom.
- So linkage is exactly a loss of conditional freedom.

**88.CEX1 (`diag_freedom`) [model].** "We do the same" gives full overall freedom and no conditional
freedom. It is symmetric under swapping the parties, so W does not individuate them: their
distinctness comes from P2. ✓L

**88.THM4 (`emergent_start`, `emergent_persists`, `Wof_local`) [general].** ✓L
- W starts as the overlap.
- W is fixed between revisions.
- W at t depends only on the past.

**88.CEX2 (`hysteresis_padoa`, `not_function_of_current`) [model; W derived].** The same current
profile and the same revision record give different W, and W ≠ the current overlap. ✓L

**88.THM5 (`fi_special`, `collapse_iff`, `collapse_can_hold_and_fail`) [general].** ✓L
- Revising at every step gives F-I.
- W = ⋂L at all times iff the overlap changes only at revisions.
- The condition can hold and can fail.

**88.THM6 (`agency_kept`) [model].** A member alone changes their will; the overlap changes, W does
not, and the member departs from W. ✓L

**88.THM7 (`Wof_relabel`, `departure_needs_identity`).** ✓L
- W is invariant under re-identification of holders (general).
- Who departs is not invariant (model).

**88.THM8 (`departs_diverges`, `fi_no_departure`, `ov_subset`).** ✓L
- Departure implies divergence (immediate).
- Under F-I, no one departs.

**88.THM9 (`legitS_iff`) [immediate].** Under T_S, legitimate revision is change without breach. ✓L

**88.CEX3 (`four_way`) [model; by construction in standing, K, O].** ✓L One will history, so W is
fixed throughout, and only standing, K and O vary. The four cases are:
- bare divergence;
- error without breach;
- breach without error;
- a revision that is legitimate under T_S but not under T_N.

(f): party 0 does not diverge.

**88.CEX4 (`breach_without_departure`) [model].** Narrowing a non-narrowing commitment (58) down to
exactly W is a breach with no departure. ✓L

**88.CEX5 (`overlap_departure`) [model].** Departure from a past overlap is mere divergence without a
commitment, and breach with one (13.THM3). ✓L

**88.PHIL1.** See the summary. It is argued, not proved.

**88.PHIL2 (equivalence map).**
- **Equivalent:** at a time with joint-content wills (THM2), and over time iff the overlap changes
  only at revisions (THM5).
- **F-S strictly richer:** with role-restricted wills (THM3), with hysteresis (CEX2), and under
  dissent (THM6).
- F-I does not embed F-S in those cases.*[REV 91.REV1: for the emergent W this is
  false in the role-restricted case, since emergent W never links there. Over time with histories, F-I
  with a lag recovers emergent W (`Wof_local`). "Does not embed" holds for static `Mixed` with a free
  W only.]* Both roots are retained, as the user asked.

*Standing check.*
- **Immediate:** THM2, THM9, `departs_diverges`.
- **By construction:** CEX3. Its value is that W and the wills are held fixed while the
  classification changes.
- **Substance:** THM3, THM5, CEX2, THM6, THM8, CEX4.
- **(f):** collapse can hold and fail; party 0 does not diverge.
- **Not modelled:**
  - revision to an inner W ⊊ ⋂L;
  - formation other than from the overlap;
  - entry and exit;
  - total dissent (Lᵢ ∩ W = ∅).

**88.OPEN1.** Revision rules beyond "reset to the current overlap", such as selecting within it
(17 M2) or a procedure (89). Under which rules is W genuinely irreducible to the will history and the
revision record?

*[REV 92.CEX5: a dynamic route to a linking joint will exists when revision is by a chooser's free
selection within the overlap (a power over joint outcomes); linking enters through the choice.]*
