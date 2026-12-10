# 72 — When many obligations can all be met (67.OPEN3)

*Stage 72. Date: 2026-12-10. Structural question on the normative side. Lean:
`ObligationFamilies.lean` (layer 2).*

## Plain-language summary

Give many people obligations. Each obligation says which joint outcomes are acceptable. When can
they **all** be met at once?

**It is the same question as agreement.** "Some outcome meets every obligation" has exactly the
form of stage 09's "some outcome lies in every will". So everything the log proved about local vs
collective agreement (28, 41, 61) holds for obligations unchanged. Nothing new is needed.

What decides the matter is **what the obligations are about**, not where they come from:
- If each obligation concerns **only the obliged person's own act** ("you must tell the truth"),
  then the obligations can all be met whenever each can be met on its own (72.THM2).
- If obligations **relate** people's acts ("you two must act alike", "you two must differ"), any
  two may be compatible while all three are not (72.THM3). A collective conflict appears that no
  pair shows.

**Source does not matter here.** Promises (T_S) can relate people's acts ("I'll do what you do"),
and independent obligations (T_N) can be self-regarding. So the result holds under both views. It
neither favours nor needs either.

---

**72.DEF1.** A family of obligations O : sources → sets of joint outcomes is **jointly satisfiable**
if ⋂ O ≠ ∅.

**72.THM1 (`jointly_iff_agreement`) [general].** Joint satisfiability = agreement (09.DEF1) of the
same family read as wills. ✓L (definitional)

**72.THM2 (`self_regarding_jointly`) [general].** If each obligation constrains only the obliged
party's own act and each is individually satisfiable, the family is jointly satisfiable. ✓L
(Uses the axiom of choice for infinitely many parties.)

**72.THM3 (`relational_triangle`) [model].** Three relational obligations on three binary acts:
every two are jointly satisfiable, all three are not. ✓L (28.THM2 read as obligations.)

**72.COR1 (transfer) [general].** Since the notion is the same, the following apply unchanged:
- 28/41's hypergraph conditions for when local satisfiability implies collective;
- 61's embedding of every cyclic pattern;
- 58.THM7's "jointly keepable iff every plan is realisable" (for obligations on plans in a tree).

Obligations are not wills. The transfer is of the **set-theoretic** structure only. The
interpretation (who is bound, who is entitled) does not transfer.

**72.ARG1 (scaling and local vs collective).**
- Self-regarding obligations scale trivially: n parties are fine iff each party is.
- Relational ones need the whole pattern of relations. Whether pairwise compatibility suffices
  depends on the shape of that pattern (28, 41), not on the number of parties.

**72.ARG2 (T_S / T_N).**
- The source of an obligation (67.DEF2) and its **scope** (self-regarding vs relational) are
  independent dimensions.
- Collective conflict depends only on scope.
- 67.THM3's dilemma (a promise against an independent obligation, for one party) is the one-party
  case. 72 adds the many-party case.

*Standing check.*
- **Free:** the obligations (as sets).
- **Derived:** joint satisfiability.
- **Non-vacuity:** THM3's pairwise witnesses are explicit.
