# 51 — Two decisions by the user

*Stage 51. Date: 2026-12-10.*

## Plain-language summary

Two open questions were matters of choice, not mathematics. The log had recorded them as the user's
to decide. The user has now decided both:
- **"Unity" (23.OPEN1).** Two notions are kept, each with its own name. **Unity** means only that
  the parties form a whole. **Aligned unity** means they form a whole and their wills are aligned. So
  two rivals bound into one contest have unity but not aligned unity.
- **Executive faithfulness (21.OPEN2)**, i.e. always acting within one's own will. It is **not**
  assumed in the core. A result that needs it states it as a hypothesis. So weakness of will,
  acting against one's own will, can still be represented.

The user also chose the next phase: **finish building in Lean** the remaining tables that are
stated only in words (notes 06, 08, 11).

---

## 1. Definitions adopted

**51.DEF1 (23.DEF5 refined; cited as 23.DEF2 before 56).** On a matter M:
- **unity**: distinct on M and forming a whole on M (23.DEF5, unchanged);
- **aligned unity**: unity, and the parties' wills on M are aligned (A_M ≠ ∅, will level, 39.DEF2).

23.THM2 (unity and agreement are independent) is about **unity**. By definition, aligned unity implies
agreement of wills. 23.THM2's row "unity without agreement" (a whole of opposition) is exactly
unity without aligned unity.

**51.ASM1 (status of executive faithfulness).** Executive faithfulness (21.REV2) is a **hypothesis**,
never a standing assumption. Results that use it say so.
- *Audit of existing uses:* the machine-checked results never assume it. Acts and wills are separate
  data in every Lean model (Freedoms, Outcome, Witness, Senses).
- *Informal uses:* any result in the log that silently identifies "i's act fits i's will" with "i
  acted" is to be read with the hypothesis added. 21.REV2 already flags this.

## 2. Revisions

- **51.REV1 (of 23.OPEN1, 23 §3):** decided as DEF1.
- **51.REV2 (of 21.OPEN2):** decided as ASM1.
- **21.OPEN1** (which words fit which dimensions) is settled for "unity" by DEF1. For the other words
  it stays as 23.REV1 left it: settled by properties, not by vocabulary.

## 3. Next phase

Build 06.CEX1–3, 08.CEX1 and 11.CEX1 in Lean (stage 52 onwards).
