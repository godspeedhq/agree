# 66 — Networks of conditional covenants (65.OPEN1)

*Stage 66. Date: 2026-12-10. User's plan, step 2, with step 3 (does it compose with the structural
core?). Obligations and performance only.*

## Plain-language summary

Stage 65 looked at a ring of promises, each conditional on the one before. Now take **any** network,
of any size, even infinitely many people:
- each person's commitment depends on a set of others ("I'm bound if all of them keep theirs");
- or the commitment is unconditional;
- everyone acts exactly as bound.

*[REV 74.REV13] Throughout: "someone else in the set" should read "someone in the set, possibly
themselves" (`SelfSupporting` allows self-dependence), and every result assumes each acts exactly as
bound.*

**1. When is the outcome settled?** "Everyone keeps" is always a consistent state. It is the **only**
one exactly when there is no **self-supporting group**. A self-supporting group is a set of
conditional members, each of whom depends on someone else in the set (66.THM1). Such a group can
collapse together: each is released because another in the group did not keep. Nothing outside the
group forces them back.

*Example.* Ann's promise depends on Ben's, and Ben's on Ann's. Cara is unconditional, and Dan
depends on Cara. Ann and Ben form a self-supporting group, so the network is not settled. Ann and
Ben may both keep or both not keep, while Cara and Dan keep either way. If Ann's promise also
depended on Cara and not on Ben, there would be no self-supporting group, and everyone would have to
keep.

**2. Who is forced to keep?** Exactly the people whose commitments trace back, through conditions
that are all met, to unconditional members *[REV 74.REV11: or whose conditions are vacuous]*. That set is the least consistent state, and it is
contained in every consistent state (66.THM2).

This is the obligation-level form of stage 08's finding that mutual reference needs an anchor.
Self-supporting groups are the networks' "mutual reference". Unconditional members are their
anchors (in 08's sense).

*Standing check (64.ARG1).*
- **Free:** the dependency sets, and who is unconditional.
- **Derived:** the consistent states (fixed points).
- **Behavioural assumption:** each acts exactly as bound.

---

**66.DEF1.**
- Parties V (any set), each with a dependency set pred(v) ⊆ V and a flag uncond(v).
- **One step:** X ↦ {v : uncond(v) or pred(v) ⊆ X}.
- **Consistent state:** a set of performers equal to its step. A party performs iff it is bound.
- **Self-supporting group:** a non-empty S, all conditional, each v ∈ S with some u ∈ pred(v) ∩ S.

*Modelling choice:* "bound iff **all** in pred(v) perform" (conjunctive conditions). Disjunctive
conditions ("bound if any of them keeps") are not covered.

**66.THM1 (`determinate_iff`) [general, any cardinality].** "Everyone performs" is the only
consistent state iff there is no self-supporting group. ✓L
*Proof.*
- (⇐) If X is consistent and not everyone, the non-performers form a self-supporting group.
- (⇒) If S is self-supporting, then S's complement is closed under the step. So the least fixed point
  (Knaster–Tarski) misses S, and that least fixed point is a consistent state other than "everyone".

**66.THM2 (`forced_performers`) [general].** The least fixed point is consistent and is contained in
every consistent state. ✓L (`all_consistent`: "everyone performs" is consistent.)

**66.COR1.** 65.THM1–3 are the ring instances:
- a purely conditional ring is self-supporting;
- one unconditional member removes every self-supporting group.

**66.ARG1 (composition, step 3).**
- The result uses only commitments (P4a) and the act-as-bound rule. **No new structure.**
- It composes with 60.THM3: in a network with a self-supporting group, whether a member is bound can
  depend on unobserved non-performance inside the group, so a member can be released without knowing
  it.
- It composes with 58.THM7 only if each party's performance is **capable**: commitments that cannot
  be jointly honoured through the world (58.CEX3) break the act-as-bound rule.

**66.ARG2 (relation to earlier results).**
- 33.THM3–4 and 36.THM1 (intentions conditioned on knowledge) have the same shape: a strongly
  connected pattern of conditioning has the empty solution, and something outside must select.
- 66.THM1 states exactly when selection is needed. It is needed when some group is self-supporting.
  For finite networks, that means some cycle of mutual conditioning contains no unconditional member
  (standard; argued, not machine-checked).

**66.OPEN1.** *([REV] answered for finite dependency sets in 70 §1.)* Disjunctive and threshold conditions ("bound if at least k of them keep") give
non-monotone or different fixed-point structures. Which results survive?
