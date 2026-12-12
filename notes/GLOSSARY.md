# Glossary of terms and notation

Maintained alongside the research log. Each entry gives a plain meaning, the notation and, where
possible, a small example. The stage where a term was introduced is in brackets.

## Basic notation

| Symbol | Read as | Meaning and example |
|---|---|---|
| {a, b, c} | "the set containing a, b, c" | A collection, where order and repetition don't matter. {red, green} = {green, red}. |
| x ∈ A | "x is in A" | Membership. red ∈ {red, green}. |
| A ⊆ B | "A is a subset of B" | Everything in A is also in B. {red} ⊆ {red, green}. |
| A ⊊ B | "A is a proper subset of B" | A ⊆ B and B has something A lacks. |
| A ∩ B | "A intersect B" | What is in both. {1,2} ∩ {2,3} = {2}. |
| ⋂𝓛 | "the intersection of the family 𝓛" | What is in *every* set of the family 𝓛. |
| ∅ | "the empty set" | The set with nothing in it. |
| A × B, ∏ | "product" | All pairs (or tuples) with one part from each set. {0,1} × {x,y} = {(0,x),(0,y),(1,x),(1,y)}. |
| f : A → B | "f is a function from A to B" | A rule giving exactly one output in B for each input in A. s : {red, amber, green} → {stop, wait, go}. |
| f ∘ g | "f after g" | Composition: first apply g, then f. |
| ∀, ∃ | "for all", "there exists" | Quantifiers. |
| ⇒, ⇔, iff | "implies", "if and only if" | Logical connectives. "A iff B" means each implies the other. |
| ∎ | "end of proof" | |
| ℝ | "the real numbers" | Ordinary numbers on a line, such as 0, −1.5, π. |
| argmax | "the argument that maximises" | The option(s) with the highest score. argmax of {x: 3, y: 5} is y. |

## Concepts

**Anchor** [08] — An input that is not itself another party's choice. Without one, "I choose what you
choose and you choose what I choose" settles nothing (08.THM1). *Example:* two friends who will each
"go wherever the other goes" need a fixed point such as "unless one names a place", or they never
move.

**Automorphism; rigid** [08] — An automorphism is a relabelling of the entities that leaves every
property and relation unchanged. A structure is *rigid* if no relabelling except "do nothing" works.
*Example:* two identical twins standing side by side can be swapped without changing anything, so the
structure is not rigid. If one is the other's teacher, swapping changes who teaches whom, so it is
rigid.

**Bijection; one-to-one** [01] — A function is *one-to-one* (injective) if different inputs give
different outputs. A *bijection* pairs two sets off exactly.

**Branching structure; history** [08] — A tree of moments. Each branch, called a *history*, is one way
things could go. At each moment each agent's options are marked (its *choice partition*), as is what it
can and cannot tell apart (its *information partition*). This is the setting of stit theory.

**Choice partition** [08] — At a moment, the possible futures are grouped by an agent's available
choices. Picking a choice narrows the future to one group; others and chance decide which history
within the group occurs.

**Co-determined** [01] — Entities whose responses each fully reveal the others' (equal kernels).
*Example:* a traffic light's word ("stop/wait/go") and a driver's action ("halt/slow/move").

**Common prior** [06] — A shared probability assignment over scenarios.

**Compatibility** [00, 01] — Positions that could all be true together. *Example:* "not both p and q",
"p" and "q" are pairwise compatible but not jointly compatible.

**Compliance** [08] — An act lying inside another's will (condition G1 only). Not yet genuine
agreement; see *genuine agreement*.

**Contingent / necessary** [02] — Contingent: true but could have been otherwise. Necessary: true in
every possibility under consideration.

**Counterfactual; counterpossible** [00, 04] — A counterfactual asks what *would* have happened had
things been different. A counterpossible asks about a situation that is *not possible* in the model.

**Equivalence relation; partition** [01] — A way of grouping things that is reflexive, symmetric and
transitive. It splits a set into non-overlapping groups (a *partition*). *Example:* grouping days by
weekday.

**Execution, origin, authorisation** [08] — Three senses of "source". *Execution*: who does it.
*Origin*: whose earlier choice made the difference. *Authorisation*: whose will permits it.
*Example:* a soldier fires (execution) on a general's order (origin) under a law (authorisation).

**Extensional** [02] — Two mathematical objects with the same content are the same object. Two functions
that give the same output for every input are one function.

**Factive** [05] — Knowledge is factive: you cannot know something false. Belief is not factive.

**Fixed point** [04, 06, 08] — A value left unchanged by a rule. "Choose what the other chooses" has
every common choice as a fixed point.

**Genuine agreement in act** [08] — Compliance (G1) plus agency (G2), tracking the other's choice (G3),
awareness (G4) and absence of duress (G5).

**Kernel** [01] — The record of which circumstances an entity treats alike. A finer kernel means it
discerns more.

**Lexicographic** [04] — Ranking by a first criterion, using a second only to break ties, as in
dictionary order.

**Modal** [02] — Concerning possibility and necessity: what *could* or *must* be.

**Monotone** [07] — Only ever growing, or only ever shrinking. Under perfect recall, knowledge is
monotone.

**Perfect recall** [07] — An agent never forgets what it has observed.

**Positive affine transformation** [06] — Rescaling a score by a·u + c with a > 0. It changes the units,
not the ranking or attitudes to risk. *Example:* Celsius to Fahrenheit.

**Preorder; partial order** [01, 03] — A preorder is a reflexive, transitive comparison in which two
different things may tie. A partial order also forbids ties between different things.

**Agreement set; selection; coordination** [09] — The agreement set is what every party's will
admits. Selection picks one outcome from it; coordination is how separate acts land on that outcome.
*Example:* Ann admits {Italian, Thai} and Ben {Thai, Greek}. The agreement set is {Thai}, so there is
nothing to select.

**Difference-maker; leader** [09] — A party is a difference-maker if changing its will could change
the result. A leader on a matter is the *only* difference-maker. *Example:* if Ben simply adopts
whatever Ann wants, only Ann's will matters, so Ann leads.

**Effective authority** [09] — In a consensus where each person averages others' views with fixed
weights, the share of the final view that comes from each person. It is set by how much others
listen to that person. Nobody assigns it.

**Genuine following vs genuine joint agreement** [08, 09] — Following (G1–G5): one party's act fits
and tracks another's will. Joint agreement (J1–J5): the outcome fits *everyone's* will and responds to
each.

**Direction, rank, authority, leadership** [09, 10] — Direction: a relation that runs one way
(giving). Rank: one is greater than another. Authority: one has committed to keep its will within
another's. Leadership: one is the only party whose will makes a difference. Most of these do not imply
one another (10.CEX1). *Example:* A leads on cooking and B on travel. There is leadership, but no rank.

**Discernibility: absolute, relative, weak** [10] — Absolute: some property holds of one and not the
other. Relative: some relation runs from one to the other but not back. Weak: some relation that
nothing bears to itself holds between them. *Example:* two points one metre apart are weakly
discernible. "Is one metre from" shows there are two, but not which is which.

**Default; abstention; deferral** [10] — The default is what happens when no choice is made; time
always moves on. Abstention is choosing the default. Deferral is keeping the choice open for later.
*Example:* not deciding where to eat until the restaurants close means the default (eating at home)
happens.

**Resolute rule** [10] — A rule that always picks exactly one real option. It cannot also treat all
parties alike and all options alike (10.THM8).

**Levels of joint agreement K1–K5** [11] — K1: agree on an outcome. K2: act together intentionally.
K3: commit to preserve the agreement (a: not narrowing one's will; b: doing one's part; c: securing the
joint outcome). K4: support one another (a: help with the shared task; b: care for the other as a
person). K5: act to preserve the relationship. *Example:* chess players have K2 but not K4a.

**Agreement pattern; simplicial complex** [11] — The list of sub-groups that can find a common
outcome. If a group agrees, so does every smaller part of it; a family with that property is a
simplicial complex. *Example:* Ann {Italian, Thai}, Ben {Thai, Greek}, Cat {Italian, Greek}. Every
pair agrees and the three do not, so the pattern is a "hollow triangle".

**Helly's theorem** [11] — If wills are ranges on one scale, agreement of every pair gives agreement of
all. On d scales, with "convex" wills, every d + 1 must be checked.

**Veto player** [11] — Someone who can block agreement alone. When agreement is the overlap of
individual wills, everyone is one.

**Shared will W; projection; conditional expression** [12] — A shared will is a will over joint
outcomes, taken as basic. A participant's *projection* is what it asks of that participant alone, which
loses information. A participant's *conditional expression* is what it asks of that participant given
what the others do, from which the whole can be recovered. *Example:* W = "both at the beach or both
in the park". Ann's projection is {beach, park}. Her conditional expression is "beach if Ben is at the
beach, park if Ben is in the park".

**Rectangle (product set)** [12] — A joint will that is just "Ann: any of these; Ben: any of those",
with no linking. Wills about one's own part alone can only build rectangles.

**Intervention; common source** [12] — An intervention asks "what if this one thing alone had been
different?". Wills that always coincide may do so because one copies the other, because each copies
the other, or because both come from a common source. Interventions tell these apart.

**Change rule** [12] — Who can alter a will. An overlap of individual wills can be destroyed by anyone.
A shared will with a joint change rule can be changed only together.

**Divergence vs breach** [13] — When an agreement ends because someone changes their will: if they
had promised not to, it is a breach; if not, it is a divergence. *Example:* a friend who goes off Thai
food has diverged. A friend who promised to come and then doesn't has breached.

**P-JAct (perfect joint agreement in act)** [13] — In every situation the joint outcome fits everyone's
will, and the conditions for genuine joint agreement hold. The parties' acts may differ: one sends,
the other goes.

**Moment; history; choice cell** [14] — A moment is a point in the tree of possible times. A history is
one complete path through the tree. A choice cell is the bundle of histories still open after an agent
makes one particular choice at a moment.

**Independence of agents (IA)** [08, 14] — Whatever each agent chooses at a moment, the combination is
possible. No one's choice makes another's option impossible. *Example:* if Ann can turn left or right
and Ben can stop or go, all four combinations can happen.

**Act type** [14] — A label saying what kind of act a choice is, so that "the same act at two different
moments" makes sense.

**Strategy** [14] — A plan: what an agent will choose at each moment it might face.

**Contested vs non-interfering matter** [15] — A matter is contested if some combination of the
available choices would conflict, and non-interfering if none would. Under independence, only
non-interfering agreement in act cannot fail (15.THM2). *Example:* one person picks the colour and the
other the shape, which is non-interfering. Two people picking the same restaurant independently is
contested.

**Label-equivalent moments** [15] — Two different moments at which everyone's wills, knowledge,
commitments and trust are the same.

**Cross-responsiveness (J3′)** [16] — Each party's will makes a difference to some other party's act.
*Example:* picnickers who all run for the same shelter lack it. Friends who pick a restaurant by talking
have it.

**Self-origination (J6)** [16] — A party's will is not secretly set by someone else, bypassing that
party's own choices. It comes in three strengths (16.DEF2). The strongest also rules out a shared will
unless "we chose" counts as "I chose".

**Common knowledge** [05, 16] — Each knows, each knows the other knows, and so on without end. It is
needed for guaranteed coordination when people must act at the same moment over an unreliable channel,
but not for agreement as such.

**Frame vs choice (shared will)** [17] — In a frame, each individual will stays within the shared will.
In a choice, the shared will is a joint pick from what everyone accepts.

**Dissent dilemma** [17] — If a member can dissent from a shared will, either it can leave alone (a
veto), or it is held to a will it rejects.

**Gluing; frustrated triangle; divided loyalty** [17] — Shared wills of overlapping sub-groups glue if
one outcome satisfies them all. "Ann and Ben do the same; Ben and Cat do the same; Cat and Ann do
differently" does not glue, though any two of these wills can be satisfied together. Ben may be pulled
two ways at once.

**Buridan's ass** [17] — A single agent equally content with two options cannot pick one without
favouring it. Tie-breaking is not a problem that comes from plurality.

**Acyclic pattern of overlaps** [18] — Sub-groups whose overlaps form no loop, for example AB, BC, CD
but not AB, BC, AC. For such patterns, shared wills that agree on every overlap always combine.

**We-attitude; joint content** [12, 19] — An individual's will about the group ("I will that we go
to the beach"). If such attitudes are allowed, and two further choices are made, the individual-first
and shared-first theories say the same things in different words (19.THM4).

**JC, JO, DW** [19] — The three choices that decide whether "one will" differs from individual wills.
JC: may attitudes be about us? JO: does choosing together count as choosing for oneself? DW: is a
disagreement about "our" will a disagreement of will, or a mistake?

**Costly restraint vs generous admission** [08, 20] — Costly restraint means willing an option while
excluding one you prefer, such as keeping a promise you would rather break. Generous admission means
accepting options you don't rank highest. Only the second can be expressed if a will is just "the
options ranked high enough".

**Two roles: preference and will** [20] — Preference is what one ranks higher. Will is what one accepts
and does. A ranking is a nested list of acceptable sets, so both roles are built from the same
material.

**Five freedoms** [21] — Freedom in act (could do otherwise); in preference (could prefer otherwise);
in will, alone (could change one's will by oneself); in will, together (the group could change its
will); open (able to change and not bound against it). They are independent of one another.

**Aligned unity** [51] — Unity (forming a whole) together with aligned wills. Plain "unity" does not require alignment (user's decision, 51).

**Executive faithfulness** [21] — Acting within one's own will. It is not supplied by the structure: it
is assumed, committed to, or left open, in which case acting against one's own will can be represented. Since 51 it is never a core assumption, only a stated hypothesis (user's decision).

**Interpretations I1–I6; triggers** [22] — The six consistent combinations of the JC, JO and DW
choices. Each choice makes a difference only when its trigger is present. JC needs acts that are
linked. JO needs a will made by group decision. DW needs participants able to hold different versions
of the shared will.

**Identity, coexistence, agreement, unity (on a matter)** [23] — Identity: no relevant distinction.
Coexistence: distinct, in a common world. Agreement: distinct, and accepting something in common.
Unity: distinct, and each carrying one coherent whole. These overlap. Unity and agreement are
independent: a perfect enemy forms a whole without agreement.

**Four senses of "could disagree"** [23] — Logical: their natures allow it. Practical: some possible
future reaches it. Epistemic: someone cannot rule it out. Agentive: someone could choose an act that
brings it about. Agentive implies practical, which implies logical. Epistemic is separate.

**Grounds of necessary agreement** [23] — Common content (both necessarily accept something);
non-interference (they choose separate things); linked options (one's choice removes the other's
option to clash).

**Party-neutral vs self-indexed content** [24] — Content is party-neutral if swapping the parties
leaves every outcome unchanged ("we eat Thai"). It is self-indexed if outcomes mention the parties ("I
get the cake"). Symmetric parties with self-indexed content need not agree.

**Machine-checked** [24] — Proved in the Lean 4 prototype (`lean/`) with no `sorry` and only Lean's
standard axioms. This status is separate from the claim tags, and does not replace them.

**Padoa pair (separating pair)** [25] — Two models that agree on some ingredients and differ on a
notion. One such pair proves that the notion cannot be defined from those ingredients.

**Material vs role** [25] — Knowledge, belief, will and evaluation are all built from sets of histories
(the material). They are told apart by the laws each obeys: factivity, refinement, nestedness, and
which side is at fault when attitude and world diverge (the role).

**Will-determination vs act-determination; facilitation** [26] — Will-determination: the outcome
follows a party's wishes (stage-09 leader). Act-determination: the outcome follows a party's act
(selection). Facilitation: a party's act makes the difference to whether the outcome is acceptable to
all, not to which acceptable outcome occurs. A referee drawing lots act-determines without
will-determining.

**Standing vs role** [26] — Equal standing: the arrangement treats all parties alike before roles are
assigned. Roles can still differ in every actual state.

**Sufficient knowledge** [27] — Enough to act acceptably in every situation one cannot rule out.
There may be several incomparable ways of knowing enough, and no least one.

**Witness vs determiner** [27] — A witness's report depends on the fact. A determiner's act brings the
fact about. Testimony gives a hearer knowledge only together with the hearer's knowledge of how the
report was produced.

**Distributed knowledge** [27] — What a group would know by pooling everything its members know. It can
exceed what any member knows.

**Local compatibility / local consistency / global existence / global consistency** [28] — LC: any
two groups' wills can be met together. LK: any two allow exactly the same options for their common
members. GE: some joint outcome satisfies every group. GK: every option any group accepts can be
completed to such a joint outcome. The database theorem of Beeri, Fagin, Maier and Yannakakis relates
LK and GK.

**Existence, discovery, realisation** [28] — That a joint outcome exists; that it can be found; that
the parties actually land in it. Acting separately is safe only when the agreeable set is a product.

**Non-narrowing commitment** [05, 58] — Never withdrawing an outcome one has accepted. If every party
keeps it, agreement once reached lasts; if agreement ends, someone narrowed.

**Fixed common outcome; cross-intersecting covenant** [58] — A fixed common outcome is one guaranteed in
advance to stay acceptable to all. Agreement of wills can last without one, if each party's possible
wills always meet the other's. An act relied on in advance needs one. (Called "anchor" in 58 before
64; renamed because **Anchor** [08] means something else.)

**Knowledge of a person** [59] — Knowing someone, as opposed to knowing that something is true. Not
expressible in the framework, which knows only facts; partly expressible as knowing answers to
questions about them (59.OPEN7).

**Self-consistency vs covenant** [59] — Two senses of commitment: keeping one's own will constant, and
restricting oneself so that another can safely rely. The log used one word for both (59.OPEN6).

**Entitlement; justified reliance; trust; trustworthiness** [60] — Entitled: the other promised *you*.
Justified: entitled and you know it. Trust: you expect them to perform. Trustworthy: they will in fact
perform. All four come apart, except that justified implies entitled.

**Acquaintance by disclosure** [69] — Knowing a person through that person's own act, not only knowing
facts about them. It can't be defined from what one can tell apart, but needs no new primitive.

**Busy chooser** [62, 71] — An infinite run of choices crowding down toward a moment with no first one.
Assume no backward branching, that histories not yet parted offer the same options (NC), and that every
split is someone's choice. Then every plan is carried out exactly when choices are independent at every
moment and there are no busy choosers.

**Collapsible / sustaining group** [70] — In a "bound if at least k keep" network: a collapsible group
can all fail together even if everyone outside keeps; a sustaining group can all keep on its own
support. Forced performers are those in no collapsible group.

**Fundamental vs established** [69] — A relationship is fundamental if it holds at every time,
established if it begins at some time. With endless past, a fixed rule and finitely many states,
nothing is established.

**Reconceiving** [85] — Coming to consider a possibility one had not thought of. It differs from
learning, which only rules possibilities out, unless new possibilities come to mind only when all the
old ones have failed, in a fixed order.

**Primary sense of agreement** [84] — Overlap: some outcome is acceptable to every party. Agreeing
on a value, wills coinciding, and a will fitting the world are all special cases. Under uniform
encodings, sameness alone cannot produce overlap.

**Persistence (P6)** [81] — That a party at one time is a particular party later. Not needed to tell
whether the whole group agrees, in a fixed population (94.REV2); needed for subgroups, and to tell
whether anyone broke their word. Once parties have shared all their information,
memory and causal links no longer fix who is who (shown in a toy model; 81, 83.REV1).

**Mutual provenance** [73] — Each party knows through the other's act. It is symmetric and, for two parties
assumed distinct, no one is related to themselves, so it tells them apart without grounding their
distinctness (83.REV3).

**Attitude vs bond; ext / sinc / cont** [101] — Commitment as an inner state (a will about one's
own will) vs as an obligation created by a valid promise. In *ext* a valid promise binds whatever
one privately intends. In *sinc* binding also needs sincere intent when promising. In *cont* the bond
also lapses when the intent does.

**Frame; grain; reading mode** [100] — The outcome set an agreement claim is about, how finely it
is divided, and how a finer will is read at that grain: *outer* (acceptable if some refinement is)
or *inner* (if every refinement is). Coarsening under the outer reading can turn conflict into
agreement.

**Strong agreement S1 / S2 / S3** [104] — Three different things, never interchangeable. *S1*: each
party is above its own reference point (a level or an outcome on its own scale); needs no
comparison between people. *S2*: the least keen party is above a threshold on a common scale; needs
common levels. *S3*: the total is above a threshold; needs a common unit. A high total does not mean
everyone is keen. Example: ratings of 10 and 0 average 5, yet one person is not keen at all.

**Alignment** [104] — The maps that put each person's degrees on one common scale. It is data: it may
be supplied from outside, established independently (a calibrating case), or itself agreed (a second
agreement, about alignments).

**Lenient / strict / grain-respecting reading** [105] — Three ways of reading a fine will at a coarser
grain. *Lenient*: a coarse outcome is acceptable if some fine outcome in it is (the outer reading).
*Strict*: if every fine outcome in it is (the inner reading). *Grain-respecting*: defined only when
the will draws no distinction finer than the grain, and then (if every coarse outcome has a fine one,
and there is at least one party) all three agree; otherwise it answers
"incomparable" rather than manufacture a verdict.

**Adequate grain (for a purpose)** [105] — A grain that merges no distinction the stated purpose
requires. Coarsening is not illegitimate as such; it is inadequate only if it merges what the
purpose needs.

**Understanding, genuineness, sincerity** [106] — Three different conditions on a promise.
*Understanding*: the promiser knows what the promise commits them to. *Genuineness*: the act really
is a promise (not a joke or a quotation). *Sincerity*: the promiser intends to keep it. A borrower
can promise genuinely, understanding the terms, and not intend to repay. Under the preferred model
(ext) that promise still binds.

**Present intention vs resolve** [106] — Sincerity of the second-order will (intending now to keep
the promise) vs of the third-order will (willing to keep that intention). They can come apart both ways.

**Presence record; joining; leaving; absence** [107] — Who is present at each time, over a fixed
universe of possible parties. It is a datum in its own right (not derived from the wills). Agreement at a time concerns present parties only. Joining can end
agreement and leaving can create it, with no one changing their will. Absence and leaving look the
same in the record up to that time.

**Succession relation; heir rule** [107] — Which later holders continue which earlier ones. When one
splits into two, a rule must say what happens to its obligations: duplicate, designate one heir, or
extinguish. Breach after a split is relative to that rule. Among rules that pass every obligation on,
only a split forces a choice; if extinction is allowed, carry-or-extinguish is a choice at every
succession. A merger can make one holder's duties jointly impossible.

**Common scale; common unit** [99] — Lining up different people's degrees of will. It is needed only
to compare degrees *between* people. Agreement on what is acceptable, on the ranking or on the
favourite needs none.

**Joint consistency** [98] — The accurate name of the log's root "agreement" (since 09): some
outcome satisfies everyone's will. It is necessary for richer agreement only where that agreement
says the wills fit, and it is never sufficient.

**Concord; shared stance** [98] — A shared stance is something everyone rules out. Concord is joint
consistency plus a shared stance. Commitment preserves joint consistency but not concord.

**Will-equality vs coincidence** [98] — "Coincide" has meant both *equal wills* (09, 12, 33, 84)
and an *accidental match* (00.ARG1). Stage 98 keeps "will-equality" for the first.

**Binding norm** [97] — The rule that lets a person bind themselves by promising. No obligation
is *created* without it. Uncreated obligations (T_N) bind without it. T_S allows such an unchosen
rule, but no unchosen obligations.

**Abides** [96] — A relation that, once it holds, keeps holding from then on. Commitment that
does not narrow, and remaining in love, are both instances.

**Graded will** [95] — Willing outcomes to degrees (keen, would accept, refuse). It can be written
as a set of (degree, outcome) pairs. Comparing degrees across people needs a common scale.

**Divided will** [95] — A will outside one's own commitment about it. It is not a breach.

**Hohfeld's positions** [90] — Four pairs: claim/duty (I am owed; you must), liberty/no-claim (I
may; you cannot stop me by right), power/liability (I can change our arrangement; you are exposed to
that), immunity/disability (you cannot change my position). Only claims match duties.

**Power (operational)** [92] — An ability to change who owes what. Promising is a power over oneself.
Accepting a procedure gives it power over you. Withdrawing ends that power for the future, but leaves
duties already imposed.

**Override vs extinction** [90] — A promise blocked by a higher obligation is overridden if it comes
back once the obstacle goes, and extinguished if it does not.

**Divergence, error, breach, legitimate revision** [88] — Divergence: my will differs from ours.
Error: departing from a joint will that has authority or correctness. Breach: failing a commitment.
Legitimate revision: changing my will without breach.

**Collective covenant** [89] — A covenant whose bearer is the group, such as "we'll match". On its
own it names no one at fault when it fails. Individual duties come from an agreed way of carrying it
out.

**Owed to (direction)** [87] — Whom an obligation is owed to. For a promise, the person it was
made to, who need not be the one who benefits. It cannot be worked out from who benefits.

**T_N(good) and T_N(obl)** [86] — Two different things the log has called T_N. T_N(good): a
standard of what is good for someone, not set by their will (08). T_N(obl): an obligation not
created by any act of the obliged party (67).

**Independent obligation (T_N)** [67] — An obligation not created by any act of the obliged party. T_S
is the case where there are none. Representing them is not showing that they exist.

**Self-supporting group** [66] — Conditional promisers each of whom depends on someone in the group
(possibly themselves). Such a group can collapse together, with no one outside forcing them back. If
everyone acts exactly as bound, a network is settled exactly when it has none.

**Learning vs reconceiving** [63] — Learning: updating which explanation of someone's behaviour is most
plausible, from a fixed list. Reconceiving: changing the list itself. Restoring trust after a breach needs reconceiving when every kind you entertained that predicts
keeping was perfect.

**Limit split** [62] — Two histories that go on together through infinitely many steps and then part
with no last moment in common. No one's choice can separate them, so the split is like chance.

**Derived will; relational restraint** [29] — The best one can do, by one's own preferences, among
what one's commitments to others allow. Restraint then comes from the relationship. The capacity to be
bound by a commitment cannot itself be derived.

**Ought implies can** [29] — Not a theorem when obligations come from commitments, since one can
promise the impossible. It is not adopted as an axiom.

**Five readings of "meaningful agreement"** [30] — As a relation (it rules something out); as
evidence (to an observer); as an achievement (the parties made it so); as costly (it goes against some
preference); as a contingent fact. Each needs a different kind of possible disagreement, and the first
needs none.

**Named senses of agreement** [31] — Agr₀₉: wills share an outcome. Agr₂₃: the same, between
parties distinct on the matter. Agr_J: genuine joint agreement. Agr_that: a common accepted
proposition. Agr_test: equal reports. GE and GK: collective existence and consistency (28).

**Mistaken participation** [35] — A party intends as part of a joint intention, believing the others intend, when they do not. Possible under belief, impossible under knowledge (35.THM2).

**Self-belief** [35] — Wherever a party is disposed to intend, it believes it is. Needed for interdependent belief-conditioned intentions to be commonly believed (35.THM1, THM3).

**Conditioning graph** [36] — Who conditions their intention on knowing whose. If everyone can reach everyone along it (strongly connected), intentions are all-or-none and common knowledge (36.THM1).

**Robust realisation** [38] — A plan is carried out whatever nature does. Every plan is robustly achievable exactly when independence of agents holds at every moment (38.THM1).

**Selection (repaired)** [37] — Choosing among agreed outcomes: an alternative choice would give a different outcome that also fits. Implies execution (37.THM1).

**Total difference-maker** [39] — A party whose will, changed on its own with the wills that depend on it following, changes the result. Leadership by deference is total, not direct, difference-making (39.DEF1).

**Level (of alignment)** [39] — Will level (some outcome all accept) or act level (what was done fits). Modal claims hold within a level, not across (39.REV6).

**Clique gap** [41] — A set of parties every two of whom share a group, with no group containing them all. One of the two ways a pattern fails to be tree-like.

**Meaningful as exclusion / as news** [45] — The two families of readings of "meaningful agreement": what it rules out (M1, M3, M4, M5) and what it tells an observer (M2).

**p-belief, p-evident** [49] — Being at least p sure (by weight within what one cannot tell apart). An event is p-evident if wherever it holds, everyone p-believes it (Monderer & Samet).

**Dependent choice** [50] — Making infinitely many choices one after another, each depending on the last. A weak form of the axiom of choice; it is what infinite chains of agreement and of plans need.

**Interdependent intentions** [33] — Each party intends exactly when willing and knowing that the others intend. They coincide and generate common knowledge (33.THM3); "nobody intends" always also satisfies them (33.THM4).

**Transparent (event)** [33] — Whenever it holds, everyone knows it holds. Equivalent to being common knowledge whenever it holds (33.THM1). A *public event* is one equal to its own mutual knowledge.

**Nature (branching by)** [14, 32] — Branching at a moment that no agent's cells separate. When present, every plan can be possible without independence at every moment (32.CEX1).

**Viable (tree)** [32] — Every selection of cells at a moment is realised through some successor whose subtree is again viable. Exactly the condition for every profile of strategies to be realised (32.THM1); equal to independence at every moment when there is no nature (32.THM2).

**Primitive** [all] — A notion taken as given, not defined from others.

**Stit** [08] — "Seeing to it that": a logic of agency in branching time (Belnap, Perloff & Xu 2001).

**Symmetric / one-directional relation** [08] — Symmetric: if a relates to b, then b relates to a ("is
a sibling of"). One-directional: a relates to b but not b to a ("is a parent of").

## Symbols used in the notes

| Symbol | Meaning | Stage |
|---|---|---|
| Ω | set of scenarios or circumstances | 01 |
| sᵢ, Sᵢ | entity i's response function; its set of possible outputs | 01 |
| ker s | kernel of s | 01 |
| W, ⟦x⟧ | worlds; the worlds consistent with output x | 01 |
| P | joint possibility space | 02 |
| α, β, γ, ε | options: no alternatives; one will (linked); compatible wills (independent); priority | 02, 04 |
| Src | source set (later split into execution, origin and authorisation) | 04, 08 |
| X | set of possible outcomes | 04 |
| L, Lₜ | a (leader's) will: the outcomes it admits (at time t) | 04, 05 |
| Lᵢ, P, A(P) | party i's will; the profile of all wills; the agreement set ⋂ Lᵢ | 09 |
| f | selection rule: picks one outcome from the agreement set | 09 |
| wᵢⱼ, π | consensus weight i gives j; effective authority | 09 |
| W, πᵢ(W), Wᵢ(y) | shared will; projection; conditional expression | 12 |
| Mom, <, Hₘ | moments, earlier-than, histories through m | 14 |
| Choiceᵢᵐ, τᵢ, σᵢ | agent i's choice cells at m; act-type labels; a strategy | 14 |
| u, uᵢ | evaluation: how an agent ranks or scores outcomes | 04 |
| 𝓛ₜ | the wills an agent considers possible at t | 05 |
| Next(L), Cap(L) | wills still open after commitments; wills the agent is capable of | 05, 06 |
| K | commitment: the acts or wills an agent binds itself to | 07 |
| L_i(t), F_i | party i's will at time t; the wills i may hold under a covenant | 58 |
| Pᵢ, Bᵢ | information set; belief set | 05 |
| [R] | the set of states in which a relationship R holds | 05, 07 |
| λ | degree of regard for the other's whole good | 06 |
| b | base good: what an agent cares about on its own account | 06 |
| T | times {0, 1, 2, …} | 05 |
