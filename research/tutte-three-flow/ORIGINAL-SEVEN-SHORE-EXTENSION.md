# Every balanced seven-boundary extends on an original ordinary shore

Every balanced nonzero seven-edge boundary extends through a proper
ordinary shore of the **original** three-corner minimum $`T`$.
The critical quotient of a failed assignment has three possible closure
types; the saved cubic-placement reductions and the new path
normalizations exclude all of them with the original source credits.

Consequently every such seven-shore contains a whole marked edge.
If neither mark were wholly inside, full boundary support would allow
contraction followed by a degree-seven normalization preserving both
marks, giving a strictly smaller member of the original minimum class.

These statements concern the original reference graph. They do not apply
to arbitrary normalized descendants, or automatically to the graph
$`T-c-g-h`$ with two internally deleted marks. They neither assert that
a seven-shore exists nor close the earlier conditional route to the
three-flow conjecture.

A [separate exposed-port application](GAMMA-ONE-MISSING-TYPE.md) uses this
theorem only after showing that a specific obstruction is a genuine original
seven-shore containing no whole mark. In its initially critical path branch,
the internally marked graph then has no nontrivial quotient bags and exactly
one missing balanced boundary type. That pattern is not yet excluded.

## 1. The original seven-shore and its exact measure

Keep the [separate original minima](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate)
and the [original five-cut theorem](THREE-CORNER-FIVE-CUTS.md).
Let $`Z`$ be a proper ordinary shore of $`T`$ with
$`\delta_T(Z)=7`$. Prescribe nonzero $`\mathbf F_3`$ values on its
seven boundary incidences, summing to zero outward. Repeated original
boundary owners are allowed.

Suppose this tuple fails to extend. The
[saved seven-shore construction](SEVEN-SHORE-CRITICAL-DESCENT.md#1-retain-an-original-seven-shore-and-its-individual-charges)
makes $`T[Z]`$ connected and bridgeless. Two components would require
at least ten boundary edges; an internal bridge would give two ordinary
cuts totaling $`7+2=9<10`$.

Criticalize the failed boundary by arbitrary vertex identifications,
retaining the individual labels and original preimages. The quotient
$`(Q,\beta)`$ is connected, bridgeless, simple and fully boundary-critical,
with a private one-zero witness at every edge. No all-pairs witness or
bound on the number of identifications is required.

Put $`m_0=|Z^c|+|E_T(Z^c)|\ge1`$. For each original nonsingleton
bag $`U`$ define

```math
C_U=|U|-1+e_T(U)=\frac{7|U|-\delta_T(U)}2-1,\qquad C=\sum_U C_U.
```

All original vertices in $`Z`$ are quintic. Quotienting discards only
internal bag edges, so

```math
\mu(Q)=\mu(T)-m_0-7-C. \tag{S71}
```

A quotient shore with preimage $`W`$ and $`k`$ retained external
incidences has cut $`\delta_T(W)-k`$. The original threshold is five
for a singleton preimage and six otherwise, exactly the weighted
seven-incidence input of the saved construction.

## 2. The retained closure outcomes

The [signed incidence and closure argument](SEVEN-SHORE-CRITICAL-DESCENT.md#2-criticalization-and-closure-need-only-the-retained-data)
gives

```math
(a,b)\in\{(1,5),(0,6),(0,7)\}.
```

Here $`a`$ counts zero-boundary cubic vertices and supported degree-two
vertices. The degree-two option remains permitted: an original singleton
of $`T[Z]`$ can have three external incidences. The stronger exclusion
that used at most two deletions at an original vertex is not imported.

Attach the cubic tree realizing the supported boundary and criticalize.
No infeasible bag contains two old vertices; no nonsingleton bag creates
a cubic. The original $`H`$ minimum forces at least four surviving
cubics, so at most one of the at most five initial cubics is lost.

For $`(1,5)`$ no final identification is possible. The cubics induce
$`P_3`$ plus an isolated old zero-boundary cubic, or $`P_3`$ with
the supported degree-two candidate attached, giving $`P_4`$ or a claw.
Saturation makes every ordinary closure degree at least five, and the
measure is at most $`\mu(Q)+10\le\mu(T)+2`$.
The [separator and low-cut proof](SEVEN-SHORE-CRITICAL-DESCENT.md#3-the-separator-and-low-cut-proofs-still-apply)
supplies the hypotheses of the saved
[connected-four](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible)
and [path-plus-isolated](PROTECTED-WIRE-NORMALIZATION.md#10-the-same-argument-excludes-eligible-path-plus-isolated-closures)
eliminations.

For $`(0,6)`$ there is again no final identification. The four cubics
induce $`P_4`$ or a claw, measure is at most
$`\mu(Q)+13\le\mu(T)+5`$, and at least six old ordinary vertices
remain. At most one is quartic: each such vertex consumes one of the
at most $`7-b=1`$ incidences beyond its support attachment.
All other old degrees are at least five. The connected-four proof excludes
the path; its claw conclusion forces every ordinary vertex quartic,
contradicting this count.

Thus only $`(0,7)`$ remains. Each incidence has a distinct supported
quotient owner. After attaching the tree, every old degree is exactly
its original preimage cut, at least five. There is no ordinary quartic.
Choose a cubic $`P_5`$ realizing the five-majority, two-minority tuple.
Its exact measure is

```math
\mu(J_{\mathrm{init}})=\mu(Q)+16
=\mu(T)+9-m_0-C. \tag{S72}
```

We treat its initial-critical and proper-quotient alternatives separately.

## 3. The initially critical path returns below the original minimum

Suppose $`J_{\mathrm{init}}`$ is fully critical. The generic separator
and low-cut proofs apply. The
[quartic-aware six-shore argument](SEVEN-SUPPORT-PATH-CHOICE.md#2-criticalize-a-six-shore-with-its-altered-threshold)
here has no quartic exception: the complement of a cubic-free six-shore
contains the cubic path of measure at least nine. Its six-label,
four-cubic closure has measure at most

```math
\mu(J_{\mathrm{init}})-2\le\mu(T)+6
```

and ordinary degrees at least five. Hence every nonsingleton cubic-free
six-shore is excluded, with singleton degree-six vertices still permitted.

The [seven-port choice](SEVEN-SUPPORT-PATH-CHOICE.md#5-the-contracted-seven-ports-and-the-selectable-quartic)
produces a one-cubic marked graph $`D`$ with only its cubic-star
three-cut and no four-cut. It has distinct ordinary marked endpoints,
no $`(--)`$ response, and

```math
\mu(D)=\mu(J_{\mathrm{init}})-10
=\mu(T)-1-m_0-C. \tag{S73}
```

The original $`H`$ minimum and one-cubic converters restore all three
allowed corners. Every ordinary degree equals its original preimage cut.

Apply the [single-graph normalization](INITIAL-SEVEN-PATH-ELIMINATION.md#3-expansions-preserve-the-small-cut-invariant).
For an even marked owner with an original bag $`U`$ of size at least
two,

```math
C_U\ge\max\{0,6-\delta_T(U)/2\}.
```

Indeed the difference from $`6-\delta_T(U)/2`$ is
$`7|U|/2-7\ge0`$. This works for arbitrary original bags; it does
not require the later least-normalized construction's two-vertex bag
bound. Singleton quintics need no positive credit. Loop losses pay
subsequent cost increases, and shared owners are charged once.

Complete blocks preserve ordinary local connectivity five, local
connectivity three to the cubic, and marked flow lifts. The final
three-corner graph in the actual original minimum class has measure
at most

```math
\mu(D)+C=\mu(T)-1-m_0<\mu(T), \tag{S74}
```

a contradiction.

## 4. A proper critical quotient has the same strict source saving

If a proper critical quotient is needed, the no-two-old and no-new-cubic
bounds force exactly one old/tree fusion. Since old degrees are at least
five, the fused vertex has degree at least six even when the fused pair
was adjacent. The generic separator proof gives three-vertex-connectivity.
If $`\epsilon\in\{0,1\}`$ records that adjacency, then

```math
\mu(J)=\mu(T)+8-m_0-C-\epsilon\le\mu(T)+7. \tag{S75}
```

Endpoint or next-to-endpoint fusions leave $`P_4`$ or $`P_3`$ plus
an isolated cubic. The existing measure bounds and ordinary degrees at
least five exclude them.

For central fusion, simplicity and the
[triangle-pair cancellation](CENTRAL-SIX-SUPPORT-DESCENT.md#1-retained-input-and-exact-triangle-cancellation)
exclude fusion onto a supported owner other than the center port.
The two four-port families therefore have just one common owner
$`z`$ and six distinct other owners, with $`\deg_J(z)\ge6`$.

An ordinary nonsingleton six-shore has full support by the same
criticalization proof: its complement contains two disjoint cubic edges
of measure at least six. The resulting six-label connected-four closure
has measure at most $`\mu(J)+1\le\mu(T)+8`$, within the
[explicit enlarged budget](PROPER-SEVEN-PATH-ELIMINATION.md#2-three-connectivity-and-the-noncentral-fusions).
All old closure degrees are at least five here. Full criticality then
excludes such nonsingleton six-shores.

The [simultaneous reference selector](PROPER-SEVEN-PATH-ELIMINATION.md#6-one-reference-choice-removes-all-nonstar-low-cuts)
gives a one-cubic $`D`$ with only its cubic-star three-cut, no four-cut,
and two distinct ordinary nonloop marks. Its forbidden corner is inherited
from $`J`$, and

```math
\mu(D)=\mu(J)-8=\mu(T)-m_0-C-\epsilon. \tag{S76}
```

Every non-$`z`$ old degree equals its original preimage cut.
At $`z`$ it is $`\delta_T(U)+2-2\epsilon`$, so its positive
even marked-owner cost, if ever needed, is no larger than that computed
from $`\delta_T(U)`$. In fact the initial marks avoid $`z`$.
The same credits and loop payments apply. Response restoration occurs
after each completed normalization block.

The final original-minimum candidate has measure at most

```math
\mu(D)+C=\mu(T)-m_0-\epsilon<\mu(T). \tag{S77}
```

The strict inequality uses $`m_0\ge1`$. No least-normalized entry or
extra one-unit saving is required in this original-shore application.

All closure outcomes are excluded. Every prescribed balanced nonzero
seven-boundary tuple therefore extends through $`T[Z]`$.

## 5. An original seven-shore contains a whole marked edge

Suppose $`Z`$ contains neither mark $`g,h`$ as a whole edge.
Either or both may cross its boundary. Contract $`Z`$ to a degree-seven
vertex $`s`$. No marked edge is discarded; the marks remain distinct,
ordinary and nonloop, though they may share $`s`$. Every cut pulls back
to $`T`$.

Move two incidences of $`s`$ to a fresh vertex $`w`$ and add three
parallel connectors $`ws`$. Move every marked incidence at $`s`$:
both if there are two, or the sole mark and another incidence if there
is one. If there are none, choose two incidences not both at the cubic
$`c`$; its degree is three whereas $`s`$ has degree seven.
The moved pair thus has at most one cubic incidence.

The [saved mixed-cut identity](INITIAL-SEVEN-PATH-ELIMINATION.md#3-expansions-preserve-the-small-cut-invariant)
is

```math
\delta_{\mathrm{new}}(U\cup\{w\})
=\delta_{\mathrm{old}}(U)+5-2t,\qquad 0\le t\le2.
```

An empty $`U`$ gives five. For $`U=\{c\}`$, $`t\le1`$ gives
at least six. Every other nonempty old shore omitting $`s`$ has cut
at least five and gives at least six. Unmixed cuts pull back.

The old remainder is unmarked of degree eight. Completely split it,
preserving ordinary local connectivity five and connectivity three to
$`c`$. The intermediate bridge guard is the saved even-tip argument.
All survivors are quintic or $`c`$; the two ordinary marked owners
survive, and their required connectivities exclude every created
survivor loop. Both marks are untouched.

Put $`m(Z)=|Z|+|E_T(Z)|`$. Contraction changes measure by
$`1-m(Z)`$, expansion adds four, and complete degree-eight removal
subtracts five. The final graph $`L`$ therefore satisfies exactly

```math
\mu(L)=\mu(T)+1-m(Z)+4-5=\mu(T)-m(Z)<\mu(T). \tag{S78}
```

Every $`L`$ flow lifts to the contracted graph preserving both marks
and the cubic phase. The full seven-boundary support proved above then
extends it through $`T[Z]`$. Crossing marked values are among those
prescribed boundary incidences, so are preserved literally.

The graph $`L`$ is admissible for $`H`$ and hence flowable. Its
normalized support is a nonempty subset of the three original corners.
The [one-cubic converters](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate),
which permit shared ordinary marked endpoints, exclude every proper
subset. Thus $`L`$ belongs to the actual original $`T`$ class at
strictly smaller measure, a contradiction.

Every proper ordinary seven-shore of $`T`$ contains a whole marked edge.
This is a placement restriction, not absence of all seven-shores.

## 6. Exact scope and quotient consequence

In a fully boundary-critical quotient of an original induced shore,
suppose a quotient shore $`U`$ has preimage $`X`$ that is a proper
ordinary seven-shore of $`T`$, with exactly seven exposed nonzero
incidences after retaining the original labels. Then $`U`$ is singleton.

Otherwise identify its at least two vertices, use a feasible quotient
flow, extend the resulting balanced tuple through $`T[X]`$, and push
the extension through the original bags. It glues to the quotient flow,
contradicting the old boundary infeasibility. This is the same argument
as the [original six-shore consequence](ORIGINAL-SIX-SHORE-EXTENSION.md#4-a-consequence-inside-an-actual-seven-shore-quotient).

The induced-original-shore and exposed-incidence hypotheses matter.
In particular $`T-c-g-h`$ has two internally deleted marked edges;
full boundary extension alone does not preserve assigned values on
those deleted internal edges. Neither this theorem nor S78 applies
automatically to that graph or to a later normalized descendant.

The result does not prove that every original $`T`$ has a seven-shore
or yields a strictly smaller normalized entry. The upstream conditional
gates and ordinary-order question remain.

## Written-proof review

The coordinating and independent five-flow reviewers read the complete
actual S71–S77 application and its saved dependencies. Both checked all
three closure outcomes, arbitrary original bag sizes, the exact
complement mass and credit bounds, and the proper-preimage consequence.

Both subsequently passed the full written S78 corollary, including
crossing-mark survival, the degree-eight completion, exclusion of
additional loop losses, exact measure drop and response restoration.
These are original-reference statements, with no internally deleted-mark
or arbitrary-descendant inference.

Both reviewers subsequently passed the complete final saved proof, all
three navigation diffs and the exact local dependency targets. No numerical
test, formal verification, global order bound or full-conjecture claim
is made.
