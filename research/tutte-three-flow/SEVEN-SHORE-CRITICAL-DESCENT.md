# A closed seven-shore class retains the bordered critical descent

The exceptional five-cubic four-cut admits a strict descent that preserves
the prescribed boundary and its seven-incidence reconstruction. The new
bordered core is fully partition-critical, has five nonzero boundary entries,
and closes to a four-cubic graph. This is a reduction within an annotated
class, not an order bound or a contradiction to the three-flow conjecture.
The [subsequent full-support theorem](ORIGINAL-SEVEN-SHORE-EXTENSION.md)
now excludes every infeasible boundary assignment in this original-shore
class, by completing both initial-path and proper-quotient alternatives.
The conditional construction below retains its original scope; it is not
an assertion about graphs obtained by deleting internal marked edges.

The reference graph throughout is the **original** minimum $`T`$ from the
[three-corner construction](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate),
with its [five-cut theorem](THREE-CORNER-FIVE-CUTS.md). It has no four-cut,
and every cut through size five is a vertex star. We do not replace this
reference by a broader response minimum allowing four-cuts.

## 1. Retain an original seven-shore and its individual charges

Let $`Z`$ be a proper ordinary shore of $`T`$ with $`\delta_T(Z)=7`$.
Prescribe nonzero $`\mathbf F_3`$ values on its seven boundary incidences,
with sum zero. They define a boundary $`\beta`$ on $`\Gamma=T[Z]`$.
Allow an arbitrary vertex partition of $`\Gamma`$, discard loops, and sum
the boundary on each part. Consider an infeasible quotient, made fully
partition-critical by further identifications, and denote it by
$`(Q,\beta_Q)`$. Retain the seven individual signed incidences on their
original $`T`$-preimages; their quotient endpoints may coincide.

The graph $`\Gamma`$ is connected: two components would each have an
ordinary $`T`$-cut of size at least five, but their total cut size is seven.
It is bridgeless: a bridge separating $`X,Y`$ would give

```math
\delta_T(X)+\delta_T(Y)=2+7=9\lt10.
```

Likewise an internal two-cut gives sum eleven, forcing one old five-shore
and hence a singleton. Every two-cut of $`\Gamma`$ is a degree-two star.
Connectedness and bridgelessness survive quotienting.

For disjoint proper quotient shores $`U_i`$, let $`S_i\subset Z`$ be their
original preimages and let $`k_i`$ count their retained external incidences.
Then exactly

```math
\delta_Q(U_i)=\delta_T(S_i)-k_i,
\qquad \sum_i k_i\le7.
```

Put $`a_i=5`$ for a singleton preimage and $`a_i=6`$ otherwise. The reference
cut theorem gives

```math
\sum_i\max\{0,a_i-\delta_Q(U_i)\}\le7.
```

Thus the singleton degree deficit is at most seven. Every supported boundary
vertex consumes at least one incidence, so there are at most seven such
vertices. No bound on the number of identifications is needed. Writing
$`m(X)=|X|+|E_T(X)|`$, the measure satisfies

```math
\mu(Q)\le\mu(\Gamma)
=\mu(T)-m(Z^c)-7
\le\mu(T)-8\le\mu(H)-48.
```

## 2. Criticalization and closure need only the retained data

Repeatedly identify a pair whose identification remains infeasible. This
terminates with full partition criticality: a feasible pair identification
makes every coarser partition feasible by pushforward. The quotient is
simple by the two-nonzero-values parallel-edge repair. Lifting a feasible
edge contraction gives a private one-zero witness at each edge, since a
nonzero restored value would make the whole boundary feasible.

This does **not** recover the earlier four-identification bound, boundary
degree capacity 48, or order comparison with $`T`$. Those used additional
all-pairs transfer witnesses. Nonboundary vertices need not be quintic:
a nontrivial bag away from the boundary has degree at least six. The exact
weighted cut budget does survive.

The [zero-boundary and two-support exclusions](GLOBAL-SINGLE-ZERO.md#at-least-three-boundary-entries-remain-nonzero)
use only full criticality, bridgelessness, degree deficit at most seven,
and the $`H`$ budget. Hence $`3\le b=|\mathop{\mathrm{supp}}\beta_Q|\le7`$.
A degree-two vertex has nonzero boundary: otherwise an incident private
one-zero witness would force its other edge to zero. Define

```math
a=\#\{\text{zero-boundary degree-three vertices}\}
  +\#\{\text{degree-two vertices}\}.
```

Apply the [bounded cubic-tree construction](GLOBAL-SINGLE-ZERO.md#8-a-bounded-cubic-closure-sharpens-the-boundary-reduction)
to the $`b`$ prescribed nonzero values. Its tree $`C`$ has $`b`$ ports and
$`b-2`$ vertices, and realizes exactly those values up to global negation.
The resulting $`K`$ is bridgeless and nonflow, with

```math
\mu(K)=\mu(Q)+3b-5\le\mu(H)-32.
```

Criticalize $`K`$ by arbitrary infeasibility-preserving identifications.
No bag can contain two old $`Q`$ vertices, since their identification was
already boundary-feasible. A tree-only bag $`F`$ has degree
$`|F|+2c(F)`$, and is cubic exactly when it is a singleton. A bag comprising
$`F`$ and one old vertex $`v`$ has degree

```math
\deg_Q(v)+\epsilon_v+|F|+2c(F)-2t_v,
\qquad t_v\le\epsilon_v\le1.
```

For nonempty $`F`$ this is at least $`\deg_Q(v)+2\ge4`$.
An old singleton is cubic exactly when counted by $`a`$. Thus the final
fully zero-boundary critical $`J`$ has $`n_3(J)=s_0+a_0`$, counting the
surviving singleton tree vertices and old candidates. The original $`H`$
minimum forces at least four cubics, so $`a+b\ge6`$. There are at most
$`a+b-6`$ identifications in this final closure stage.

At an old quotient vertex, a supported boundary needs at least one external
incidence, a zero-boundary cubic needs at least two, and a degree-two vertex
needs at least three and is supported. Consequently

```math
2a+b\le7,
\qquad (a,b)\in\{(1,5),(0,6),(0,7)\}.
```

There are four or five closure cubics and at most one final identification.
A degree-two vertex is now permitted: a singleton of $`T[Z]`$ can have
three external incidences. In the $`(1,5)`$ case the fourth old cubic is
either a zero-boundary cubic, isolated from the new $`P_3`$, or a supported
degree-two vertex, attached by one edge to that $`P_3`$.

## 3. The separator and low-cut proofs still apply

For $`(1,5)`$ there is no final identification, and the four cubics induce
a $`P_3`$ plus an isolated vertex or a connected four-vertex tree.
For $`(0,6)`$ they induce the connected closure tree. For $`(0,7)`$, either
all five tree cubics survive, or one is fused with one old vertex.

The [critical-piece separator argument](CUBIC-FRAME-SEPARATORS.md#1-setup-and-two-connectivity)
allows arbitrary other degrees. Every nontrivial two-separator piece needs
at least two internal cubics, and the poles are noncubic. The connected and
$`P_3`$-plus-isolated placements cannot split accordingly. In the possible
$`(0,7)`$ fusion case, all seven supported vertices use exactly one incidence
and every other vertex uses none. Supported old degrees are at least four,
and other old degrees at least five. The fusion vertex therefore has degree
at least six, while a separator would force that common pole to have degree
exactly five. Thus $`J`$ is three-vertex-connected.

The arbitrary-degree cap proofs in [LOW-CUT-STRUCTURE.md](LOW-CUT-STRUCTURE.md)
also apply within this budget. Every four-cut of a four-cubic closure has a
quartic-singleton or adjacent-cubic-pair shore. In a five-cubic closure,
a nonstandard four-cut has a three-cubic singleton-support shore $`A`$
with port pattern $`(2,1,1)`$: the repeated ports lie at one quintic $`v`$,
and the other two endpoints are distinct. Every cubic-free five-shore is
a quintic singleton. These proofs do not require capacity 48 or quintic
degrees at every old bag.

## 4. The exceptional descent retains the class exactly

Suppose $`J`$ has five cubics and a nonstandard four-cut. Then $`b=7,a=0`$
and no final identification occurred. All seven external incidences have
distinct old $`Q`$ endpoints. Their signs have multiplicities five and two;
choose $`C=P_5`$ at the closure step.

Put $`U=A\cap V(Q)`$, $`F=A\cap V(C)`$, and let $`S\subset Z`$ be the
original preimage of $`U`$. The set $`U`$ is nonempty because it contains
$`v`$, and proper because otherwise the opposite two cubics form an
adjacent-cubic-pair shore. Let $`c,d`$ count the components of $`C[F]`$
and $`C-F`$, and let $`\eta`$ count the ports from $`F`$ into $`U`$.
Here $`|F|=3`$.

There are no internally deleted marked edges in this construction.
Restoring the seven external incidences gives the exact identities

```math
\delta_J(U)=\delta_T(S),\qquad
4=\delta_T(S)+3+2c-2\eta,\qquad
\eta\le4+c-d.
```

Thus $`\delta_T(S)\le9-2d\le7`$. Also $`\eta\ge c+2\ge3`$,
so distinct old port endpoints make $`S`$ nonsingleton. Its original cut
is at least six and is odd, hence equals seven. Equality gives $`d=1`$
and $`\eta=3+c`$, with every $`F`$-port entering $`U`$.

Let $`t`$ count the original $`Z`$-boundary incidences in $`S`$. The
complementary old subshore is nonempty, and

```math
\delta_T(Z\setminus S)=\delta_T(Z)+\delta_T(S)-2t
=14-2t\ge5.
```

Hence $`t\le4`$, and $`\eta=3+c\le t`$ forces
$`c=1,\eta=t=4`$. This explicitly excludes the disconnected $`F`$,
$`t=5`$ possibility. It uses the retained original seven-shore, not merely
the abstract deficit inequality. The set $`F`$ is an end $`P_3`$, and
$`C-F`$ is one edge. Of the three old-$`Q`$ cut incidences, two are at
$`v`$ and the third at $`q`$; write $`p`$ for the tree-cut endpoint in $`F`$.

The [forbidden wire closure](FOUR-CUBIC-PIECE.md#3-the-smaller-critical-graph-and-its-retained-scope)
deletes a loop at $`v`$ and leaves

```math
L=Q[U]+F+pq.
```

This is the fully zero-boundary critical nonflow piece. Remove $`F`$:
its five attachment values are fixed up to global negation, and define
a boundary $`\beta'`$ on $`Q[U]`$. The bordered graph is fully
partition-critical. Indeed, any proper partition of its old vertices
extends to a proper partition of $`L`$ with $`F`$ untouched. A flow on
that quotient restricts to $`\beta'`$ after a possible global negation.
Conversely a $`\beta'`$-flow would attach to $`F`$ and flow $`L`$.

The new boundary has an exact seven-incidence realization on $`T[S]`$.
Keep the four former $`Z`$-boundary incidences in $`S`$. Assign opposite
nonzero values to the two newly exposed incidences whose quotient endpoint
is $`v`$; they cancel in that bag. At the third incidence use the nonzero
value of $`pq`$. These seven nonzero values sum to zero and induce exactly
$`\beta'`$. Thus the new bordered graph belongs to the **same annotated
class**, with a strictly smaller original source shore.

The new boundary has at most five support vertices, since it is supplied
by the five ports of $`F`$. The closure and charging inequalities force
$`b'=5,a'=1`$. Its closure is $`L`$ and has four cubics. The old candidate
$`v`$ may have degree three and zero boundary, or degree two and nonzero
boundary; the attached-leaf possibility is retained.

Both measures and source shores decrease. Since $`\delta_Q(U)=3`$,

```math
\mu(Q[U])=\mu(Q)-m_Q(V(Q)\setminus U)-3\lt\mu(Q).
```

The prescribed boundary, full criticality, individual nonzero seven-port
realization and weighted five/six cut budget all survive. This supplies
the bordered-data preservation missing from the unmarked-piece descent.

## 5. Entry and limits

The [wire-descended graph](FULL-RESPONSE-WIRE-DESCENT.md) supplies an entry:
deleting its cubic and marked wires leaves $`T[S]`$, with an infeasible
forbidden boundary on its original seven incidences. Arbitrary criticalization
is allowed without importing the earlier all-pairs witnesses. An exceptional
five-cubic four-cut then returns a five-support bordered core with a
four-cubic closure by a well-founded reduction in this class.

This does not exclude five-cubic closures whose four-cuts are all standard,
or the resulting four-cubic terminal cores. It does not retain capacity 48,
an order-recovery inequality, all-pairs balanced transfers, or the original
marked-response tensor. No finite ordinary-order bound is claimed.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
passed the actual scratch proof. The review included arbitrary-degree
separator and cap dependencies, supported degree-two vertices, the
$`14-2t`$ complementary-cut exclusion, exact charge realization and strict
bordered-critical descent. Both reviewers then passed the final integrated
file, README summary and dependency navigation. No enumeration or numerical
test is used.
