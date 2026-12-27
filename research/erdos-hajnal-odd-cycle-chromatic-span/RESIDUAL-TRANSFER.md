# Reassigning colors through a sequence of separator forests

OpenAI Codex and Cinna Davis, 27 December 2026.

**Partial theorem.** Let $G$ be a finite vertex-critical graph with no induced
$`P_3+3P_1`$. If the complement of $G[S]$ has no odd cycle of length at least
five, then

```math
c(G-S)\le |S|+2.
```

In particular the bound holds when $S$ is the union of two cliques.
Cycles in the hypothesis need not be induced. There is no chromatic cutoff.
For [Cameron and Clow's question](https://arxiv.org/pdf/2506.19100v1#page=3)
we still need $`|S|+1`$ for arbitrary $S$, by the
[cut criterion](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/results/cameron-clow-path-perfect-cut/TRACEABILITY-CUT.md).
This is work toward [issue 1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794).

The proof lets a matching change as the forest grows. Its earlier values
allow a second recoloring at the end. We use them both to exclude edges of
the complement between certain groups and to test colorings other than the
one that built the forest.

## The separator and a fixed coloring

Suppose a cut violates the bound. Pass to an inclusion-minimal subset $S$
with $`m=c(G-S)\ge |S|+3`$. The cycle hypothesis persists.
We use the [branch and leaf reduction](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/results/cameron-clow-path-perfect-cut/PATH-THREE-THREE-ISOLATES.md).
It applies with this threshold too. A cut of size at most two is
excluded there, so there are at least five components. Adding back one
member of $S$ must decrease the component count by at least two, since
otherwise the smaller cut would still violate the bound.
The components are cliques called branches. A connector $x\in S$ is
exceptional at a branch $C$ if it has a nonneighbor there. Each
connector is exceptional at most twice. Write $E_C$ for these connectors.

Put $`K=\chi(G)-1`$. In a partition of $S$ into independent classes
with $p$ of these $K$ colors unused, a branch fits if we can match
at least $`|C|-p`$ of its vertices to distinct classes anticomplete
to their partners. Branches extend independently. A private partition for
$C$ fits every branch except $C$. It exists by deleting a vertex there.
No partition fits them all.

There are branches with just one exceptional connector, called leaves,
all of the same size $`b+1`$. Every private partition has $p\ge b$.
Fix one leaf $L$ and its private partition $P$, so $p=b$.
Write $`h_C=|C|-b`$ and let $r_C(X)$ be the matching rank between
$C$ and $X\subseteq S$ using nonedges. Every matched color class can be
represented by any of its members. A rank of at least $h_C$ on a set
of singleton classes suffices to fit $C$ at $p=b$. If $i$ of those
classes cease to be singletons, $p=b+i$ suffices.

## Growing a forest and a matching

Split $S$ into marked connectors $F$, donors $D$ and the rest $T$,
starting with $T=S$. Initially every branch is a root.

A marking step takes a root $C$ with $`r_C(F)<h_C`$ and
$`E_C\cap T=\{x\}`$. Move $x$ into $F$, with owner $C$,
and remove $C$ from the roots. Draw an edge from $C$ to the
other exceptional branch of $x$, or to a new terminal if there is
none. That other branch must still be a root. An earlier owner had
no later marked exceptional connector. Thus the edges form trees
oriented to roots or terminals. Call each such tree a group.
Every marked connector has all its exceptions in its own group.

We allow a step at $L$ only if its exceptional connector is alone
in its class of $P$ after ignoring $D$. At all other roots the two
tests above suffice. We require that no class of $P$ lies wholly in $D$.
It follows that $r_C(F\cup T)\ge h_C$ for every $C\ne L$, by
representing classes in $P$. Thus in a marking step $x$ must be
used and alone modulo $D$ in $P$. Indeed if there were another
member outside $D$ in its class we could use that representative
and avoid $x$. The same singleton condition holds at $L$ by
the extra test, and there $x$ supplies rank one. Hence every owner
has rank at least its demand on $F$. The singleton condition persists
as $D$ grows.

A root with $`r_C(F)\ge h_C`$ is called ready. Its group is ready too.
Such a root will never be removed. Each branch of a ready group
meets its rank demand in the group's own marked connectors.
A ready group may later acquire more branches and connectors.

Say that two different connectors are compatible if they are nonadjacent
in $G$. Join each ready group to each connector outside $F$ compatible
with at least one of its marked connectors. Keep a matching from $D$
to distinct ready groups in this graph, with a compatible marked
destination specified in each matched group. A second kind of step
augments this matching along an alternating path from a vacant ready
group to a member of $T$. Add just that member to $D$. In particular
the donor sets are nested, though their destinations can change.
A marking step preserves all assignments.

This augmentation cannot create a class of $P$ contained in $D$.
Otherwise move all the new donor set to its assigned destinations.
All marked connectors are alone modulo the old donors, so this is
proper. At least one class disappears. Each matched group has
at most one marked connector with company, and so fits at $p\ge b+1$.
Elsewhere no class originally containing a marked destination could
be used. Classes losing members only improve unless emptied, and
the number of extra unused colors pays for those that empty.
The leaf $L$ fits outright. This contradicts noncolorability.

Run either kind of step while possible and keep the matching history.
Termination follows from the decrease in $|T|$.

## Vacancies

Let $Q$ be the ready groups at termination. For each remaining root
outside $Q$ except possibly $L$, at least two exceptional connectors
are in $T$. Indeed, none would contradict the rank test from $P$,
and one would allow a marking. Since each member of $T$ is exceptional
at most twice, there are at most $|T|+1$ such roots, including $L$
if necessary. The number of roots is $m-|F|$, so the number of vacancies is

```math
w=|Q|-|D|\ge m-|S|-1\ge2.
```

From vacant groups follow edges to donors and matching edges back to
groups. Denote the reached groups by $A$ and their entire neighborhood
outside $F$ by $N$. No member of $T$ is reached by termination, so
$N\subseteq D$. Every member of $N$ is assigned inside $A$, and
$`|A|-|N|=w`$. Within $A$ each group can be made vacant by reversing
a shortest alternating path. In the rest of the proof we may use any
matching of $N$ into $A$.

**Separation from other marked connectors.** Every marked connector
of a group in $A$ is adjacent in $G$ to every marked connector outside
$A$. Suppose $u,v$ violate this, with $u$ in a group $g\in A$ and
$v$ outside. Choose a matching of $N$ into $A$ missing $g$.
Consider the instant just before $v$ was marked. Write $D'$ for the
donors then. In that earlier matching the members of $D'\setminus N$
go to groups lying outside the final $A$. Otherwise they would be
neighbors of $A$, since ready groups only grow.

In $P$ place $N$ by the chosen matching and $D'\setminus N$ by
the earlier one. Then merge the colors of $u,v$. To verify this,
all company of a marked connector in $A$ belongs to $N$.
All company of an earlier marked connector belongs to $D'$, as
does all company of $v$ by its marking test. The two lists of
destinations are disjoint, $g$ is vacant and $v$ was not marked
in the earlier matching. Hence this is proper and frees a color.
Each group in $A$ now has at most one marked connector with company.
Each earlier destination group outside $A$, **as it stood then**,
also has at most one, since its earlier rank witnesses do not use
$v$. Those witnesses suffice even if $v$ later joined that group.
Every other successful branch loses at most the original class of
$v$, since it could not use a class containing a marked connector
of the affected groups. As before $L$ fits. This is a contradiction.

## A family with mutually adjacent marked connectors

Let $H\subseteq A$ have all its marked connectors pairwise adjacent
in $G$ and adjacent to every marked connector outside $H$. Let $M$
be the neighborhood of $H$ outside $F$, so $M\subseteq N$.
Suppose $M$ can be matched into $H$.

We claim that **each group of $H$ has at least two incidences
with $T\cup M$**, counting a connector at each branch where it
is exceptional.

First take a private partition $P'$ for any branch $C$ of these groups.
If $p\ge b+1$, remove the company of the marked connectors of $H$
and place just those removed vertices according to the matching
of $M$. This works because their classes were distinct and all
company belongs to $M$. The groups now fit by the one-loss bound,
and no other branch could use any changed class. Thus $p=b$.

In fact $P'$ has no class wholly in $D$. Otherwise look at the first
donor set in the history whose union with $M$ contains a whole class
of $P'$. Use the empty initial set if $M$ already contains a class.
Write $D'$ for this first set. For every group receiving a member
of $D'\setminus M$ in the matching then, all its then marked
connectors are alone in $P'$ modulo $D'\cup M$. To see this,
these groups lie outside $H$, so their owners fit. At each such
connector's marking, the then donor set did not contain a class of
$P'$, by the choice of the first step, which must be an augmentation
if it is not initial. Representing classes outside the then donors in
the successful owner test forces this connector to be alone modulo
those donors, just as in the marking argument for $P$.

Place $M$ in $H$ by its matching and $D'\setminus M$ by that
earlier matching. We again have separate destinations, a proper
partition, and at least one freed color. The groups of $H$ and
the earlier destination groups fit with one loss each, and outside
them only emptied classes can be lost. This colors the graph,
proving the assertion.

Suppose now some group of $H$ has at most one incidence with
$T\cup M$. The tree has a branch root, so it contains no terminal
and each edge joins two branches. Reroot at the incident branch if there is
one, and at any branch otherwise. At any other branch $B$ of the
tree, a usable class of any of these private partitions can contain
only marked connectors of this group. Indeed the class has a
representative outside $D$, necessarily marked since $B$ has no
exception in $T$. Any company would belong to $M$ and hence
could not be exceptional at $B$. Thus only singleton classes
of incident marked connectors can serve $B$.

Work from the leaves to the new root. In all these private partitions
that fit $B$, its edge to its parent has to be singleton. Indeed in
the private partition for $B$ the edges from its children are
singleton by induction. Their rank is therefore insufficient.
This proves the assertion for $B$, starting with the case of no
children. In the private partition for the new root, all its
incident marked connectors are now singleton. Their rank meets
its demand, a contradiction. This proves the two-incidence claim.

Let $r$ count the remaining roots outside $Q$. Counting the
incidences just proved together with the two incidences in $T$ for
each of those $r$ roots except possibly $L$ gives

```math
r+|H|\le |T|+|M|+1,\qquad
|H|-|M|\le w+1-(m-|S|)\le w-2.
\tag{1}
```

Here the second inequality uses $r+|Q|=m-|F|$.

## Where can two compatible marked connectors lie?

For $X\subseteq N$ let $\Gamma(X)$ be the groups in $A$ neighboring
$X$. Since each group can separately be left vacant, every
nonempty $X$ satisfies

```math
|\Gamma(X)|\ge |X|+1.
\tag{2}
```

Call $X$ tight if it is nonempty with equality. If the neighborhoods
of two tight sets intersect, their union is tight. For overlapping
sets this follows by submodularity and (2) on their intersection.
For disjoint sets subtract at least one common neighbor and use
(2) on the union. Thus the neighborhoods of maximal tight sets,
together with singleton groups not covered by them, partition $A$.
Call these parts blocks. A block $B$ has $|B|-1$ internal donors
$N_B$, namely the corresponding tight set or the empty set for
a singleton. No internal donor has a neighbor in $A$ outside $B$.

Two groups in different blocks can simultaneously be left vacant.
Indeed a violation of Hall's condition on deleting the two groups
would require a tight set whose neighborhood contains both.
Consequently marked connectors in different blocks are adjacent
in $G$. Otherwise place $N$ in $A$ leaving both groups vacant,
and merge the two compatible marked connectors in $P$. This frees
one color with at most one loss per group, which suffices as before.

At least two blocks must each contain a pair of compatible marked
connectors. If there is at most one, choose that block $B$, or any
block when there is none. Set $H=A\setminus B$. The adjacency
requirements on $H$ have just been proved. Leave one group in $B$
vacant when matching $N$ into $A$. The $|B|-1$ internal donors
occupy all the other groups in $B$, so the neighborhood $M$ of $H$
is precisely $N\setminus N_B$ and is matched into $H$. But
$`|H|-|M|=w-1`$, contrary to (1).

## Saving a color in a block

Take such a block $B$ and compatible marked connectors $u,v$
in it. We will place $N_B$ at marked connectors of $B$ and merge
$u,v$, with at most two marked connectors having company per group.
If $u,v$ lie in the same group, simply match $N_B$ avoiding that
group by (2). Suppose they lie in different groups $g,h$.

Exclude destinations $u,v$. Each other marked connector can
receive one donor. Give each group capacity two, reduced to one
for $g,h$. For $X\subseteq N_B$ write $a_i(X)$ for the number of
remaining marked connectors of group $i$ compatible with a member
of $X$, and $b_i$ for the group's capacity. The placement exists
if and only if

```math
\sum_{i\in B}\min\{a_i(X),b_i\}\ge |X|
\quad\text{for every }X\subseteq N_B.
\tag{3}
```

Indeed send a unit through each donor, then to a compatible marked
connector, then to its group and the sink. Use unrestricted capacity
on compatibility edges, one on each connector-to-group edge and
$b_i$ on the group exit. For donors $X$ on the source side of a cut,
the other donors cost $|N_B|-|X|$. Minimizing on each group gives
the left side of (3). Integral max-flow min-cut gives the test.

If (3) fails, take a violating $X$. Before excluding $u,v$, at least
$|X|+1$ groups were neighbors by (2). Only $g,h$ can disappear.
Thus $X$ is tight, both $g,h$ disappear and every other neighboring
group contributes exactly one. In particular for each group of
$\Gamma(X)$ there is **just one** marked connector compatible with
any member of $X$, with $u,v$ the ones for $g,h$.

The bipartite graph of $X$ and these particular marked connectors
using compatibility is connected. Otherwise the donor sets of the
components would have disjoint neighborhoods and (2) would give
at least $|X|+2$ groups. Hence it has a simple path from $u$ to $v$.
Its even length must be two, since closing a longer path by $uv$
would give the excluded odd cycle in the complement of $G[S]$.

For completeness, all violating sets in (3) have a common donor
compatible with both $u$ and $v$. The function on the left of (3)
is submodular. Each summand counts a union of neighbor sets capped
at a fixed number, so adding one donor cannot give a larger increment
on a larger set. Subtracting $|X|$ preserves submodularity.
Its minimum is $-1$ by the preceding count. Thus the intersection of
all minimizers is a minimizer and is nonempty. Apply the path argument
to this intersection and take its middle donor $d$. Put $u,v,d$
in one class. No violating set remains after omitting $d$, so
(3) puts the other donors in the remaining destinations with the
required capacities.

## Two savings

Choose two different blocks with such pairs. Begin with a matching
of $N$ leaving one specified group vacant in each of these blocks.
The internal donors of each occupy every other group of its block.
Keep the assignments outside the two blocks, and use the placements
and mergers just constructed within them.

Make these changes in $P$. Every marked connector of $A$ initially
has company only from $N$. All their classes are distinct, so clearing
$N$ and then carrying out the placements and mergers is proper and
frees at least two colors. Every group in $A$ has lost at most two
singletons from its rank witnesses. The other branches could not
use a class containing any marked connector of $A$. They lose at
most the number of emptied classes, and $L$ fits. This gives a
$K$-coloring and proves the theorem.

The two savings explain both current limitations. With only two
more branches than connectors, (1) may force only one block.
An odd cycle of length at least five can obstruct the auxiliary
placement (3) even after allowing one donor to share the merged
class. For example take three groups with one destination each
and two donors along an alternating five-vertex path, with only
the two ends also compatible. Merging those ends leaves one
destination and neither donor can share the merged class.
This example concerns just the assignment test.

## Review

Two other OpenAI Codex sessions independently reviewed the written
proof on 27 December 2026. Both took the cited branch reduction
as input. They checked the use of earlier matchings, the rerooting
argument and incidence count, the tight sets, the common donor
in (3) and the two simultaneous savings. Neither reported a
mathematical objection. I clarified the absence of a terminal in
the rerooted tree and the scope of the auxiliary obstruction
after their reviews. This is internal review of the stated partial
theorem. There is no formal verification here.
