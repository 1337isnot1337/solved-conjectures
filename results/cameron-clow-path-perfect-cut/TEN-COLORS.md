# Forced groups and the ten-color range

**Partial theorem for [#1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794).**
Every graph of chromatic number at most ten with no induced
$`P_3+3P_1`$ is path-perfect. The proof also imposes two
unrestricted bounds on a bad cut, one on the number of available
color classes and one on the exceptional connectors of its roots.

By [the cut criterion](TRACEABILITY-CUT.md) we can work with
an inclusion-minimal bad cut in a vertex-critical graph. Use
the [forced forest](OMISSION-FOREST.md) and its notation.
There are $f=|F|$ marked and $t=|T|$ unmarked connectors.
Write $q=|Q|$ for the number of protected roots with clique
groups, $e$ for the number of other protected roots and $m$
for the number of unprotected roots. In particular

```math
f\ge6,\quad t\ge1,\quad e\le1,\quad
q\le t-1,\quad m+q+e\ge t+2.
```

Put $`w=K-b-f`$. In a private partition at $p=b$ for an
owner of a marked connector, all other marked connectors
are singletons. Exactly $w$ classes consist entirely of
unmarked connectors. Each unprotected root needs at least one
of these classes, since a matching using only classes meeting
$F$ can be represented in $F$ and the rank there is insufficient.
One class can help at most two branches, by representing it by
any member. Thus $`2\le m\le2w`$.

## Two losses in one group

At every removed branch all incoming marked connectors can
individually be spared in a matching of size $h_C$. Indeed,
the private partition of the incoming connector's owner has
$p=b$, and that connector is nonsingleton, so can be avoided
as a representative. The branch has no unmarked exceptions.
Consequently, even deleting any **two** marked connectors
leaves rank at least $h_C-1$. If two are incident, at least
one is incoming. Delete that one first. The same conclusion
holds for a root with no unmarked exceptions.

In particular a root with no unmarked exceptions belongs to
$Q$. Its group must be a clique. Otherwise merge a nonadjacent
pair in a private partition of a leaf in another omission
component. Such a leaf exists by the two required stub-free
trees. The pair were singletons. The resulting $p=d$ suffices
for this entire group by the two-loss argument. No other tree
could use either class, and the private leaf now fits. This
would color the whole graph.

Call a root in $Q$ *robust* if its group has at least two
marked connectors and the root still has rank at least $h_C-1$
in $F$ after any two deletions. This includes every root with
no unmarked exceptions. Such a root must have an incoming
connector by positive demand, and a single incoming connector
would be dispensable by the preceding private-owner argument.

## A capacity bound valid without a chromatic cutoff

Give each robust group capacity two and each other group of
$Q$ capacity one. Let $a$ be the number of robust groups.
Then

```math
q+a\le t-1.
```

To prove this, assign distinct members of $T$ to distinct
marked connectors of groups in $Q$, respecting group capacities.
An assignment is allowed when the two vertices are nonadjacent.
Take an assignment of maximum size. Suppose some group is below
capacity. Mark that group and apply the following rules until
nothing changes.

1. From a marked group, mark its unassigned connectors.
2. From a marked connector, mark every compatible member of $T$.
3. From a marked member of $T$, mark its assigned connector
   and that connector's group.

Here a connector in rules 1–3 means a member of $F$.
No reachable member of $T$ can be unassigned. A shortest
chain to one gives an augmenting path, starting with an
unassigned connector of the starting group. More explicitly,
if a chain passes through another group to an unassigned
connector there, first vacate the assigned connector by which
the chain entered that group, making room for the replacement.
These are the residual paths of the unit-capacity assignment
network, with a capacity edge into each group.

Take a private partition of the starting root. It has $p\ge d$.
All $F$-connectors of the marked groups are pairwise adjacent
and adjacent to every other member of $F$ outside those groups.
For each individually marked connector, remove all members of
$T$ sharing its color and reassign each of them to its assigned
connector. Those destinations are individually marked too. The
operation is proper and leaves the number of classes unchanged.
An individually unmarked connector in a marked group already
has an assignment by rule 1. Hence every nonsingleton color
of a connector in such a group now corresponds to a distinct
assigned connector, and the capacity suffices for that group
to fit. Outside the marked groups no original class that has
changed could be used. This contradicts privacy together with
noncolorability.

Thus all capacities are filled. If the number of assigned
connectors equals $t$, the same recoloring on *all* groups
of $Q$ works in a private partition of any of their roots.
Here $Q$ would be nonempty because $t\ge1$. This proves the
strict bound.

## There are at least two classes disjoint from the marked set

Suppose $w=1$. Necessarily $m=2$, $e=1$, $q=t-1$ and $a=0$.
Each protected root must therefore have an unmarked exception,
including the nonclique group by the two-loss argument.
The two unprotected roots need at least two unmarked
exceptions each. Counting incidences gives $`2t\ge t+4`$,
so $t\ge4$.

Let $B$ be the members of $T$ which are not exceptional at both
unprotected roots. All unmarked exceptions at the $t$ protected
roots belong to $B$, so $`|B|\ge t/2\ge2`$. In the private
partition for any marked connector's owner with $p=b$, the
unique class disjoint from $F$ has to serve both unprotected
roots. It therefore contains no member of $B$. It follows
that all of $B$ lies in the class of that owner's connector.
Varying the owner shows that $B$ is independent and anticomplete
to all of $F$.

Omit one vertex of $B$. The strict Hall bound of the
[forest argument](OMISSION-FOREST.md#strict-hall-inequality)
matches the $q$ groups to the remaining $t-1$ members of $T$.
One of the matched vertices is in $B$, so the omitted vertex
can share its destination. In a private partition of a root
in $Q$, move just the vertices sharing a color with a marked
connector of these groups to their destinations. Two vertices
sent to the same destination are in $B$ and hence compatible.
Every group loses at most one singleton. As before this
would give a full coloring. Thus

```math
w\ge2.
```

## The shape with six or seven marked connectors

Suppose now $`K\le9`$. Since $`K=b+f+w`$, we have
$`6\le f\le7`$. Begin the removal process with the $L$
single-exception branches, where $`6\le L\le f`$. For a
branch left just after this step let $j$ be its number of
still unmarked exceptions. Summing $2-j$ over these branches
gives at least four, since the excess of branches over
connectors is at least two and each connector is exceptional
at most twice.

A branch with $j=0$ has at least three leaf connectors. It
cannot have zero or one by the earlier reduction and the
initial removals. Two are impossible by the
[three-branch tree argument](PATH-THREE-THREE-ISOLATES.md).
A branch with $j=1$ needs at least two leaf connectors. With
none it would have been removed, and with exactly one its
constraint would either follow from the leaf or fail along
with it, as in the [degree-two exclusion](PATH-THREE-THREE-ISOLATES.md#degree-two-exclusion).
Each leaf connector is available at most once on this list.
If $u,v$ count the branches with $j=0,1$ respectively, then

```math
2u+v\ge4,\qquad 3u+2v\le L\le7.
```

The only possibilities are $`(u,v)=(2,0),(1,2)`$. In both,
all other branches have $j=2$. If $L=6$, only the first
possibility occurs and the two roots with $j=0$ are protected
by their three leaf connectors, so no more removals occur.
If $L=7$ then $f=L$ already. Thus these counts describe the
final roots. Every root with $j=2$ has at most one leaf connector
and is unprotected. With one leaf connector its demand is at
least two by the leaf implication, and with none its demand
is positive. We have $m=t$ in the first case and $m=t-1$
in the second.

In each case there is a pure three-leaf star. Its center
has demand exactly two. The lower bound follows from the
leaf implication and the upper bound from sparing any
one of its three exceptional connectors. In a private
partition for the center, $p\ge d$ and all three of its
marked connectors must be nonsingletons. Hence there are
three distinct members of $T$, forming a set $Z$, assigned
to distinct compatible leaf connectors of this star.

Take a private partition for a leaf outside this star in
a different omission tree. Each class disjoint from $F$
that can serve an unprotected root has at most two members,
because that root has just two unmarked exceptions.
It cannot consist solely of members of $Z$. Otherwise
move its members to their compatible singleton connectors
in the star. This frees one color. The star tolerates the
two losses, every other branch loses at most the one class
that disappears, and the private leaf fits. Thus each
such class uses a member of $`T\setminus Z`$, giving

```math
m\le 2(t-3).
```

If $m=t$, then $`6\le t=m\le 2w\le6`$. So $m=t=6$,
$w=3$ and $f=6$. If $m=t-1$, then $L=f=7$, and
$`4\le m\le2w\le4`$. So $m=4$, $t=5$ and $w=2$.
In both cases every unprotected root has no leaf connector,
since all of them have been used at the other roots.
Equality $m=2w$ forces demand one at every unprotected
root by counting the uses of the $w$ classes.

Finally take a private partition for one unprotected root.
Its demand one forces $p=b$, so every marked connector is
singleton. The $t$ unmarked vertices use exactly $w$ classes
and these must support $m-1$ other unprotected roots.
A singleton class supports at most two. A class of size
two supports at most one, since two demand-one roots with
identical two-element exception sets would have the same
singleton tests, and both would succeed whenever either
exception is singleton. More explicitly, two such roots
would force those connectors to be exceptional only there.
Both roots have size $b+1$ and can only differ on whether
the pair itself is usable. On all partitions with $p\ge b$ their failure sets are therefore
nested. This includes every private partition, a contradiction. A class
of size at least three supports none.

With five vertices in two classes at least one class has
size at least three, so at most two roots can be supported
instead of the required three. With six vertices in three
classes the possible size lists are $`(1,1,4),(1,2,3),(2,2,2)`$.
They support at most four, three and three roots respectively,
all below five. This contradiction proves the theorem via
the cut criterion and passage to a smallest induced subgraph
of full chromatic number. It leaves the unrestricted
classification open.
