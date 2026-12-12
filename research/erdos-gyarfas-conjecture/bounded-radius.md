# Prescribing a high vertex by the distances to its neighbors

**Partial result for [Erdős problem 64](https://www.erdosproblems.com/64).**
Written proof, 12 December 2026, [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
No independent review or formal verification. We use a written
two-terminal theorem of EvanDashRust.

## Statement

Graphs are simple. Path length counts edges, and all paths, cycles and
rays are simple unless otherwise indicated. Let $T$ be **any** infinite
set of positive even integers containing 2 and 6.

**Marked path theorem.** Given integers $\Delta\ge 2$ and $R\ge 0$,
there exists $L=L(T,\Delta,R)$ with this property. Let $F$ be a finite
2-connected graph, and $A$ a set including all its degree-two vertices.
Suppose a ball of radius $L$ in $F$ satisfies all of the following.

1. Some vertex is at distance $L$ from the center of the ball.
2. All its vertices have degree at most $\Delta$ in $F$ and are at
   distance at most $R$ from $A$ in $F$.
3. It contains no cycle of length 4 or 8.

Then inside the ball there is a path of length in $T$ between two
distinct members of $A$. The ball need not be 2-connected.

**Application to one vertex.** Let $G$ have minimum degree at least
three and no cycle of length 4 or 8. Fix $x$ such that $F=G-x$ is
2-connected. Take $A=N_G(x)$ and $`T=\{2^k-2:k\ge 2\}`$. If the ball
conditions hold then a cycle of length a power of two passes through
$x$. In particular this holds when $G$ is sufficiently large, the
eccentricity of $x$ in $G$ is at most $R+1$, and $F$ has maximum
degree at most $\Delta$. Indeed the eccentricity condition puts
every vertex of $F$ within distance $R$ of $A$ in $F$, and a ball
of radius $L$ has bounded size. The degree of $x$ is unrestricted.
One can prescribe any infinite list of even cycle lengths containing
4 and 8 in place of the powers of two, by subtracting two throughout.

**Several deleted vertices.** Suppose $G$ has no cycle of length a
power of two at least four. Let $X$ be any vertex set, and $F$ any
2-connected subgraph disjoint from $X$ with maximum degree at most
$\Delta$, where every degree-two vertex of $F$ has a neighbor in $X$.
Take $A$ to be the vertices of $F$ with a neighbor in $X$. If $F$
has sufficiently large order, the number of vertices whose entire
radius-$`L`$ ball in $F$ lies within distance $R$ of $A$ is
$O_{\Delta,R}(|X|)$, using the dyadic choice of $T$. Consequently
for some positive constants $c,C$ depending only on $\Delta,R$,

```math
|\{v\in V(F):\mathop{\mathrm{dist}}_F(v,A)>R\}|
    \ge c|V(F)|-C|X|.
```

For the last inequality assume $F$ sufficiently large as above. Use a
maximal disjoint family of those balls. Each supplies a path between
members of $A$. Extend at both ends to $X$ to get a link of power
length at most the ball size plus one. Its ends are distinct by
cycle avoidance. At any one length there are $O(|X|)$ disjoint-interior
links by the [uniform subdivision bound](hub-deletion.md#a-comparison-and-a-link-count).
There are only boundedly many lengths. The radius-$`2L`$ balls with
the same centers cover all eligible centers, and every other center
lies within distance $L$ of a vertex counted on the left. This proves
both estimates. In particular one may take $F=G-X$ whenever $G$ has
minimum degree three and the connectivity and upper degree conditions
hold. This application uses the powers of two for the link count.

## Inputs and proof strategy

The finite result will follow by taking an infinite limit about
the centers. Working in an infinite graph lets us extend a path on
one side after any finite number of choices, provided the construction
keeps access to an infinite component. We find two routes with a
controlled difference in length, and repeat with new moduli. There
is one small exception, a pentagon whose two marked vertices supply
three consecutive starting lengths. A final parity argument uses the
distance bound after all the choices have been made.

We use the following written input from EvanDashRust,
[Clean strands, 12 December branch](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/clean_strands.md)
and its [interior edge lemma](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/interior_weights.md).
Let $P$ be finite, with terminals $u,v$, 2-connected upon adding $uv$,
and with no 4- or 8-cycle. Of the nonterminal degree-two vertices,
designate $d$ as exceptional. Between any two others forbid simple
paths of lengths two and six. If all simple terminal paths agree in
length modulo an integer $g>2$, then

```math
|V(P)|+|E(P)|\le 3000(d+1).
```

If $d=0$ then $P$ is just a path of at most three edges. The artificial
edge is used only for connectivity in this statement.

Our cycle argument builds on the
[parallel classes of eg14, Lemma 4](https://github.com/1337isnot1337/solved-conjectures/blob/7937f878d0560241ec6e7959526bce3cee156609/research/erdos-gyarfas-conjecture/FRONTIER-RETURNS.md#returns-to-a-frontier).
Here some cycle vertices have no exit, the two destinations are a
fixed starting point and an infinite continuation, and we choose
the length difference after specifying a modulus.

## The limit

Assume the theorem fails. Take balls with radii tending to infinity
under conditions 1–3, with no required path inside them. There are
only finitely many possible marked rooted balls of each fixed radius
in the eventual degree bound, so diagonal selection gives an infinite
connected marked graph $M$ of maximum degree at most $\Delta$. It has
the following properties.

- Its minimum degree is at least two. Every degree-two vertex is
  marked, and all vertices have distance at most $R$ to the marks.
- It has no 4- or 8-cycle, and no path of length in $T$ between
  distinct marks.
- After deleting any one vertex there is no finite component.
  Indeed such a component with its entire neighborhood would already
  appear in the large finite 2-connected graphs.

We can require one additional recurrence property. Take a minimal
nonempty closed family of such rooted marked graphs closed under moving
the root to any vertex. It exists by compactness, since intersections
of nested nonempty closed families are nonempty. Each property above
is closed under local convergence. In particular a forbidden finite
component is detectable in a finite ball. Infinity is preserved since a
connected finite limit would show its whole vertex set and the absence
of further neighbors in a bounded ball. In this family any fixed
marked ball that occurs anywhere occurs at uniformly bounded distance
from every vertex in the family. Otherwise move the root to positions arbitrarily
far from occurrences and take a limit. The graphs omitting this ball
everywhere form a proper nonempty closed family invariant under moving
the root. Choose $M$ in the minimal family.

**Every sufficiently large ball in $M$ contains a cycle.** Here is
a direct tree argument. A mark has no prescribed degree above the
minimum. No vertex has two marked neighbors, by $2\in T$. In a rooted
tree ball, an unmarked internal vertex has at least two children, so
a downward path can always continue through unmarked vertices once
it is at one. From a marked site it can get to an unmarked site in
at most two further steps, since three consecutive marks are impossible.

Choose a large depth $h$. For each integer $t$ from $h-R$ to $h+R$
reserve a different earlier depth $t-d_t$ where $2d_t\in T$. One
can arrange that these depths are at least four, are pairwise at
distance at least four and are all below $h-R$. Indeed choose the
$2R+1$ values of $d_t$ first, all larger than $2R+4$ with gaps
larger than $2R+4$, and then fix $h$ sufficiently large.

In a tree ball of radius $h+R$ follow a descending path from
the root. At each reserved depth arrive unmarked. At most one child
can have a marked descendant at level $t$, counting the child itself
as a possible descendant. Otherwise two marks have a path of length
$2d_t$. Take a different child and recover an unmarked route before
the next reservation. At depth $h$ every vertex at distance at most
$R$ is a descendant in the chosen child branch for its own level $t$.
The whole connecting path is in the ball. Thus no mark is within
distance $R$, a contradiction. Fix $r_0=h+R$.


## Two forward choices

A state consists of an infinite connected induced subgraph $H$ of $M$,
a vertex $b$ of $H$ and a finite set $S$ of $H$ containing $b$ and
every vertex with a neighbor outside $H$. One can advance along a
finite simple path from $b$ to a new position, keeping an infinite
connected induced graph that meets that path just at its last vertex.
Only finitely many new boundary sites arise after deleting a finite
set and retaining a component. We will also pass through a cutvertex,
in which case only that cutvertex can have new losses. Throughout,
$S$ may include extra sites.

**Forward choices lemma.** For every integer $g>2$ there is a finite
$W_g$, independent of the state, such that after a possible advance
we can do one of the following.

1. Take two alternative paths with the same start and finish and
   lengths differing by a positive amount at most $W_g$ not divisible
   by $g$.
2. Only for $g=3$, use a five-cycle with start at position 0 and exit
   at 1 or 4, with 2 and 3 marked. The two arcs differ in length by
   three. We may instead start at a mark on this cycle, with lengths
   1, 2 and 3 all available to the same exit.

In each case there is a common continuation to infinity meeting the
whole construction only at its finish. In case 2 the new starts can
discard any earlier prefix. After deleting the used finite set except
for the finish we keep an infinite component containing the finish.
Thus consecutive choices can be used independently on a simple path.

We give the proof in several cases. All constants may depend on
the chosen $M,T,\Delta,R$.

### A recurring finite piece with two attachments

Suppose there is a finite connected induced subgraph $P$ of $M$
containing a cycle with at most two vertices having a neighbor
outside $P$. There must be exactly two such vertices $u,v$, since
$M$ is infinite with no finite component behind a single vertex.
Adding $uv$ makes $P$ 2-connected. Indeed after any deletion in $P$
each surviving component must contain a surviving attachment, and
these are joined after adding $uv$. The two-terminal theorem with
$d=0$ now gives two terminal paths differing by at most $|V(P)|$
and incongruent modulo $g$. The interior degree-two vertices have
their full $M$-degrees and are marked, as required. The finite
piece with its attachments is detectable in a finite ball. By
recurrence we can find a copy arbitrarily far from $S$ in $H$.

There are disjoint connections from $u,v$ to $b$ and to infinity,
in either order, avoiding $P$ internally. For precision, take a
finite connected set containing $S$ and all its connecting paths to
$b$. For each vertex of this set include also all finite components
of $H$ left by its single deletion in a second finite set. Place
$P$ outside both sets. Deleting a single vertex cannot leave a
surviving part of $P$ in a finite component missing $b$. Indeed such
a component would have to meet $S$ by the property in $M$, so the
deletion hits one of the fixed connecting paths, contrary to the
placement. Here if $b$ itself is deleted the finite component would
still have to meet $S$.

To construct the connections use a finite region containing $P$,
the fixed paths and $b$. Add to it all finite components of its
complement, still finitely many by local finiteness. Attach a new
destination $z$ to each site in the region with a neighbor outside.
No single deletion separates $P$ from both destinations $b,z$.
If $z$ is deleted use connectedness of the region, chosen connected
initially. For any other deletion a surviving vertex of $P$ can
either reach $b$ or leave the region. Vertex Menger gives two
disjoint paths to distinct destinations. Truncate at their last
visits to $P$, which are the two attachments. Replace the last edge
to $z$ by an edge leaving the region and continue on a ray in that
infinite component. This proves the lemma in this case.

Henceforth assume there is **no finite cyclic piece with at most
two attachments** in $M$. In particular a connected finite induced
piece with at most two attachments is a path of length at most three.
Indeed it must be a tree, each leaf must be an attachment by the
minimum degree, and three consecutive degree-two vertices violate
the restriction on marks.

### Preparing the starting vertex

If some deletion of $v$ in $H$ produces two or more infinite
components, take one $U$ not containing $b$. Advance to $v$ by
a path avoiding $U$ and restrict to $`H[U\cup\{v\}]`$. Take $v$ as
the new start and $`(S\cap U)\cup\{v\}`$ as the new boundary set.
Stop if this set has just the start. Otherwise this operation can
continue only finitely often. Order the following data
lexicographically.

- The number of sites of $S$ other than $b$.
- The sum of their distances from $b$ in $H$.
- The number of infinite components of $H-b$.

If the first number does not decrease, all old boundary sites
other than $b$ are retained in $U$. When $v\ne b$ every shortest
path to them goes through $v$, so the second number decreases.
When $v=b$ the last number decreases to one with the first two
unchanged. We arrive either at a state with $`S=\{b\}`$ or at one in
which no single deletion splits off two infinite components.

### Only the start may have lost neighbors

Assume $`S=\{b\}`$. There is a cycle in $H$ by the tree argument
applied far from $b$. Take a shortest path to a vertex $a$ lying
on a cycle. Each earlier edge on the path is a bridge, by the
choice of $a$. In $H-a$ take the component containing the rest of
that cycle and retain it together with $a$. The component is infinite
by the single-deletion property of $M$, as it avoids the earlier
path and has no neighbor in $M$ outside the component except $a$. The new
graph has start $a$, all other degrees intact, and is connected
after deleting $a$.

Among cycles through $a$ choose one, $D$, minimizing the order of
the union of the cycle with the finite components left by its
deletion, breaking ties by cycle length. Call a vertex of $D$
other than $a$ an exit if it has a neighbor in an infinite component
off $D$. There is at least one exit since the graph minus $a$
is infinite and connected.

In fact every site on $D$ except $a$ and the exits has degree two.
Here are the details. Regard chords as well as components off $D$
with their incident edges as bridges of this cycle. A finite bridge
has at least two feet, since a nonempty finite component attached
only once contradicts the single-deletion property in $M$. Between
two feet one can replace either arc not containing $a$ internally
by a path through the bridge. If the discarded arc contains an
exit internally this strictly reduces the minimized order. The old
infinite components remain available and the discarded exit joins
one. Thus the feet of each finite bridge lie in a single closed
interval between consecutive sites in the cyclic list consisting
of $a$ and the exits. Indeed in the linear order cut open at $a$
there can be no exit strictly between the first and last other
feet. If $a$ is itself a foot, each other foot must be the sole
exit, by considering both arcs.

If there is only one exit, the entire cycle with its finite bridges
is a finite cyclic piece with at most two attachments in $M$. This
is impossible. Otherwise each such interval together with its
finite bridges has at most the two endpoints as attachments.
Any finite bridge there would make the piece cyclic. Thus there
are none, proving the degree assertion.

Write $m=|D|$ and number its sites cyclically from $a=0$. The
nonexits other than $a$ are marked. In any five consecutive
positions away from $a$ there are two adjacent exits. Indeed a
four-letter word of exits and nonexits without adjacent exits or
nonexits at distance two must be exit, nonexit, nonexit, exit,
and cannot extend to a fifth position. For $m\ge6$, take five
positions centered at $\lfloor m/2\rfloor$. The signed differences
$m-2j$ at two adjacent exits $j$ differ by two, so one is nonzero
modulo $g$ and has magnitude at most five. Use the corresponding
arcs and continue from that exit to infinity off $D$.

For $m=3$ every exit works, and $m=4$ is forbidden. For $m=5$
either site 2 or 3 works if it is an exit. Otherwise both are
marked and 1 and 4 must be exits, since a mark cannot be two
steps from another mark. Their differences have magnitude three.
This gives the second option for $g=3$ and the first otherwise.
To exit at 1 the marked starts give the paths $2,1$ and $3,2,1$
and $3,4,0,1$. Reverse the numbering for the other exit.


### When no single deletion separates two infinite components

We first record a boundary observation. Beyond some finite set
depending on the state, no cycle $D$ can be separated from $b$ and
infinity together by at most two vertices $Z$. By separation here
we mean that every component of $H-Z$ containing a vertex of $D-Z$
is finite and misses $b$, allowing $b\in Z$.

To prove this, take a fixed finite connected set $K$ containing $S$.
Consider $D$ outside $K$. If the finite components in question all
miss $S$, their union with $Z$ is a finite cyclic piece after taking
the connected component containing $D$, with all attachments in $Z$.
Thus some such component meets $S$, forcing a vertex $v$ of $Z$
on $K$. There are finitely many possibilities for $v$ and the site
$s$ of $S$ in that component.

In $H-v$ the union of the finite components containing $s$ obtainable
by deleting at most one more vertex is finite. If the component of
$s$ in $H-v$ is infinite, fix a ray from $s$ in it. Every further
deletion cutting $s$ off from infinity must be on this ray. Were
there infinitely many such vertices, write $U_i$ for the finite
component of $s$ after deleting the $i$-th such vertex $w_i$ in
order. These components are nested and exhaust the component of $s$
in $H-v$, since every fixed path from $s$ eventually avoids $w_i$.
Choose $i$ so that $U_i$ contains all sites of $S$ and neighbors
of $v$ in that component. For $j$ much larger, take the portion of
$U_j$ outside $U_i$ and add $w_j$. The connected piece containing
the ray segment from $w_i$ to $w_j$ has no possible attachments in
$M$ except those two ends. Indeed $w_i$ separates it from $U_i$
and $w_j$ bounds $U_j$ in $H-v$. This contradicts the three-edge
path bound above. The finite-component case is immediate. This
proves the observation.

#### A cycle leaving a route to infinity from the start

First suppose there are arbitrarily remote cycles whose deletion
leaves $b$ in an infinite component. Start with one avoiding a
finite connected set containing $S,b$ and the exceptional region
of the observation. This set belongs to the infinite component
of $b$ after deletion. Within the cycle together with all finite
components of its complement in $H$, choose a cycle $D$ minimizing
the order of its corresponding union, breaking ties by cycle length.
The previous infinite components are still outside the new union,
and $b$ still reaches infinity.

There are at least three sites of $D$ with neighbors in infinite
components of $H-D$. Otherwise these sites give the separation
just excluded. The cycle has no chord and $H-D$ has no finite
component. Indeed a finite component would have two or more feet
by the single-deletion property in $M$ as it misses $S$. A path
through it, or a chord, can replace the arc between two feet that
contains a third site with access to infinity. This decreases
the union size. Thus the sites with an outside neighbor, called
exits, are precisely the vertices of degree at least three on $D$.
Every other site on $D$ is marked.

Call two exits compatible if they have disjoint paths, one to $b$
and the other to infinity, internally outside $D$ and meeting $D$
only at their starts. A path to infinity means a ray. Incompatibility,
including equality, is an equivalence relation. Given a compatible
pair and another exit, follow a ray from the latter off $D$. If it
meets one of the disjoint paths, continue along the first one met.
Otherwise pair it with the path to $b$. In all cases this exit is
compatible with at least one of the original pair, proving transitivity.

There are at least three classes. To see this, let $Y$ be a class
with a route to $b$ off $D$. A single vertex blocks all its routes
to $b$ and to infinity, allowing the blocker to be $b$ or a starting
site. Here is a finite Menger argument for this assertion.

Take the exits of $Y$ as sources with edges directed only outward,
use $H-D$ beyond them, and stop paths to $b$ on arrival. Fix one
source-to-$`b`$ path. If no vertex blocks all routes, for each vertex
of this path choose a route from some source avoiding it to $b$ or
to infinity. In $H-D$ take a finite region containing the portions
there of the initial path and all the chosen finite paths, and all
neighbors there of the sources. Adjoin every finite component left
outside this region in $H-D$. Only finitely many arise since $H-D$
has no finite component and the region has finite boundary. As before,
add a new destination $z$ at all sites with an edge leaving the enlarged
region. The initial path and the avoiding routes, stopping the rays at
their first departures, rule out a single vertex blocking both
destinations. Menger gives paths from two sources to $b$ and $z$,
disjoint including their ends. The last edge to $z$ extends instead
to infinity outside the region, contrary to incompatibility. This
proves the assertion. A ray that passes through $b$ can always be
stopped there for this argument.

If there were at most two classes and both, or the only one, could
reach $b$, their blockers would contradict the boundary observation.
Indeed any route from a surviving cycle site to $b$ or infinity has
a last exit. Otherwise there is just one class reaching $b$, since
some route exists. Call its blocker $v$ and let $B$ be the infinite
component of $H-D$ containing $b$. The blocker is either in $B$ or
one of the exits reaching $B$, by the initial path. After deleting
$v$ there remains an infinite component of $B-v$, by local finiteness.
It cannot be reached from $D-v$ since a last exit into it would
reach $B$ and have a ray avoiding $v$. But a member of the class
not reaching $b$ has a ray in another component of $H-D$, disjoint
from $v$. We have split off two infinite components by one deletion,
a contradiction.

We now find compatible exits cutting the cycle into arcs differing
by at most 11 and incongruent modulo $g$. Put $m=|D|$. Every five
successive positions contain two adjacent exits, by the argument
above using the absence of two marks at distance two. For $m=3$
at least two exits are adjacent as well.

Suppose the desired choice is impossible. If $m\le11$, fix an
adjacent pair of exits. Any other exit has signed arc differences
to them that differ by two, using consistent cyclic order. At least
one difference is nonzero modulo $g$, so that exit belongs to one
of the two fixed classes. For $m\ge12$ use any six consecutive
positions $I$ and their translate $J$ by $\lfloor m/2\rfloor$
around the cycle. Every signed arc difference between $I$ and $J$
has magnitude at most 11. Starting with any adjacent pair of exits
in $I$, the same argument puts all exits of $J$ in their two
classes. Use an adjacent pair in $J$ to return to all exits of $I$.
Shift $I$ one step and repeat, since the five overlapping positions
contain an adjacent pair. This puts the entire cycle's exits in
at most two classes, impossible. The two compatible connections
and the two arcs give the required forward choices.

#### Every distant cycle separates the start from infinity

It remains to consider the case in which every cycle outside a fixed
finite set leaves $b$ in a finite component on deletion. Fix a
geodesic ray from $b$, obtained by taking limits of shortest paths.
Every sufficiently distant vertex is within $r_0$ of the ray.
Indeed its radius-$`r_0`$ ball is disjoint from the boundary and the
fixed set, so it contains a cycle that must hit the ray. Consequently
each sufficiently distant distance layer from $b$ has order at most
a fixed $M_0$ depending only on $\Delta,r_0$. A site of layer $i$
is near one of at most $2r_0+1$ sites of the ray with indices from
$i-r_0$ to $i+r_0$.

Take the portion of $H$ on consecutive layers $i$ through $i+t$,
starting sufficiently far out. Here $t$ is a fixed large integer
to be chosen. Use the component $Q$ containing the ray segment
and let $u$ be its first ray site. Use as exits the sites on the
last layer with a neighbor in an infinite component beyond the last
layer. At least the last ray site is an exit. Two incongruent paths
in $Q$ from $u$ to the same exit would suffice, since we can use the
same initial ray segment before $u$, then go to infinity beyond
the last layer. The difference is at most $(t+1)M_0$.

If there are no such paths, join each exit $w$ to a new vertex
$z$ by a private path of length from 9 through $g+8$ so that all
$u$-to-$`z`$ paths agree modulo $g$. This works since the residue to
each $w$ is fixed. Keep only the union $P$ of simple $u$-to-$`z`$
paths. This union becomes 2-connected on adding $uz$, since it
is a union of cycles containing that common edge. It contains the
ray segment. No 4- or 8-cycle uses a new path.

There are at most $(g+11)M_0$ exceptional nonterminal bivalents of
$P$ if only original bivalents of $M$ are declared clean. Indeed
the new paths add at most $(g+7)M_0$ vertices and the two boundary
layers cost at most $2M_0$. Any other site losing degree lies at
an attachment of a component discarded from $Q$. Each such component
has only one attachment to $P$ and there is no omitted edge between
sites of $P$. For if two distinct sites could be joined by an
omitted path, extend it to a terminal path by disjoint connections
in $P$ to $u,z$, which exist by 2-connectivity after adding $uz$
and vertex Menger. The connections do not need the added edge
because they end at distinct terminals. Every discarded component
meets a boundary layer, as otherwise it is finite behind just one
site in $M$. This accounts for at most $2M_0$ more attachments.
Paths of length two or six between clean sites cannot use a long
added path, and are forbidden in $M$.

Choose $t>3000((g+11)M_0+1)$. The two-terminal bound applied to
$P$ contradicts the retained ray segment. This finishes the proof
of the forward choices lemma. In bounding $W_g$ we used only the size
of one recurrent piece if present, the constants 5 and 11 and the
bounded layer calculation. No bound is needed for the initial advance
or the lengths of the connecting paths.


## Combining many choices

Start with a marked vertex and the whole graph $M$. Maintain a finite
family of paths ending at the current start $b$, disjoint from the
current state except there. A path of length zero is allowed as a
prefix. All advances and choices append to every current alternative.
A new start at a mark discards the earlier path.

First note why an interval of starting lengths from marks would suffice.
Suppose lengths from $a$ to $a+2R$ inclusive are available at $b$,
with all paths ending there. Take a geodesic ray in the current state
from $b$. For all sufficiently large indices $j$, the ray site of
index $j$ has a path of length at most $R$ to a mark in the state.
Indeed a ray eventually avoids the finite radius-$`R`$ neighborhoods
of all boundary sites. Take the last intersection of this short
path with the ray in its order from index $j$ to the mark. Write $i$
for its ray index and $\ell$ for the remaining length to the mark.
The geodesic property gives

```math
|i-j|+\ell\le R,\qquad j-R\le i+\ell\le j+R.
```

Choose a large $N\in T$ and $j=N-a-R$. Some starting length plus
$i+\ell$ equals $N$. The appended path is simple and ends at a fresh
mark, a contradiction.

Next we show that from any state we can obtain arbitrarily long
arithmetic progressions of step two in the lengths **added** from
its starting point to a later one, with the same future available.
Work under the standing assumption that no forbidden marked path
exists.

Form a group of choices as follows. First request the lemma with
$g=4$, recording the positive length difference. If the gcd of the
differences so far exceeds two, request the lemma with that gcd
as the next modulus. Each ordinary choice strictly reduces the gcd
after the first step. Finish the group on reaching a gcd of one
or two, or on encountering the special pentagon option. All lists
of differences belong to a fixed finite family. After the first
step the modulus is at most $W_4$, and the number of further steps
is bounded by $W_4$. The amount of advance between steps is irrelevant
to these lists.

Form groups repeatedly. If the pentagon option occurs arbitrarily
often, start afresh with the three consecutive lengths at its first
occurrence. Each later occurrence gives an independent increase
of three, choosing the shorter option elsewhere. This supplies an
arbitrarily long interval of starting lengths, already impossible.
Thus an ordinary list repeats arbitrarily often. Its differences
have gcd one or two. By Bézout a fixed integer combination of
these differences is two. With enough repeats one can realize
both sides of this combination by using the positive and negative
coefficients separately as numbers of longer choices in distinct
repeats, with short choices otherwise. This gives two totals differing
by two. Repeat this construction on disjoint groups to get the
asserted progression, always keeping the old prefix. Only finitely
many groups are used in any resulting path.

Finally take a progression of lengths $a,a+2,\ldots,a+2R$ from the
original mark to a common later start. Make the same geodesic
construction as above with $N\in T$. If $N-a-i-\ell$ is even we
are done. Otherwise two paths to the ray site of index $i$ are
available from marks, of lengths $a+i$ and $\ell$, with opposite
parities. For the second one reverse the short final segment.
Both paths avoid the rest of the ray, so a common infinite state
remains after deleting their vertices except for the new start.
Use the progression argument again, now for a span exceeding
$|a+i-\ell|+2R+2$. Its two translates by the opposite-parity
lengths give an interval of at least $2R+1$ consecutive integers.
The interval argument yields a forbidden path. This contradiction
proves the marked path theorem.

## Scope

The proof uses a bounded degree in the marked region and the absence
of finite parts behind one vertex in the limit. One cannot infer this
last condition just from minimum degree in the original graph.
The radius and degree bounds are fixed before the order threshold
is chosen. The proof does not give the Erdős–Gyárfás conjecture
for an arbitrary graph or an effective order threshold.

The result is separate from the fixed small diameter theorems of
[Carr](https://arxiv.org/abs/2605.22844) and
[Uyar, December revision](https://doi.org/10.5281/zenodo.24765073).
It uses neither an expansion assumption as in
[the one-apex expander argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/ApexMarkedStrands.md)
nor minimum-order counterexample comparisons. The additional
assumptions and the prescribed vertex matter.
