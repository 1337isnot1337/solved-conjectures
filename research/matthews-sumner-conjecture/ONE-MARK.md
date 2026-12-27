# One marked edge on an arbitrary side of a cyclic four-edge cut

The auxiliary statements below are sufficient conditions in the
investigation of [Thomassen's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/502).

* The **matching assertion** asks that in every finite simple cyclically
  4-edge-connected cubic graph, every matching of size three lie on a
  dominating cycle.
* The **avoidance assertion** asks that in every finite simple cyclically
  5-edge-connected cubic graph of order at least twelve, each specified
  vertex be omitted by some dominating cycle.

A cycle dominates if its vertices meet every edge, including the edges
incident to any omitted vertex. We use the earlier
[vertex-avoidance reduction](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ROOTED.md),
the minimum-root argument and the theorem excluding an unmarked side.
The matching and avoidance assertions are equivalent. This does not
assert that a failure of either would disprove Thomassen's conjecture.

## The minima agree after the order shift

If the matching assertion fails, take a smallest failure $K$ of order
$m$ with three marked edges. Then $m\ge8$. At order four there is no
matching of size three. At order six the only possible graph is the
complete bipartite graph with parts of size three. Indeed a triangle
would give a cyclic cut of size three, so the three neighbours of any
vertex are independent and each must meet both remaining vertices.
Every perfect matching extends to a six-cycle there.

Every cyclic four-edge cut of $K$ has an internal mark on each side
by the unmarked-side theorem. Thus by the expansion argument in
**A smallest failure of vertex avoidance**, subdividing all three
marks and adding a vertex joined to the three subdivision vertices
gives a cyclically 5-edge-connected cubic graph of order $m+4$. No
dominating cycle can omit the added vertex, since then it would visit
all three subdivision vertices and suppress to a cycle through all
three marks. Conversely, suppressing at a failed vertex in the
avoidance assertion yields a matching failure of order four less by
the vertex-avoidance reduction. This proves the equivalence and
shows that the expanded graph has minimum order among avoidance
failures. The minimum-root result now gives the following.

**Consequence.** In $K$ every cyclic four-edge cut is disjoint from
the marked edges and separates one of them from the other two.

## The one-mark side

Let $A$ be the side with internal mark $e$ of any such cut, without
assuming that $A$ is minimal under inclusion. Call the four link ends
in $A$ its ports. All paths and systems of disjoint paths below must
dominate their piece. A pairing means two such paths pairing the
four ports and containing $e$ on one of them.

**Theorem.** If $A$ has order at least six, then for every port $c$
at least two pairs among the three other ports admit a path through
$c$ and $e$. Also, at least two different pairings are available
except for the following two types of $A$.

1. A square, with $e$ one of its edges.
2. Two vertices joined by $e$ and by two further internally disjoint
   paths of length three. The four internal vertices of the longer
   paths are the ports.

The first assertion keeps the count of at least eight out of twelve
individual extra visits obtained for inclusion-minimal sides. The
second assertion has no order restriction. In either exception the
only pairing is the one grouping the two ends of each of the two
opposite port edges, taking $e$ itself as one port edge in the
square case.

### Five ports

Subdivide $e$ at $z$ to get a piece $L$ with five degree-two ports.
Every set of at least three vertices in $L$ has intrinsic boundary
at least five. For a set containing $z$, comparison with the old
set in $A$ gives an increase of at least one. For a set missing $z$,
an old set of boundary four would be a side of a cyclic four-edge
cut by the forest formula, so it would contain $e$ internally. Its
boundary has increased by two.

Thus $L$ has girth at least five. If it has order at least seven
no three ports span a path, since deleting them would leave a set
of at least four vertices of boundary at most four.

### Two required visits

Suppose $|V(A)|\ge6$. Suppress $c,z$ in $L$, and join a new vertex
$v$ to the other three ports. Call the resulting cubic graph $H$.
Denote the new suppression edges by $h_1,h_2$, treating the edge
replacing the whole three-edge path as a single request when $c,z$
are adjacent. The graph is simple by girth. For each neighbour $x$
of $v$ we want a cycle through $vx$ and the suppression edges.

Every nontrivial cut in $H$ of size at most three has size three,
with both suppressed ports represented by edges internal to the side
away from $v$. Indeed take the side away from $v$ and restore all
suppressed vertices on edges internal to it. This gives a set in
$L$ whose boundary is the cut size plus the number restored. With
none restored use the boundary bound of four for at least two vertices.
With one or two restored the set has at least three vertices, so
the bound is five. This proves the claim. If the two suppression
edges are distinct and meet, their common end cannot equal $x$,
as three ports in $L$ would span a path.

If there is no such cut, the three requests cannot form a star
and the smaller-order assertion in the single-mark note gives the
cycle. Otherwise the cuts are nested by the odd-cut argument of that
note. They separate $v$ from the suppression edges. Take the smallest
side containing those edges and contract its exterior to one vertex.
The factor is simple, has order at least four, and is cyclically
4-edge-connected by lifting cuts. The propagation argument in
**The two marks lie inside the chain**, starting at $v$ with
$\alpha=vx$, gives at least two strong choices on the exterior.
More explicitly, each choice is a pair of links admitting a path
on the exterior containing $vx$ and visiting the end of the unused
link. If $vx$ itself crosses the cut, the path uses that link at
its end. The propagation proof applies verbatim because it uses
only the smaller-order result for successive cyclically
4-edge-connected factors and the four-terminal conditions. For the
first factor $v$ serves as the initial vertex in that argument.

Require the suppression edges and a link common to two strong choices
in the contracted factor. If there is a star, its centre is the common
end $t$ of the suppression edges. Change to a different link at the
contraction. This is safe, since $t$ is visited. When the original
link to $t$ is omitted, the exterior need only supply a traversal
with $vx$ and no extra requirement on the unused link. The weak
propagation statement in the chain proof gives this for any pair
unless the omitted link itself is $vx$ running all the way across
the cuts. That exception would require $t=x$, excluded above.

We can therefore use the smaller-order assertion in the factor
and expand, obtaining the desired cycle in $H$. Delete $v$ from it,
restore the two suppressed vertices and undo the subdivision of $e$.
The resulting path uses $e$, visits $c$ and has $x$ as an endpoint.
All three choices of $x$ being possible, at least two endpoint pairs
work.

### Pairing through the mark

We give the argument for the pairing assertion also when ports are
adjacent. The goal in $L$ is to avoid a chosen partition of the
four ports other than $z$ by a pairing visiting $z$. When both
pairs of the chosen partition are nonadjacent, the proof of the
five-port lemma in **Two minimal nonsquare sides cannot split the
marks one and two** applies directly. It uses only the boundary bound
on $L$, the smaller-order assertion and the four-terminal conditions.
For order five one can also see this by taking the path between the
two neighbours of $z$ through $z$, and the edge on the remaining
two vertices.

At order at least seven, if a pair of the chosen partition is
adjacent, remove the two ports and replace them in the partition
by their other neighbours. The remainder still has boundary five
and at least five vertices. Thus the new ports are distinct from
the other three and each other, since removal of a vertex of internal
degree at most one would give boundary at most four. The two new
ports are nonadjacent by girth. Any pairing avoiding the new partition
lifts along the two deleted links. These extensions occupy both
removed vertices. Repeat for the other pair if it is adjacent and
at least seven vertices remain.

This proves the assertion except when starting with five vertices,
or with seven and two adjacent pairs. In the first case $A$ is a
square. In the second, the port $z$ has two nonport neighbours by
the three-port-path exclusion. The four ports in the adjacent pairs
each have their remaining neighbour among these same two nonports.
In each pair they go to different nonports by girth. This gives
exactly the second type in the theorem. In that type using $e$
connects one port at each of its ends, leaving two ports that must
be joined directly. This forces the stated pairing and it is attained.
The square case follows by the two opposite edges. This proves the
theorem.
