# From four-terminal failures to a vertex missed by no dominating cycle

This is a reduction for [issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
A cycle dominates a graph when its vertices meet every edge. All graphs
here are finite and simple. Cyclic edge connectivity at least $k$ means
that the graph is connected and every cut separating two sides with
cycles has at least $k$ edges.

**Theorem.** Suppose a cyclically 4-edge-connected cubic graph of order
$N$ has no dominating cycle. Then there is a cyclically 5-edge-connected
cubic graph $G$ of order between 12 and $N$, with a vertex $y$ and an
incident edge $xy$, satisfying the following properties.

* No dominating cycle of $G$ omits $y$.
* At most one pentagon contains $xy$. If there is one, its five neighbours
  outside it are distinct and pairwise nonadjacent.

The first conclusion includes the possibility that $G$ itself has no
dominating cycle. If one starts instead with two independent edges in a
cyclically 4-edge-connected cubic graph of order $N$ that lie on no common
dominating cycle, the same conclusions hold with upper bound $N+2$.

Thus a sufficient condition for
[Thomassen's conjecture](https://doi.org/10.1002/jgt.3190100308)
would be the following vertex-avoidance statement. In a cyclically
5-edge-connected cubic graph of order at least 12, for each specified
vertex there is a dominating cycle omitting it. The cycle must meet
**all** the edges of the original graph, including those incident to the
omitted vertex. It would even suffice to test the vertices with an
incident edge as in the theorem. The proof does not establish this
sufficient condition.

## The four-terminal input

Use the [four-terminal descent](https://github.com/1337isnot1337/solved-conjectures/blob/ba2ebdce8e1a9acf62b956c83dd519a1f2157621/research/matthews-sumner-conjecture/FOUR-EDGE-CUT.md)
and the [three-edge-cut lemma](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md).
The three path conditions are restated in the
[note on uniqueness of a three-edge separation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/matthews-sumner-conjecture/ONE-CUT.md).
Let $H$ have minimum order $n$
among admissible fragments violating any one of them. The descent gives
$n \le N-2$ in the first case of the theorem and $n \le N$ in the second.
It gives these bounds by deleting two adjacent vertices in the first
case and the two specified edges in the second. The order exclusion in
the three-edge-cut argument gives $n \ge 10$.

To close $H$ according to a partition of its terminals into two pairs,
add adjacent vertices $x,y$ and join each of them to one pair. The
descent shows that a closure can fail to be cyclically 5-edge-connected
only if a cut of three edges in $H$ separates the two pairs. Conversely
for the argument below we need only the following observation. If a
pentagon in the closure contains $xy$, it runs through a common neighbour
in $H$ of terminals belonging to opposite pairs. These two terminals and
that neighbour form a three-vertex side of a three-edge cut.

## Eliminating the pairing case by changing the deleted edge

Suppose condition 1 fails. Name the terminals $a,b,c,d$ so that neither
of the two pairings joining $a,b$ across to $c,d$ is available. Close
with $x$ joined to $a,b$ and $y$ to $c,d$, and call the resulting graph
$L$. The three-edge-cut lemma excludes every three-edge separation of
the terminals two and two, since condition 1 holds in the presence of
any such separation. Thus $L$ is cyclically 5-edge-connected.

There is no dominating cycle of $L$ visiting both $x,y$ but avoiding
the edge $xy$. Deleting these vertices from such a cycle would give
one of the forbidden pairings.

Now delete $x,a$ from $L$. Write $r,s$ for the other neighbours of $a$.
The new fragment $J$ has terminals $b,y,r,s$. These are distinct since
the original terminals of $H$ are nonadjacent. The fragment is admissible.
Indeed a set of at least two vertices of $J$ has at least two vertices
outside it in $L$. Its boundary is the cut size in $L$, at least four by
cyclic connectivity if both sides contain cycles, and at least four also
if one side is a forest on at least two vertices.

If condition 3 held in $J$, there would be a dominating path from $b$
to one of $r,s$ visiting all four terminals. Close the path by the edges
from its last vertex to $a$, from $a$ to $x$, and from $x$ to $b$.
This visits $y$ and goes through $x$ without using $xy$. It dominates
$L$ since every edge outside $J$ touches $x$ or $a$. This is impossible.

Consequently $J$ fails condition 3. It has order $n$, so it too has
minimum order among all failures. We may therefore work from now on
with a minimum failure of condition 2 or condition 3.

## Forcing a specified vertex

If condition 3 fails, choose a deficient pair $a,c$ and denote the other
terminals by $b,d$. If condition 2 fails, use a failed request from $a$
to $c$ through $d$, with $b$ the remaining terminal. In either case
there is no dominating path from $a$ to $c$ visiting all four terminals.

Close the fragment with $x$ joined to $a,c$ and $y$ to $b,d$. This
closure $G$ is cyclically 5-edge-connected. For condition 3 the
three-edge-cut lemma excludes all three-edge separations of the
terminals two and two. For condition 2 it says that any such separation
has $b$ and one of $a,c$ together on its small side. Neither can obstruct
the chosen closure.

A dominating cycle avoiding $y$ must visit $x,b,d$ to dominate the three
edges at $y$. At $x$ it uses both $xa$ and $xc$. Removing $x$ from the
cycle gives the impossible path. In the case of condition 2 the same
argument even excludes a cycle avoiding $y$ and meeting every edge of $G$
except possibly $yb$, since $d$ would still be visited.

Finally, each pentagon through $xy$ gives a three-edge separation as
above. By uniqueness there is at most one such separation. Its small
side determines the pentagon. The five exterior neighbours are exactly
the five independent ports of the large side, by the same uniqueness
theorem. This proves both assertions.

## A smaller graph with three specified edges

There is another way to phrase the remaining question. In the graph $G$
delete $y$ and suppress each of its three neighbours, replacing the two
other edges at that neighbour by one edge. This gives a simple cubic
graph $K$ and a matching $M$ of three new edges. Indeed $G$ has girth at
least five, since a triangle or four-cycle in a cubic graph of this order
has a cyclic cut of size at most four. In particular the six outer
endpoints are all distinct, and no new edge duplicates an old edge.

The graph $K$ is connected. Otherwise some component of $G-y$ has just
one edge to $y$, which would be a bridge between two sides containing
cycles. Suppression preserves connectivity. Also $K$ is cyclically
4-edge-connected. To lift a cyclic cut of $K$, put each subdivision
vertex on the side containing both its endpoints if they are together.
For an edge crossing the cut either side is possible. Put $y$ on a side
containing at least two subdivision vertices. This adds at most one cut
edge, and both cycles survive. A cyclic cut of size at most three would
contradict the cyclic connectivity of $G$. The same argument shows that
every cyclic four-edge cut of $K$ must have a member of $M$ internal
to each side, since otherwise all three subdivision vertices can lie on
the same side.

There is a dominating cycle of $G$ avoiding $y$ if and only if there is
a dominating cycle of $K$ containing all three edges of $M$. One direction
suppresses the three forced two-edge segments of the cycle. For the other,
expand all three edges. Each edge at $y$ is then dominated by its other
endpoint. Thus the theorem also yields a three-edge obstruction in a
graph four vertices smaller than $G$. Requiring those three edges is a
stronger demand than merely finding a dominating cycle.

## Restrictions on the matching

Write $e_x,e_b,e_d$ for the new edges obtained by suppressing $x,b,d$
respectively. These are the neighbours of $y$ before the suppression.
The preceding construction gives the following additional restrictions.

**Every pair works.** The graph $K$ has order $n-2$. Deleting any two
independent edges gives an admissible fragment, by the
[boundary calculation for two edges](https://github.com/1337isnot1337/solved-conjectures/blob/ba2ebdce8e1a9acf62b956c83dd519a1f2157621/research/matthews-sumner-conjecture/FOUR-EDGE-CUT.md#returning-to-the-cubic-graph).
By minimality, condition 1 provides two paths pairing the four endpoints
across the deleted edges. Restoring the edges gives a dominating cycle
through both. More generally take a two-edge path centred at $v$ and an
edge $f$ independent of the third edge at $v$. Delete that third edge
and $f$. Condition 2 joins the ends of $f$ through $v$ by a dominating
path. Restoring $f$ gives a dominating cycle containing both the
two-edge path and $f$, since $v$ dominates the remaining deleted edge.

**The six endpoints induce few edges.** Call an edge between two
different members of $M$ a join. Each join corresponds to a pentagon
through $y$ in $G$. Its endpoints are the two vertices of that pentagon
at distance two from $y$. Conversely each such pentagon gives one join.
If there is no pentagon through $xy$, all joins run between $e_b$ and
$e_d$. They form a matching of size at most two since $K$ has no triangle.
A triangle would have cut size three and the complement could not be
a forest, as $K$ has at least eight vertices.

Otherwise relabel $a,c$ if needed so that the unique small side is
$a,g,b$. Use the notation $i,k,j$ for their respective neighbours in
the large side. Now $e_x=ac$ and $e_b=gj$. The only join touching $e_x$
is $ag$. No join from $g$ to $e_d$ is possible. It would make $k$
adjacent to $d$ on the large side, contrary to independence of the ports.
At most one join from $j$ to $e_d$ is possible by the triangle exclusion.
Thus in this case the six endpoints induce either a four-vertex path and
a separate edge, or a six-vertex path. In all cases the joins form a
matching of size at most two.

**Additional obstruction for condition 2.** In this case every
dominating cycle through $e_x,e_d$ in $K$ visits exactly one endpoint of
$e_b$. Indeed domination requires at least one. If it visited both, expand
the marked edges used by the cycle. Even if $e_b$ was unused, both edges
of the corresponding two-edge path would be dominated. The resulting
cycle would avoid $y$ and dominate every edge of $G$ except possibly
$yb$, which was excluded above.

**Two closures for condition 3.** If this is the failed condition,
there are two deficient pairs sharing an endpoint. We can run the
construction for each, since there is no three-edge separation of the
terminals two and two. The edge $xy$ is on no pentagon in either closure.
No claim of nonisomorphism is needed.

This is an unreviewed written reduction. The equivalence between the
unrestricted cubic dominating-cycle conjecture and the line graph and
claw-free graph conjectures is
[Broersma et al., Theorem 2](https://ris.utwente.nl/ws/files/6426370/sdarticle.pdf).
