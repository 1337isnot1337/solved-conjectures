# A cycle missing just one edge, at a prescribed neighbour

This is a reduction for
[Thomassen's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Suppose $K$ is a minimum-order finite simple cyclically
4-edge-connected cubic graph with three independent edges on no
dominating cycle. Call these edges the marks. A cycle misses an edge
if it visits neither endpoint. Domination means missing no edge.

**Theorem.** The marks form an induced matching. For every endpoint
$u$ of a mark and either neighbour $x$ of $u$ off that mark, there
is a cycle containing all three marks, using the two edges at $u$
other than $ux$, and missing just one edge. That edge joins $x$
to one of its two neighbours other than $u$.

This includes the case that $K$ itself is cyclically 5-edge-connected.
The cycle can depend on $u,x$. We use the opposite-ends lemma and
the fact that each side of a cyclic four-edge cut has an internal
mark. The first conclusion needs just the lemma.

## Suppressing the ends of one edge

Delete $u,x$, joining the two other neighbours of each by a new
edge, denoted by $h_u,h_x$ respectively. Call the result $J$.
The order of $K$ is at least eight and $K$ has no triangle by the
small-order and cut observations in the one-mark argument.
Thus $J$ is simple and cubic. The two new edges are disjoint.

Consider a cut of $J$ with at least two vertices on each side.
Put each of $u,x$ on a side containing both ends of its new edge
when they are together, and on either side otherwise. The number
of crossing edges on restoring the two paths is unchanged, apart
from the possible edge $ux$. We can avoid this increase unless
$h_u,h_x$ are internal to opposite sides. Since such a cut in $K$
has size at least four, $J$ is 3-edge-connected and every nontrivial
three-edge cut of $J$ separates $h_u$ from $h_x$. Each lifts to
a cyclic four-edge cut of $K$ using $ux$. Both old sides have
odd order at least three, so the two enlarged sides each have at
least four vertices and contain cycles by the forest formula.

If $x$ is an endpoint of another mark, use the opposite-ends lemma
in $J$ with $h_u,h_x$ and the remaining mark. The cycle expands
through both $u,x$, giving a dominating cycle of $K$ through all
three marks. This proves that the matching is induced.

## The one missed edge

The other marks $f,g$ are now internal edges of $J$, disjoint from
$h_u$. If there is a nontrivial three-edge cut in $J$, take the
smallest side containing $h_x$. The sides are nested by the
opposite-ends argument. The lifted cyclic four-edge side containing
$x$ has an internal mark. That mark cannot be incident to $x$,
and it is one of $f,g$, say $f$. Thus $h_u$ and $f$ are separated
by every nontrivial three-edge cut. With no such cut use either
choice of $f$.

By the opposite-ends lemma $J$ has a dominating cycle through
$h_u,f,g$. Expand $h_u$ through $u$. If the cycle also uses $h_x$,
expanding it too would give the forbidden dominating cycle. So it
omits $h_x$ and visits at least one endpoint. It cannot visit both,
since we could then leave $x$ off the cycle and cover every edge of
$K$, including $ux$. Thus precisely one endpoint $z$ of $h_x$ is
omitted. In $K$ the only edge missed is $xz$, proving the theorem.

In particular there are at least four distinct choices of the missed
edge over all these cycles. The six ends of the matching send twelve
edges to their neighbours outside the matching. No such neighbour
receives three, since it must have a neighbour that the cycle can
omit. Thus there are at least six such neighbours, each incident to
a possible missed edge. If there were only three possible missed
edges, exactly six neighbours would each receive two of the twelve
edges and the remaining edges at those six neighbours would be a
matching between them. The twelve vertices would constitute a whole
component of $K$. In this order-twelve case, each of the six
neighbours has just one possible missed edge. To see the additional
restriction that rules it out, use the argument below.

## Separation from a square of another mark

**Lemma.** In the situation of the theorem the vertex $x$ cannot
belong to a square containing a mark $f$ different from the mark
at $u$.

Here we also use **Only two possible pieces opposite a minimal side
with two marks**. In fact the square and the six-vertex piece in that
theorem exhaust all one-mark sides. Enlarge any such side to one
maximal under inclusion by shrinking its opposite two-mark side.
Its order is then four or six, so a smaller cyclic side in it
can only be a square.

Suppose there is such a square at $x$. Its two neighbours of $x$
within the square are the two ends of $h_x$, since $u$ cannot
belong to this square. Indeed if $u$ belongs to it, its own mark
must be internal by the absence of marked links, and two marks
in a square would contradict inducedness. Denote these two ends by
$r,s$, and the fourth vertex by $t$, with $f=rt$. In $J$ these
three vertices form a triangle. Its cut is a nontrivial three-edge
cut, and it is the smallest side on the $h_x$ end.

Every nontrivial three-edge cut of $J$ lifts as above, so its
$x$ side in $K$ includes the square. If the side holds just $f$,
it is either that square or the six-vertex piece. If there is such
a larger piece, the square is one of the two squares containing
the mark $rt$ in the piece. Its other three-edge path has the
form $r,p,q,t$. After contracting the triangle $r,s,t$ to a
vertex $P$, the two other vertices $p,q$ form a triangle with
$P$. Contract this second triangle too if the larger piece occurs.
In either case let $J'$ be the result. These contractions preserve
3-edge-connectivity by lifting cuts and leave at least four vertices,
since the opposite side of the largest cut contracted had at least
three. In particular the resulting cubic graph is simple.

Write $j$ for the exterior edge at $s$ of the first triangle.
It survives all contractions, since $s$ is still a port in the
six-vertex piece if that piece occurs. In $J'$ all remaining
nontrivial three-edge cuts separate $h_u$ and $g$. Indeed they
lift to cuts of $J$ beyond all the contracted sides, so the
corresponding $x$ side in $K$ holds both $f,g$. The two edges
$h_u,g$ survive disjointly, since $g$ was on neither the interior
nor the boundary of the contracted sides. The opposite-ends lemma
therefore gives a dominating cycle through $h_u,g,j$.

Expand every contracted triangle through all three vertices.
In the second triangle, if present, $j$ visits $P$. In the first
triangle its use ensures the expansion contains $rt$ since $rt$
is opposite $s$. We obtain a dominating cycle in $J$ through
$h_u,f,g$ visiting both ends of $h_x$. This is impossible by
the proof of the theorem.

## Completing the count at order twelve

If only three missed edges were possible as above, the edges between
the six marked endpoints and their six other neighbours would form
a spanning 2-regular bipartite graph. There is no square in $K$.
Indeed a square is a cyclic side, has exactly one internal mark by
inducedness and the unmarked-side theorem, and its two other vertices
are outside the six marked endpoints since marked links are impossible.
Each has another neighbour among the marked endpoints, necessarily
of a different mark by triangle-freeness. This contradicts the lemma.

Take a perfect matching of the 2-regular bipartite graph and add the
three marks and the three edges between the other six vertices.
The resulting 2-factor has every component of length divisible by four,
since successive matching edges from the bipartite graph alternate
with edges in the two classes in turn. Without a four-cycle this
2-factor of order twelve must be a Hamilton cycle, a contradiction.
This proves the count.

For comparison, the earlier
[four-terminal argument](https://github.com/1337isnot1337/solved-conjectures/blob/ba2ebdce8e1a9acf62b956c83dd519a1f2157621/research/matthews-sumner-conjecture/FOUR-EDGE-CUT.md#a-witness-missing-exactly-one-edge)
gives a defect of one edge for a path system at a required terminal
of a minimum fragment. Here the object is a single cycle through
three prescribed edges of a minimum matching failure, and the choice
of neighbour is available at all six ends. The argument still needs
a way to cover the last edge.
