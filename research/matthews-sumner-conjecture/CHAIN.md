# The two marks lie inside the chain

This continues the two-minimal-sides argument for
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Use the hypotheses and notation of **Two minimal sides with the marks
split one and two**. On the side $B$ with marks $f,g$ there is just
one obstructed partition, say $ab,cd$. In $J=B+ab+cd$ the nontrivial
three-edge cuts are nested, separating $ab$ from $cd$. Call them the
separating cuts. There are at least two. The end pieces are the smallest
sides containing $ab$ and $cd$, respectively.

**Theorem.** No separating cut contains $f$ or $g$, and neither end
piece contains either of them.

We use the preceding results on the smaller cubic graphs, four-terminal
fragments and five-port sides. A cycle dominates a graph when it meets
every edge. There is no dominating cycle in $J$ containing $f,g$ and
at least one of $ab,cd$. Indeed using both would give a pairing on $B$.
Using one would give a path with an extra visit for that pair. Both
pairs lie in $D$ since only this partition is obstructed.

## Traversals and the factors of the chain

A traversal on one side of a separating cut is a path between the
ends of two links of the cut, in the side of $J$ including its added
edge. It must dominate the side. Call a traversal strong if it visits
the end of the third link as well. For an unmarked side the following
facts hold.

1. Any two links admit a traversal using the added edge. At least two
   of the three choices admit a strong one using the added edge.
2. Any two links admit a strong traversal when use of the added edge
   is optional.

The first assertion was proved in the single-mark note. To see the
second for a side of order at least five, add a vertex on the pair of
original ports in the side of $B$. Use condition 2 between the chosen
link ends through the unused link end, and replace a passage through
the new vertex by the added edge. If omitted, both its neighbours
are visited. For a three-vertex side take the two-edge path through
the whole triangle in $J$. These facts apply at every separating cut,
regardless of the cuts nested beyond it.

Split $J$ along all its separating cuts. More precisely, a factor
keeps the originals between two consecutive cuts and contracts each
exterior to a vertex, discarding loops. At an end use just one cut
and contraction. One may also start part way along the chain by
contracting at a chosen separating cut. All factors are simple and
cyclically 4-edge-connected. Their order is at least four, since an end
piece has at least three vertices, and two nested sides of three-edge
cuts have odd order and differ by at least two vertices. All cuts lift.
In particular parallel edges are impossible by the bound of three
on cuts, and a nontrivial cut of size three would lift to a separating
cut still to be split.

We use a local observation. In a factor $F$, at a contracted vertex $y$,
let $h$ be any edge. For at least two of the three pairs at $y$ there
is a dominating cycle using the pair and $h$ and visiting the remaining
neighbour of $y$. For $h$ not incident with $y$, delete $y$ and subdivide
$h$. The fragment is admissible by the subdivision calculation in the
two-minimal-sides note. Apply condition 3 to the three neighbours of $y$
with the subdivision vertex required as well. When $h$ is at $y$, both
pairs containing it work. Subdivide any edge not incident with $y$ in
the same construction and apply condition 2 via the unused neighbour.
A missed subdivision vertex causes no problem on restoration.

## Propagating one link requirement

Start at an interior cut, looking towards one of the two ends. Replace
everything behind us by a vertex $x$ and prescribe one of the three
edges at $x$, say $\alpha$. Go through successive factors towards the
end. At the boundary after each factor we can traverse the processed
part, including $x$ and $\alpha$, strongly for at least two choices
of the boundary pair. This assertion ignores the two marks on $B$.

For the first factor use the local observation with the outgoing
contracted vertex $y$ and $h=\alpha$. At a later factor contract
the processed part to $z$. Choose for $h$ a link at $z$ common to two
strong choices already available. Apply the local observation at the
outgoing vertex $y$ with this $h$. Expand $z$ by a strong traversal
for the pair used there, and delete $y$ from the cycle as before.
This dominates the unused link at $z$ and visits the required unused
link end at the new boundary. If the two contracted vertices are
adjacent, an unused edge $zy$ has its end in the processed part
visited by the strong traversal. A used edge $zy$ simply continues
the corresponding path. This proves the propagation assertion.

## One internal mark

**Lemma.** On a side of a separating cut of order at least five with
one specified internal edge $g$ of $B$, there is a traversal through
$g$ and the added edge for at least two choices of the link pair.

Contract the opposite side to $x$. It suffices to prescribe any one
edge $\alpha$ at $x$ and find a dominating cycle containing $\alpha,g$
and the added edge at the far end. If $g$ crosses a later cut, use
propagation on the $x$ side up to that cut. Choose a strong pair
containing $g$, then use the same pair on the other side with the
added edge. This includes $\alpha$, even if that edge also crosses
the later cut.

Otherwise use the factor containing $g$. It has an incoming vertex,
either $x$ or the contraction of the already processed part. In the
latter case designate an incoming link common to two strong pairs
from propagation. In the former prescribe $\alpha$ itself. If there
is a further cut, designate an outgoing link common to two strong
pairs using the added edge in the far side. If not, prescribe the added
edge itself. Require these two choices and $g$ in the factor. Repeated
edges count only once.

In case of a star, its centre is an original vertex on $g$. If there
is a contracted far side, change its designation to any other link
there. This removes the star. When the original designation is
omitted, the path on the far side need only be a traversal using the
added edge, as the star centre is visited via $g$. All other expansions
at contracted vertices use strong pairs.

If there is no contracted far side, a star can occur only in a
three-vertex end piece. On a larger piece the three link ends are
distinct from the original ports. The whole side in the lemma has
order at least five, so in this exception the incoming vertex is
the contraction of a nonempty processed part. Its designated link
would run to one of the original ports $c,d$ at this end, say $c$,
and $g$ would join $c$ to the centre of the three-vertex path.
The required traversal through $g,cd$ uses the centre link and the
link at $d$, so it omits the link at $c$. This end at $c$ is visited.
We justify below that the processed part allows this pair, without
requiring strength.

In the propagation argument, every pair at the outgoing vertex also
admits a traversal using $\alpha$ if strength is dropped, with one
possible exception. In the first factor prescribe both outgoing links
and $\alpha$. This works unless $\alpha$ joins the two boundary vertices
directly and is omitted by the chosen pair. In a later factor prescribe
both outgoing links and an incoming designation as before. A star
could only occur if the designation goes directly to the outgoing
vertex and the requested pair omits it. In that case change to either
other incoming link. The resulting cycle uses exactly the two
nondirect incoming links. It can be expanded if that pair is possible
on the processed part, since the omitted direct link goes out of the
part being traversed. Inductively the sole possible exception is a
pair omitting $\alpha$ when $\alpha$ runs all the way from $x$ across
the outgoing boundary.

Consequently the three-vertex exception could prevent the prescription
only when $\alpha$ itself reaches $c$ from $x$. But the side in the
lemma contains at least five vertices and has five distinct ports
in $B$, so its boundary link ends cannot include $c$. This proves the
lemma.

## Locations of the two marks

If both marks cross a separating cut, use the pair on one side with
the added edge and on the other side strongly. If just one mark crosses,
say $f$, use the lemma on the side with $g$ and choose a pair containing
$f$. Use a strong traversal on the unmarked side. If the side with
$g$ has order three, use any strong pair containing $f$ on the
unmarked side with its added edge. On the triangle with $g$ take
the path for that pair that contains $g$, which always dominates the
triangle. Each construction gives the forbidden cycle in $J$.

Suppose an end piece contains both marks. In its end factor demand
the marks and one link common to two strong choices with the added
edge on the unmarked side. These are not a star because the two
marks are disjoint. This also gives the forbidden cycle.

Finally suppose an end piece contains exactly one mark. By the local
observation its end factor offers two strong choices through that mark,
with its added edge optional. The opposite side has order at least five
since there is a further cut. The lemma there offers two choices through
its mark and its added edge. Join on a common choice to finish the proof.
