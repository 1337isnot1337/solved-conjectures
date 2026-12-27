# The obstruction for four prescribed edges

This note records a limit of the method for
[Thomassen's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/502).
It is not a counterexample to the conjecture or to the sufficient
assertion about three disjoint edges.

**Observation.** Even when four disjoint edges of a cyclically
4-edge-connected cubic graph lie on one cycle, they need not lie
on a dominating cycle. Ten vertices suffice, and this is the least
possible order for the distinction.

Use a square $a,b,c,d$ and two vertices $r,s$ joined by the edge
$rs$ and the two paths $r,p,q,s$ and $r,x,y,s$. The four links
between the pieces are $ap,bq,cy,dx$. Mark $ab,cy,dx,rs$.

The graph is cubic and triangle-free. It is cyclically
4-edge-connected. Indeed the smaller shore of a cyclic cut has
four or five vertices. On four vertices a triangle-free graph
has at most four edges. On five vertices, six or more edges would
require a vertex of degree three. Its three neighbours are independent,
so the only way to reach six edges is to have the fifth vertex
adjacent to all three. But in the displayed graph no two vertices
have the same three neighbours. The boundary is therefore at least
four in either case.

The cycle $a,b,c,y,s,r,x,d,a$ contains the marks. Any cycle through
them uses both $cy,dx$ and an even number of the four links.
If it uses just those two, its path from $x$ to $y$ must use $rs$.
The only such path in the second piece is $x,r,s,y$, so the cycle
misses $pq$.

If it uses all four links, the square must pair $a$ with $b$ and
$c$ with $d$. In the other piece the edge $rs$ must be extended
either to $p,q$ or to $x,y$. An extension to $p,y$, for instance,
would leave $q$ without the necessary internal edge. The other two
vertices are paired directly. Thus both pieces give the same pairing
of the four links. They form two cycles instead of one.

Finally, in a cubic graph with fewer than ten vertices any cycle
through four disjoint edges already contains every vertex, by parity
of the order. This proves the observation.

Without the hypothesis of a common cycle there is a simpler example.
In an eight-cycle with all four antipodal chords, mark the chords.
This triangle-free cubic graph also has cyclic connectivity at least
four, by the four-vertex bound above. A cycle using the four chords
would have to complete them with one of the two perfect matchings
of the rim. Either gives two disjoint squares.
