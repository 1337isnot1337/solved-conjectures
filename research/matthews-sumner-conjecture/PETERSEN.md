# Exact circumference for graphs assembled from Petersen fragments and squares

This is a special case of the cubic formulation of
[Thomassen's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/502).
It also concerns the seven-eighths question of
[Máčajová and Mazák, Conjecture 2](https://arxiv.org/pdf/1310.1042#page=5).
Their [Theorem 2](https://arxiv.org/pdf/1310.1042#page=4) gives a ring of
$m$ Petersen fragments with circumference $7m+2$. We allow any wiring
of the fragments, give an exact formula and show that **every longest
cycle dominates**. The proof is independent of the deductions about
minimum counterexamples.

## Construction and statement

Let $S$ be a connected loopless 4-regular multigraph. Replace its
vertices by $m$ copies of $P$ and $s$ squares, using all four ports of
each piece once, in any order. Each edge of $S$ becomes one external
edge. In a square every vertex is a port. The graph $P$ consists of
the cycle
$$
 a,w,b,x,c,y,d,z,a
$$
and the diagonals $ac,bd$. Its ports are $w,x,y,z$. This is the
eight-vertex fragment of Petersen obtained by removing the ends of an
edge. The two pairs formerly attached to those ends are $wy$ and
$xz$. Call these the preferred pairs.

Write $G$ for the resulting simple cubic graph and $n=8m+4s$ for its
order. To build an auxiliary graph, split each $P$ vertex of $S$ into
two degree-two vertices according to its preferred pairs. Leave square
vertices unsplit. Let $B$ be the resulting graph. Define $L$ on the
components of $B$. Each $P$ gives one edge between the components of
its two split vertices, allowing a loop. Mark a vertex of $L$ when its
component contains a square vertex. The graph $L$ is connected because
$S$ is.

Let $t$ be the smallest order of a nonempty connected vertex cover of
$L$ containing all the marked vertices. A vertex cover must contain
the incident vertex of every loop. Connected means that the subgraph
induced by the chosen vertices is connected.

**Theorem.** The circumference of $G$ is
$$
 n-t+1.
$$
Every longest cycle is dominating. In a longest cycle chosen to meet
local requirements, one may prescribe independently in each $P$ either

* any three vertices, or
* any one internal edge and any one vertex.

All square vertices are visited in every longest cycle.

If $S$ is 4-edge-connected, $G$ is cyclically 4-edge-connected. In
that case, for $m\ge1$ the circumference is at least $n-m+1$.
For a graph built entirely of Petersen fragments it is at least
$7m+2$. For $m\ge3$ in this last assertion, equality holds precisely
when $S$ is a doubled cycle and at each vertex its two pairs of
parallel edges are the preferred pairs. Thus arbitrary permutations
of the ports cannot make the original ring bound worse.

## The choices inside a piece

A visit using just one preferred pair can cover the whole piece. For
$w,y$ use either
$$
 w,a,z,d,b,x,c,y\qquad\text{or}\qquad w,b,x,c,a,z,d,y .
$$
Their union contains all edges. Rotation treats $x,z$. A visit using
both preferred pairs can also cover the whole piece, with either row
of the following display giving the two disjoint paths.
$$
\begin{array}{cc}
 w,a,c,y & x,b,d,z\\
 w,b,d,y & x,c,a,z
\end{array}
$$
Again their union contains every edge.

For a single path joining ports from different preferred pairs, at
least one vertex must be lost. For example, a spanning path from $w$
to $x$ must use $c,y,d,z,a$. This forces $b$ to use both $w$ and $x$,
which closes off the endpoints. The other cases follow by symmetry.
Also, two disjoint paths pairing the four ports and covering all eight
vertices must use the preferred pairing. Indeed the four ports use
four edges to the corners. The corners need eight incidences, forcing
both diagonals and one port edge per corner. Either alternating choice
of port edges gives the preferred pairing.

To change from the preferred pairing, the following four options all
lose exactly one vertex.
$$
\begin{array}{ccc}
 \text{First path} & \text{Second path} & \text{Omitted}\\
 w,b,x & y,c,a,z & d\\
 w,a,c,x & y,d,z & b\\
 w,a,z & x,b,d,y & c\\
 w,b,d,z & x,c,y & a
\end{array}
$$
Each edge occurs in two rows, with different omissions, and each
corner is omitted just once. Thus a change can meet either local
requirement in the theorem. A prescribed edge can restrict the choice
of pairing. Either changed pairing will suffice in the merge below.

## Building a cycle

Take a connected vertex cover of the indicated kind of size $t$.
Use the external edges from its components of $B$. In each $P$ use
the spanning choice for one or both preferred pairs as indicated.
At every square all four ports are active. Join them by either of
the two perfect matchings of the square. These choices give circuits.

Within one selected component of $B$ merge its circuits into one.
If there are several, two must meet at a square vertex before the
replacement, since the component is connected and its other vertices
have degree two. Change to the other perfect matching there. This
joins two circuits into one without losing any vertices. This is the
usual square argument, as in
[Boyd and Sebő, Lemma 2](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/lncs17ipcofund.pdf#page=6).

Now take a spanning tree of the chosen subgraph of $L$. At each tree
edge change the pairing in the corresponding $P$, in any order.
The two paths there still belong to distinct current circuits. Indeed,
the changes already made have joined precisely the components of the
forest of processed tree edges. Either changed pairing merges the two
circuits. Each such change costs one vertex and can be chosen to meet
the prescriptions. The vertex cover ensures that every piece is used.
The result is a cycle of length $n-t+1$.

## Why no longer cycle exists

Consider a cycle $C$ using an external edge. Let $J$ be the nonempty
set of components of $B$ having at least one external edge on $C$.
For each $P$ where $C$ joins ports from different preferred pairs
record its edge of $L$. This includes both a single passage across
the pairs and a change of pairing using all four ports.

The recorded edges connect $J$. Reading along the cycle, the component
can change only at such a passage. Let $h$ count the recorded edges,
so $h\ge |J|-1$. Every recorded edge costs at least one vertex.
Let $u$ be the number of wholly unused pieces. Every unused piece
costs at least four vertices. Therefore
$$
 n-|V(C)|\ge |J|-1+4u .
$$

To compare with $t$, enlarge $J$ by all endpoints of uncovered edges
of $L$ and all missing marked vertices. Each uncovered edge corresponds
to a wholly unused $P$, because none of its incident external edges
are used. Each missing marked vertex accounts for at least one wholly
unused square. A cycle with an external edge cannot have a separate
circuit inside a piece. Thus at most $2u$ vertices have been added.
Connectivity is preserved. Each component outside $J$ with at least
two vertices is added in full, since all its internal edges were
uncovered. Each added component, even a singleton, has a neighbour
in $J$ by connectivity of $L$. This gives
$$
 t\le |J|+2u,\qquad n-|V(C)|\ge t-1+2u.
$$
A cycle using no external edge has length at most eight. It cannot
be longest since $S$ has at least two vertices and $t\le m+1$
by connectivity of $L$, so $n-t+1\ge 7m+4s$. When $m=0$ and $s=2$,
a cycle inside a piece has length at most four.

Thus a longest cycle has $u=0$, $|J|=t$, and its recorded edges form
a tree on $J$. All losses consist of one vertex per recorded edge.
There are no recorded single passages. In fact at each component of
$B$ the sum of the used external degrees is even. Every square vertex
and every split vertex has even used degree except for the two split
vertices of each recorded single passage, each having degree one.
Those single passages therefore form an even subgraph of the tree,
which must be empty. Hence each loss is internal to a piece whose four
ports are all visited. There is at most one such loss per piece, so
the cycle meets every edge of $G$.

## Connectivity and the sharp bound

Suppose $S$ is 4-edge-connected. Removing a vertex of $S$ leaves
a graph with every nontrivial edge cut of size at least two. This
follows by adding the two cut bounds in $S$ for the parts and
subtracting the four edges at the deleted vertex.

Each piece has no bridge, so a cut splitting two pieces costs at least
four. A cut splitting none costs at least four by the assumption on $S$.
When one piece is split and there are whole pieces on both sides, at
least two more edges cross by the preceding deletion bound. Finally,
a shore lying in one piece and containing a cycle has boundary at least
four. For a square this is immediate. In $P$ the girth is five, so on
at most five vertices the only cyclic case is a pentagon. Removing
at most two vertices from $P$ cannot lower its boundary below four,
since each vertex has internal degree at least two and removing two
counts their possible shared edge twice. Here the boundary of a set is
three times its size minus twice its number of internal edges.

The graph $L$ has no bridge. Otherwise the one $P$ corresponding to
a bridge is the only vertex of $S$ shared by the two groups of
components of $B$. Each group has an edge and, by looplessness of $S$,
a vertex other than the shared one. Removing the shared vertex would
disconnect $S$. Hence if $L$ has $k\ge2$ vertices, its nonloop edges
number at least $k$. So $t\le m$ for $m\ge1$, also when $k=1$.

When $s=0$ there are no marks. If $k=m$ then $L$ is a cycle, possibly
two parallel edges. Deleting one vertex gives a connected vertex cover
and no smaller one is possible. The components of $B$ are circuits
with exactly two split vertices each, so $S$ is the stated doubled
cycle with its indicated pairings. Conversely those pairings give
$k=m$. This proves the bound and the equality construction.

If $k\le m-2$, the bound is strict. If $k=m-1\ge2$, then $L$ has at
most one loop. At least two vertices are individually deletable without
disconnecting $L$, by taking leaves of a spanning tree. One has no
loop, so deleting it gives a connected vertex cover of order $m-2$.
The only remaining case with $s=0$ is $m=2,k=1$, for which the
circumference is sixteen. This finishes the proof.
