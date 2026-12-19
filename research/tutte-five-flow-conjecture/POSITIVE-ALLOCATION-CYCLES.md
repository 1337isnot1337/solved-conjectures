# Positive-allocation cycles constrain the flexible quotient

At the joint minimum of the negative-shore count and flexible-edge count,
a genuine positive-allocation directed cycle with $`h`$ saturated edges
has length at most $`4h+2`$. The original counterexample's girth bound
therefore forces $`h\ge3`$. Contracting the flexible forest gives no loops
or opposite-direction arcs between two components.

This extends the [saved magnitude-cycle estimate](MAGNITUDE-WIDTH.md#4-a-global-minimum-constrains-quotient-cycles)
to the original graph's corrected allocation, with an explicit error for
its two poles. The earlier estimate concerns a nowhere-zero flow on the
cross-smoothed graph. The present circulation preserves the bisection and
both pole corrections literally. It gives no bound on the quotient's
order, feedback set or remaining core parameters.

## 1. An ordinary circulation at the joint minimum

Let $`G`$ be the original simple cubic minimum counterexample. Choose
an admissible quadruple $`(A,p,q,x)`$ at the
[joint minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum):

```math
\bigl(|\mathcal B(A)|,|F_x|\bigr).
```

The bisection $`A`$ satisfies $`\sigma_A(U)\ge-1`$ on every shore,
and $`\mathcal B(A)`$ is its negative family. The distinct poles have
no additional colour convention. Integer edge-end allocations satisfy

```math
\begin{gathered}
x(e,u)+x(e,v)=3,\qquad 0\le x(e,v)\le3,\quad e=uv,
\\ \sum_{e\ni v}x(e,v)=d_A(v)+\mathbf1[v=p]-\mathbf1[v=q],
\\ d_A(v)=\begin{cases}2,&v\in A,\\7,&v\notin A.\end{cases}
\end{gathered} \tag{PC1}
```

Thus the pole totals lie in $`\{3,8\}`$ at $`p`$ and $`\{1,6\}`$
at $`q`$. Write $`F=F_x`$ for the physical edges with allocations
$`\{1,2\}`$, and $`S_x`$ for those with allocations $`\{0,3\}`$.
The positive-allocation digraph $`D_x`$ has $`v\to w`$ precisely when
$`x(v,vw)>0`$. Flexible edges are bidirected; saturated edges point
from their three-end to their zero-end. The saved proof makes $`F`$
a forest, with ordinary degrees one or two and branching possible only
at the poles.

A cycle below is a physical vertex-simple graph cycle equipped with
a $`D_x`$ traversal. Each physical edge is used once. A two-arc walk
traversing one flexible edge in opposite directions is **not** such a
cycle.

Subtract one from every traversal-tail allocation and add one at its
head. The old tail was positive and its head at most two, so all new
allocations stay in $`[0,3]`$. Every cycle vertex loses one and gains
one, including the poles. Hence PC1, $`A`$ and $`\mathcal B(A)`$
are unchanged.

Let $`h`$ count saturated cycle edges, and $`n_i`$ count flexible
edges with old traversal-tail allocation $`i`$, for $`i=1,2`$.
The complete list of changes is

```math
(1,2)\longmapsto(0,3),\qquad
(2,1)\longmapsto(1,2),\qquad
(3,0)\longmapsto(2,1).
```

The secondary minimum therefore gives

```math
\Delta|F|=h-n_1\ge0,\qquad n_1\le h. \tag{PC2}
```

This is an ordinary fixed-demand circulation, not the modulo-five
colour-changing update in $`D_+`$.

## 2. Flexible segments and the two pole errors

At an ordinary vertex with two flexible incidences, their allocations
are both one when its total is two, and both two when its total is seven.
The third incidence is saturated: the two flexible values sum between
two and four, so reaching total two requires third allocation zero
and sum two, while reaching seven requires third allocation three
and sum four.

If $`a_i,a_{i+1}`$ are consecutive traversal-tail allocations along
a flexible path, an ordinary internal vertex consequently forces

```math
a_{i+1}=3-a_i. \tag{PC3}
```

A pole may interrupt this alternation. Since $`F`$ is a forest, every
genuine directed cycle has $`h\ge1`$. Between its $`h`$ saturated
edges lie $`h`$ flexible segments, some possibly empty. Splitting a
nonempty segment at its $`t`$ internal pole vertices gives at most
$`t+1`$ alternating strings. Each has at most one more two than one.
If $`t_C`$ is the total number of poles internal to these flexible
segments, then

```math
n_2\le n_1+h+t_C,\qquad 0\le t_C\le2.
```

Combining with PC2 bounds the physical cycle length:

```math
|C|=h+n_1+n_2
\le2h+2n_1+t_C
\le4h+t_C\le4h+2. \tag{PC4}
```

A pole incident with a saturated cycle edge is not an internal segment
vertex and requires no extra error. In particular a cycle avoiding both
poles satisfies $`|C|\le4h`$.

If $`g`$ is the girth of $`G`$, then

```math
h\ge\left\lceil\frac{g-2}{4}\right\rceil. \tag{PC5}
```

The [saved source statement](README.md#target-and-sources) records
Kochol's girth bound eleven for the original minimum, and Korcsok's
Theorem 2.10 strengthening to twelve. Only $`g\ge11`$ is needed here:
every genuine directed $`D_x`$ cycle uses at least three saturated
edges. The assertion does not apply to repeated-vertex closed walks
or the formal two-arc backtrack on one flexible edge.

## 3. No loops or opposite arcs in the flexible quotient

Contract every component of $`F`$, including isolated vertices, and
retain each saturated physical edge directed from its three-end to its
zero-end. Call the resulting directed multigraph $`Q_F`$.

A saturated edge cannot have both ends in one flexible component.
The unique flexible-tree path between its ends, traversed opposite
to the saturated edge, gives a genuine directed $`D_x`$ cycle with
$`h=1`$. The path is traversable because flexible edges are bidirected
in $`D_x`$. Simplicity of the original graph excludes a two-edge
parallel construction. PC5 gives a contradiction, so $`Q_F`$ has
no loops.

Suppose two distinct flexible components were joined by saturated
edges in both directions. Choose one edge in each direction, and join
their two ends inside each component by its unique tree path. The
two saturated edges and these paths give a genuine directed physical
cycle with $`h=2`$. A path may have length zero when its endpoints
coincide. The components are disjoint and each tree path is simple,
so the cycle repeats no vertex except its start/end. Both paths
cannot be empty, since that would give parallel physical edges in
the original simple graph. Again PC5 contradicts the cycle.

Thus all saturated edges between any two distinct flexible components
point the same way. Same-direction parallel quotient arcs remain
possible. More generally, every vertex-simple directed quotient cycle
lifts by these within-component paths to a genuine $`D_x`$ cycle;
its number of quotient arcs obeys PC5.

## 4. The remaining packet condition

At this same joint minimum, [GI8](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges)
makes every edge of the full negative interface $`J_A`$ a bridge in
the entire saturated physical graph. The present conclusions instead
constrain the quotient by the flexible forest. They do not make that
quotient acyclic: directed cycles with at least three arcs remain possible.
Neither a feedback-set bound nor a core-order bound follows.

Bidirectionality was used only in $`D_x`$ and for an ordinary
fixed-demand circulation. In $`D_+`$, an ordinary vertex with two
flexible incidences has both flexible arcs incoming or both outgoing.
Its unique flexible-tree path is therefore not freely orientable for
a colour-changing packet. The [graphic-closure criterion GI14](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#9-an-undirected-closure-test-supplies-the-final-bypasses)
still requires a legal packet, which PC4 does not supply.

## Written-proof review

The coordinating and independent three-flow researchers read the complete
actual PC1–PC5 proof and passed the fixed-demand circulation, both pole
cases, alternation bound, genuine-cycle guards and quotient path lifts.
The saved magnitude-cycle strategy and original girth source statement
were reused with their distinct graph and witness scopes retained.

Both reviewers subsequently read and passed the complete saved proof,
the global-interface navigation and the README summary at the recorded
file hashes. Scoped Markdown, local anchors, control bytes, EOF and
whitespace checks passed. The final change records those review receipts
only. No numerical test, formal verification, packet-existence theorem
or uniform core bound is claimed.
