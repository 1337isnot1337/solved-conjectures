# The actual midpoint cover needs six nonzero internal edges

**Research continuation, December 1, 2026.** In the actual two-state
branch, the missing midpoint and its private rows form an irredundant
affine hyperplane cover of the physical cycle space. Original cubic
incidence, cyclic six-edge-connectivity and girth at least eleven give
a stronger consequence than scalar blocking: either the branch is one
physical edge, or its midpoint has at least six nonzero internal edges.
The six-edge equality case necessarily gives an original cyclic six-edge cut.

The proof keeps the full original exterior. It does not replace a
small changed-support cut by a small physical cut. No bound on the
remaining branch or core order is claimed.

## 1. The global midpoint and its private points

Use the [original induced source and its literal global lift](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md#6-the-source-choice-and-its-exact-global-lift)
and the [full released two-state response](INTERNAL-RELEASE-AND-ORIGINAL-PAIR-ROWS.md#4-full-physical-shore-responses-have-the-same-two-state-partition).
Let $`G`$ be the original connected simple cubic graph, cyclically
six-edge-connected and of girth at least eleven. The current graph is
an induced graph $`G[H]`$. Its recorded assignment $`\zeta`$ on every
omitted original edge is nowhere zero and has zero divergence at each
omitted original vertex, as in ML2–3.

Let $`B\subset H`$ be the connected opposite shore, with both
current poles in $`S=H\setminus B`$. On $`B`$ choose the two
actual extreme realizations $`j_0,j_1`$ in the equal-sum two-unit case.
Write $`m=(j_0+j_1)/2`$ on its internal edges and on its incident
boundary coordinates. Its two varying port currents give the absent
middle trace; both are nonzero. All other original boundary currents
are unchanged and nonzero. Put

```math
Z=\{e\in E(G[B]):m_e=0\},\qquad
R=E(G[B])\setminus Z.
```

The set $`Z`$ is nonempty. Fix one actual nowhere-zero realization
of the middle trace on the singleton-response shore $`S`$. Glue it
to $`m`$ on $`B`$, and then glue the previously recorded exterior
$`\zeta`$. The result is a literal global circulation $`M`$ on
$`G`$, whose zero set is exactly $`Z`$. The current pushed boundary
cancels the recorded exterior boundary at every retained vertex; it is
not a new pair error. Every original edge outside $`E(G[B])`$ is
nonzero in $`M`$. **AF1**

For each internal edge $`f`$, its actual private row $`\phi_f`$
has the middle trace: its singleton-shore restriction is nowhere zero
and satisfies the complete fixed-current response. Consequently

```math
c^f=\phi_f|_{E(G[B])}-m
```

is an internal circulation on $`G[B]`$, and $`m+c^f`$ has exactly
the one zero $`f`$ there. The circulating difference is zero on every
boundary incidence, including previously omitted original edges. **AF2**

## 2. The essential irredundant affine cover

First suppose $`R=\varnothing`$. If there were at least two internal
edges, for each edge $`e`$ a different private index $`f`$ would
give an internal circulation $`c^f`$ nonzero on $`e`$. Hence
$`G[B]`$ would be bridgeless, with every internal degree at least
two. At an original boundary vertex, cubic degree would then give two
zero internal incidences and one nonzero boundary incidence of $`M`$,
contrary to conservation. Thus $`B`$ would have no original boundary,
contrary to connectedness of $`G`$ and the two poles outside $`B`$.
Since $`B`$ is connected and $`Z\ne\varnothing`$, the only
remaining possibility is exactly one internal edge and its two
endpoints. This treats the zero-complement case completely.

Assume $`R\ne\varnothing`$, and write $`V`$ for the internal
cycle space over $`\mathbb F_5`$. For each internal edge set

```math
\mathcal H_e=\{c\in V:c_e=-m_e\}.
```

These sets cover $`V`$: otherwise $`m+c`$ would realize the absent
middle trace without zeros, and AF1's same exterior would give a
nowhere-zero flow on $`G`$. Each $`c^f`$ lies in exactly
$`\mathcal H_f`$, so the cover is irredundant.

Every coordinate functional on $`V`$ is nonzero. For $`e\in R`$,
use $`c^e_e=-m_e\ne0`$. For $`e\in Z`$, choose any $`g\in R`$;
then $`c^g_e=\phi_g(e)\ne0`$. Thus all $`\mathcal H_e`$ are
proper affine hyperplanes. Their normals span $`V^*`$, since the
coordinates separate vectors in $`V\subseteq\mathbb F_5^{E(G[B])}`$.
This is an essential irredundant affine cover, with its actual cographic
coordinate representation, not an arbitrary arrangement. **AF3**

The same coordinate argument shows that $`G[B]`$ is bridgeless:
an internal circulation is zero on a bridge. Since $`G[B]`$ is
connected, all its vertices have internal degree at least two. It
contains a cycle, hence has at least eleven vertices. **AF4**

## 3. Contracting the nonzero forest controls the physical boundary

Suppose for a contradiction that $`q=|R|\le5`$. Girth makes the
subgraph with edge set $`R`$ a forest. Contract every connected
component of the spanning subgraph $`G[B]\setminus Z`$, including
its isolated vertices, to obtain $`H_Z`$, retaining the edges of
$`Z`$. This graph is connected. It has at least two vertices:
otherwise that forest would be connected and spanning, giving
$`|B|=q+1\le6`$, contrary to AF4.

The graph $`H_Z`$ has no one-edge cut. Indeed $`c^g|_Z`$, for
$`g\in R`$, is a nowhere-zero circulation on $`H_Z`$. It also
has no two-edge cut: for an edge $`f`$ on such a cut, the restriction
$`c^f|_Z`$ is zero at $`f`$ and nonzero on every other edge of
$`Z`$. Summing at that cut would leave exactly one nonzero term.
These are the literal [midpoint private-cycle restrictions](MIDPOINT-ZEROS-AND-PRIVATE-CYCLE-RANK.md).
In particular, every vertex of $`H_Z`$ has at least three nonloop
incident edges. **AF5**

At an original cubic vertex, exactly two zero incidences of $`M`$
are impossible: conservation would force the third current to vanish.
Each boundary vertex of $`B`$ has internal degree two by AF4 and
original cubic degree. Its two internal edges therefore cannot both
belong to $`Z`$. Thus every original boundary incidence of $`B`$
is attached to a vertex incident with $`R`$.

Let $`C`$ be a nontrivial tree component of $`R`$, with $`r_C`$
edges and $`r_C+1`$ vertices. There is no $`Z`$ edge with both ends
in $`C`$: together with its $`R`$ tree path it would make a cycle
of length at most six. Let $`z_C`$ count $`Z`$ edges leaving
$`C`$, and let $`b_C`$ count all original boundary edges from
$`C`$ to $`G-B`$. The original cubic degree sum gives

```math
3(r_C+1)=2r_C+z_C+b_C,
\qquad b_C=r_C+3-z_C\le r_C,
```

where $`z_C\ge3`$ follows from AF5. Every boundary incidence has
been accounted for in these components, so

```math
|\delta_G(B)|=\sum_C b_C\le\sum_C r_C=q.
\tag{AF6}
```

Every $`R`$-leaf has one original boundary incidence. Otherwise its
two remaining original incidences would both be zero edges of $`Z`$.
More explicitly, bridgelessness excludes internal degree one, and
internal degree three would give exactly two zero incidences. A tree
component consisting of one edge would consequently have $`b_C=2`$,
contradicting $`b_C\le r_C=1`$. If $`a`$ is the number of nontrivial
$`R`$ components, then

```math
a\le\lfloor q/2\rfloor,
\qquad |V(R)|=q+a.
\tag{AF7}
```

## 4. Original cyclic connectivity closes the small case

The shore $`B`$ contains a cycle. Since $`|\delta_G(B)|\le5`$,
cyclic six-edge-connectivity forces the full original complement
$`G[V(G)\setminus B]`$ to be a forest. Write $`s`$ for its number
of vertices and $`a_0`$ for its number of components. Both current
poles lie in this complement, so $`s\ge2`$ and $`a_0\ge1`$.
Original cubic degree gives

```math
|\delta_G(B)|=3s-2(s-a_0)=s+2a_0,
\qquad s\le q-2.
\tag{AF8}
```

This is the complement in $`G`$, including every previously omitted
original vertex. It is not merely the current singleton shore $`S`$.

The support of the global circulation $`M`$ from AF1 uses only
$`V(R)\cup(V(G)\setminus B)`$: every internal edge of $`B`$
outside $`R`$ is zero, and every boundary vertex lies in $`V(R)`$.
It therefore uses at most

```math
q+a+s\le2q+\lfloor q/2\rfloor-2\le10
\qquad(q\le5)
\tag{AF9}
```

vertices. It is nonzero because $`R\ne\varnothing`$. A nonzero
circulation cannot be supported on a forest, by successive leaf
removal. Hence its support contains a cycle on at most ten vertices,
contradicting original girth at least eleven. This proves

```math
\boxed{\quad |E(G[B])|=1\quad\text{or}\quad |R|\ge6.\quad}
\tag{AF10}
```

In particular the four-edge equality case in the scalar-blocking bound
cannot occur in this actual original source, and neither can five edges.
The proof uses both the private midpoint rows and the original graph
constraints; the local unbounded-fragment construction does not possess
these additional hypotheses.

## 5. The six-edge equality case is an original cyclic cut

Suppose $`q=|R|`$ is six or seven. The forest and boundary argument
AF5–7 still applies: $`R`$ has no cycle, and a $`Z`$ edge inside
one $`R`$-tree would create a cycle of length at most eight. A
single contracted vertex would give $`|B|=q+1\le8`$, contrary
to AF4. Thus, with all original boundary incidences retained,

```math
|\delta_G(B)|\le q,\qquad
|V(R)|\le q+\lfloor q/2\rfloor.
```

The support of a circulation has no bridge, since the conservation
sum across a bridge would leave its nonzero current alone. A connected
bridgeless subcubic graph has no cut vertex: each component after
removing such a vertex would need at least two attachments, requiring
degree at least four. If a support component has a degree-three vertex
$`v`$, remove $`v`$ and take a minimal tree joining its three distinct
neighbors in the remaining connected graph. Restoring the three edges
at $`v`$ produces a theta. Its three path lengths have pairwise sums
at least eleven, so its number of original vertices is at least
$`\lceil33/2\rceil-1=16`$.

If the full original complement $`G-B`$ were a forest, it would
contain both current poles, viewed in the original graph. AF8 would
give $`s\le q-2`$. The global support would consequently have at most

```math
|V(\mathop{\mathrm{supp}}M)|
 \le2q+\lfloor q/2\rfloor-2\le15.
```

Every vertex outside $`B`$ has all three original currents nonzero
in $`M`$, so its support component contains a degree-three vertex.
The theta bound contradicts this last inequality. Thus $`G-B`$
contains a cycle. Both shores are cyclic, and original cyclic
six-edge-connectivity now gives

```math
6\le|\delta_G(B)|\le|R|\qquad(|R|\in\{6,7\}).
\tag{AF11}
```

In particular $`|R|=6`$ gives an actual cyclic six-edge cut. Equality
in the sum $`b_C\le r_C`$ forces $`b_C=r_C`$ and $`z_C=3`$
for every nontrivial $`R`$-tree. No positivity or return theorem for
that remaining six-port configuration is inferred.

## Scope and review status

The result concerns the two-state branch at an induced physical stage
with the recorded original exterior of ML2–3. It does not assert the
same conclusion for a charged comparison graph with new vertices whose
general quotient lift has not been established. It gives no upper bound
on $`|R|`$, $`|Z|`$, cycle rank, or core order, and no original-objective
descent. No generic finite-field cover bound or nowhere-zero-flow span
theorem is assumed.

For Sections 1–4, the author, coordinating reviewer and independent
three-flow reviewer completed full saved-proof reads. The independent review reopened the
entire original exterior lift in ML2–3, with the actual midpoint private
rows and two-state source audits retained; both reviews checked the
zero-complement exception and all original physical boundary incidences.
Only the already retained original cyclic-connectivity and girth source
assumptions are used; no new external theorem is imported. These are
mathematical reviews, not formal verification.
All three also read the full written six-edge equality continuation
before its incorporation as Section 5; the author read the complete
saved incorporation and navigation.
