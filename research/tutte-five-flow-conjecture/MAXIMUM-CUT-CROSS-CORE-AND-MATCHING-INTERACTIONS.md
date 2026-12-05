# The cross core and the full flow constraints of a maximum cut

**Reviewed partial research, December 1, 2026.**
Every maximum cut of the original smallest counterexample has a
connected bridgeless cross graph. Suppressing its degree-two vertices
gives a smaller simple three-edge-connected cubic graph of girth at
least six, with at most two subdivisions on every edge. The internal
matching couples these subdivided edges through a simple bipartite
graph of maximum degree two and girth at least six. Contracting the matching
instead gives an exact description of **all** flows, with independent
physical pair-sum constraints. This goes beyond the
[perfect-matching sectors](BIPARTITE-CLOSURES-AND-MAXIMUM-CUT-SECTOR-GAP.md#2-the-complete-perfect-matching-sectors),
but neither bounds the core order nor proves simultaneous avoidance
of the pair-sum zeros.

## 1. The original source and the complete cut inequality

Use the original smallest bridgeless cubic nonflow graph $`G`$.
We retain its simplicity, three-edge connectivity, cyclic six-edge
connectivity and girth at least eleven, with the precise source scope
in the [research source statement](README.md#target-and-sources).
The [small-cut and suppression arguments](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards)
apply to this original graph. No allocation minimum or historical
choice of poles is changed or transferred below.

Let $`U,W`$ be any maximum cut, of either parity. Retain every vertex
and put
```math
 H=(V(G),E(U,W)),\qquad
 F=E(G[U])\cup E(G[W]),\qquad
 M=V(F),\qquad Z=V(G)\setminus M.
```
Flipping one vertex shows that every vertex has at least two incident
cross edges. Thus $`F`$ is a matching, and the degrees in $`H`$ are
two on $`M`$ and three on $`Z`$. More generally, flipping an arbitrary
vertex set $`S`$ gives the exact inequality
```math
             |\delta_F(S)|\le |\delta_H(S)|
             \qquad(S\subseteq V(G)).                         \tag{MX1}
```
This includes disconnected sets. It follows because the change in
cut size is $`|\delta_F(S)|-|\delta_H(S)|`$.

Write $`n=|V(G)|`$, $`k=|F|`$, $`z=|Z|`$, and $`p=|E(H)|`$.
The physical degree ledger is
```math
       z=n-2k,\qquad p=\frac{3n}{2}-k=n+\frac z2.              \tag{MX2}
```
In this counterexample $`k>0`$ and $`z>0`$. If $`k=0`$, $`G`$ is
bipartite cubic and has a perfect matching by Hall's condition;
its complement consists of even cycles. If $`z=0`$, $`F`$ is a
perfect matching and the cross graph itself consists of even cycles.
Either case gives a three-edge-coloring. To see explicitly that this
gives a five-flow, orient the cycles formed by colors one and two,
and those formed by colors one and three. Add the first unit
circulation to twice the second. On their common color the possible
values are $`\pm1\pm2`$, all nonzero modulo five, and on the other
colors they are $`\pm1`$ or $`\pm2`$.

## 2. The short subdivisions and the cubic cross core

The graph $`H`$ is connected: a nontrivial zero $`H`$-cut would also
have zero $`F`$-cut by MX1, contradicting connectivity of $`G`$.
It is bridgeless: a one-edge $`H`$-cut has at most one $`F`$ edge,
contradicting three-edge connectivity of $`G`$. **MX3**

There cannot be an $`H`$-path on three consecutive vertices of $`M`$.
For such a triple, simplicity and the absence of triangles exclude
both an extra $`H`$ edge and any $`F`$ edge within the triple.
Its $`H`$-cut would have size two and its $`F`$-cut size three,
contrary to MX1. Consequently
```math
                         H[M]\text{ is a matching}.           \tag{MX4}
```
In particular the original induced graph $`G[M]=F\cup H[M]`$
consists of alternating paths and alternating even cycles. Every
path has an even number of vertices and starts and ends with an
$`F`$ edge, since every vertex of $`M`$ has exactly one $`F`$ edge.

Suppress the degree-two vertices of $`H`$, obtaining a cubic graph
$`K`$ on $`Z`$. This is well-defined because $`H`$ is connected
and $`Z`$ is nonempty. Keep the actual original path $`P_a`$
representing every edge $`a\in E(K)`$. By MX4 each such path has
length one, two or three. The paths have disjoint interiors.
Connectivity and bridgelessness survive suppression. A loop would
lift to an original cycle of length at most three, and parallel
edges would lift to one of length at most six. Thus $`K`$ is simple.

It is also three-edge-connected. Suppose a two-edge cut of $`K`$
exists. Lift it to a two-edge cut of $`H`$ by choosing a cut point
on each of the two boundary paths. Assign every other path's
interior to the shore containing its ends. Both lifted shores
contain a vertex of $`Z`$. By MX1 this gives an original $`G`$-cut
of size at most four, and three-edge connectivity makes its size
three or four.

Every original three-cut isolates one vertex, and every four-cut
has a shore of two adjacent vertices. Indeed cyclic six connectivity
gives a forest shore; if it has $`v`$ vertices and $`c`$ components,
its cubic boundary is $`v+2c`$, where $`v\ge c\ge1`$.
These are the only solutions for boundary three or four.
In our lifted cut the small shore must contain a vertex of $`Z`$.
A singleton in $`Z`$ has $`H`$-cut three. For two adjacent vertices
with at least one in $`Z`$, their joining edge belongs to $`H`$
and their $`H`$ degrees sum to at least five; their $`H`$-cut has
size at least three. Both contradict the lifted two-cut. Therefore
```math
 \begin{gathered}
 K\text{ is simple, cubic and three-edge-connected},
 \\ |V(K)|=z\lt n,\qquad 1\le |E(P_a)|\le3.
 \end{gathered}                                                 \tag{MX5}
```
Original minimality supplies a nowhere-zero five-flow on $`K`$.
This does not assert that $`K`$ inherits the original nonflow source.

There is a stronger girth conclusion than the subdivision lengths
alone give. Suppose a simple $`K`$ cycle has $`b\le5`$ vertices.
Its expansion is an original $`H`$ cycle $`C`$ of length
$`\ell=a+b\le3b\le15`$, where $`a`$ counts its $`M`$ vertices.
It has no chord in the original $`G`$: any chord would give an
original cycle of length at most $`\lfloor\ell/2\rfloor+1\le8`$.
In particular no $`F`$ edge has both ends on $`C`$. Hence
```math
       |\delta_F(V(C))|=a,\qquad |\delta_H(V(C))|=b.
```
MX1 gives $`a\le b`$, so $`\ell\le2b\le10`$, contrary to
original girth eleven. We have proved
```math
                         \mathop{\mathrm{girth}}(K)\ge6.       \tag{MX6}
```

## 3. The matching interaction graph

Define $`J`$ on the vertex set $`E(K)`$. For each original
$`f\in F`$, join the two $`K`$ edges whose physical paths contain
the two ends of $`f`$. Every vertex of $`M`$ is the end of exactly
one $`F`$ edge, so
```math
       \deg_J(a)=|V(P_a)\cap M|=|E(P_a)|-1\le2,
       \qquad |E(J)|=k.                                       \tag{MX7}
```
There is no loop: its two endpoints would be the two consecutive
internal vertices of one length-three path, already joined by an
$`H`$ edge, contradicting simplicity of $`G`$.
There are no parallel edges: both corresponding paths would have
two internal vertices; the two $`F`$ edges and the internal $`H`$
edge of each path would form an original four-cycle.

Thus $`J`$ is a simple union of paths, cycles and isolated vertices.
A cycle of length $`r`$ in $`J`$ uses two internal vertices on
each corresponding physical path. Joining these consecutive
vertices by their $`H`$ edge and using the indicated $`F`$ edges
gives a literal original cycle of length $`2r`$. Therefore
```math
            \text{every cycle of }J\text{ has even length at least six}.
                                                                    \tag{MX8}
```
Indeed that original cycle has exactly $`r`$ edges across the
original cut, its $`H`$ edges, and $`r`$ within the two shores,
its $`F`$ edges. The number of cut crossings is even, so $`r`$
is even. In particular $`J`$ is bipartite.

There is also an exact parity relation on $`K`$. Restrict the
original two shore colors to $`Z=V(K)`$. The endpoints of $`a`$
have the same color exactly when $`P_a`$ has even length. Among
the lengths one, two and three this is exactly length two, or
$`\deg_J(a)=1`$. Therefore deleting the degree-one vertices of
$`J`$, viewed as edges of $`K`$, leaves a bipartite subgraph of
$`K`$ with this literal original coloring.

Neither this assertion nor MX6 bounds the number or lengths of
path components of $`J`$, or the number of vertices of $`K`$.

## 4. An exact description of every flow

There is a different contraction which retains every possible flow,
including those outside the perfect-matching sectors. Contract all
edges of $`F`$ and call the resulting graph $`Q=G/F`$. Its edges
are exactly the physical edges of $`H`$. The contraction stays
within each maximum-cut shore, so $`Q`$ is bipartite and has no
loops. Its degree-three vertices are $`Z`$; its degree-four vertices
are the contracted matching edges. At each degree-four vertex keep
the **physical partition into two pairs** determined by the two
old endpoints. The partition is part of the data.

Orient $`H`$ from $`U`$ to $`W`$, and orient every $`f\in F`$
once as $`u_f\to v_f`$. Write $`\mathcal C(Q)`$ for its
$`\mathbb F_5`$ circulation space, allowing zero coordinates.
For $`g\in\mathcal C(Q)`$, let $`b_{u_f}(g)`$ be the signed
outgoing sum of the two $`H`$ currents at the old endpoint $`u_f`$.
The equation at the contracted vertex says
$`b_{v_f}(g)=-b_{u_f}(g)`$. Consequently the unique lift to
a circulation on the entire original graph has
```math
                 f\text{-current }T_f(g)=-b_{u_f}(g).          \tag{MX9}
```
This proves a linear isomorphism between $`\mathcal C(Q)`$ and
$`\mathcal C(G)`$, inverse to forgetting the $`F`$ coordinates.
At a vertex of $`U`$ the quantity $`b_{u_f}`$ is the ordinary sum
of its two cross-edge coordinates; at a vertex of $`W`$ it is the
negative of that sum. Its nonzero condition is the same in either
case. Thus **all** nowhere-zero five-flows on $`G`$ correspond
bijectively to
```math
 \{g\in\mathcal C(Q):
       g_e\ne0\ (e\in E(Q)),\quad T_f(g)\ne0\ (f\in F)\}.
                                                                    \tag{MX10}
```
The physical pair-sum restrictions cannot be omitted or replaced
by ordinary conservation at the degree-four vertices.

These $`k`$ transition functionals are linearly independent.
In fact, prescribe arbitrary currents on $`F`$. Their incidence
vector has total sum zero. Since $`H`$ is connected, its incidence
matrix realizes every such balanced demand over $`\mathbb F_5`$:
one may solve successively on a spanning tree. The resulting
circulation on $`G`$ projects to a point of $`\mathcal C(Q)`$
with the prescribed $`T_f`$. Hence the exact sequence and dimensions
are
```math
 \begin{gathered}
 0\longrightarrow\mathcal C(H)
 \longrightarrow\mathcal C(Q)
 \xrightarrow{\ T\ }\mathbb F_5^{F}\longrightarrow0,
 \\ \dim\mathcal C(H)=\frac z2+1,\qquad
 \dim\mathcal C(Q)=\frac n2+1,\qquad
 \mathop{\mathrm{rank}}T=k.
 \end{gathered}                                                 \tag{MX11}
```
The surjectivity proof permits zero currents and makes no
nowhere-zero extension claim. On the other hand, the five-flow
on the smaller $`K`$ subdivides to an actual nowhere-zero flow
on $`H`$. Its image on $`Q`$ has every $`T_f=0`$. Thus the
nowhere-zero locus of $`\mathcal C(Q)`$ is nonempty even though
the transition constraints cannot all be avoided.

## 5. The simultaneous critical-source conditions

Every original edge $`e`$ has an actual private circulation:
it is zero at $`e`$ and nonzero at every other edge. Indeed
$`G-e`$ is connected and bridgeless by three-edge connectivity.
Suppress its two degree-two vertices. A loop or a parallel pair
would lift to an original cycle of length at most four, excluded
by girth. The resulting smaller simple bridgeless cubic graph
has a five-flow by original minimality. Lift by subdivision and
put zero on $`e`$. This is the same
[physical private-witness argument](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover),
applied to all original edges.

Project these witnesses to $`Q`$. For each $`f\in F`$ there is
an actual nowhere-zero $`Q`$-flow $`g^{(f)}`$ satisfying
```math
          T_f(g^{(f)})=0,\qquad
          T_{f'}(g^{(f)})\ne0\quad(f'\ne f).
```
Since $`G`$ itself has no five-flow, the $`k`$ independent
hyperplanes $`T_f=0`$ therefore give an **irredundant cover of
the nowhere-zero flow locus of $`Q`$**. This is not a cover of
the whole vector space by these $`k`$ hyperplanes.
For each $`e\in E(H)`$ there is additionally a $`Q`$ circulation
with exactly its $`e`$ coordinate zero and with every $`T_f`$
nonzero. Equivalently the full collection of physical coordinate
and transition hyperplanes is an irredundant cover of
$`\mathcal C(Q)`$. **MX12**

This combines the original absence and all private witnesses with
the two exact maximum-cut reductions. A finite-core argument must
still use these simultaneous conditions to control $`z`$ or $`k`$,
or to produce one point in MX10. Independence in MX11 alone does
not imply nonvanishing on the nowhere-zero locus. The smaller
$`K`$ and the graph $`J`$ are not asserted to inherit an absent
boundary, a private family, or any original allocation minimum.

**Review and verification.** The author checked the entire saved
argument against the stated original source and the complete
maximum-cut sector note. An independent reader checked all MX1--MX12
at SHA-256
f4de7b7c8bf587896c8840531128fae43401dfd34b235c409235d2b99bf95a75,
reopening the complete physical deletion and private-witness arguments.
That reader then checked every saved parity, lead and receipt change
and the complete navigation addition at SHA-256
ca3c476b07c1f4d99343160a9223a2f140d2f0f7b17a46b4faeaaca7ca0f051c,
independently reconstructing the previously reviewed proof bytes.
The author read all final changes. Scoped Markdown, repair idempotence,
all four exact dependency headings, whitespace and Pandoc MathML
conversion checks pass for the final proof and navigation.
No formal verification or graph-order bound is claimed.
