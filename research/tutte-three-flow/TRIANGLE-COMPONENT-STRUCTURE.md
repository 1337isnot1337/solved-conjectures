# Triangle components of the wheel-free source

Every nonempty edge-sharing triangle component of the retained
$`\Gamma`$ is exactly a triangle-tree. A vertex belongs to at most
two such components. This is a structural consequence of
[wheel exclusion](WHEEL-FREE-SEVEN-PORT-CORE.md) and full
boundary-criticality; it does not bound component sizes, the number
of components or their attachments.

Keep the [conditional source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data):
$`\Gamma`$ is simple and fully $`\beta_M`$-critical, with degrees
four or five. The
[original upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain.

## 1. Group-connected subgraphs are excluded

There is no nontrivial $`\mathbb Z_3`$-connected subgraph $`H`$.
If $`V(H)`$ is proper, contract its vertex set. Full
boundary-criticality supplies a flow of the boundary quotient.
Orient unused internal edges arbitrarily and use group connectivity
on $`H`$ to meet the resulting balanced residual at every old vertex.
This lifts the flow to $`\Gamma`$, a contradiction.
If $`H`$ spans $`\Gamma`$, orient the unused edges arbitrarily and
use group connectivity to realize the remaining balanced residual.
This again realizes the missing $`\beta_M`$.

## 2. A growing triangle-tree cannot close onto an old vertex

Use the definition in
[Li–Li–Wang, Graphs and Combinatorics 36 (2020), printed p. 1799, Definition 1.1](https://lijiaao-dm-nk.com/pdf/pub/Jiaao23_Triangle-trees_GC20.pdf):
a triangle-tree starts with a triangle and repeatedly adds a new
vertex joined to the endpoints of an old edge.
For each vertex $`v`$ of a triangle-tree $`T`$, the graph
$`T[N_T(v)]`$ is a tree. At the creation of $`v`$ its neighbor
graph is an edge; each later new neighbor joins exactly one old
neighbor of $`v`$, adding a leaf.

Suppose a triangle $`uvx`$ of $`\Gamma`$ shares the edge $`uv`$
with $`T`$. If $`x\notin V(T)`$, it extends $`T`$ by one
triangle-tree step. Suppose instead that $`x\in V(T)`$.

If both $`ux,vx`$ already belong to $`T`$, no edge is added.
If exactly one is new, say $`ux`$, then $`u,x`$ are old neighbors
of $`v`$. The new edge closes a cycle in the tree $`T[N_T(v)]`$,
producing a literal wheel with center $`v`$. That is excluded.

If both edges are new, use the same paper's Lemma 2.4(ii), printed
p. 1802: if $`u,v,w`$ belong to a triangle-tree and $`w`$ lies
outside a shortest $`uv`$ triangle-path, adjoining $`uw,vw`$
gives a $`\mathbb Z_3`$-connected graph. Here $`u,v`$ are adjacent,
so take an old triangle on $`uv`$ as the trivial triangle-path.
The vertex $`x`$ belongs to no such triangle because neither
$`ux`$ nor $`vx`$ is in $`T`$. Thus $`T+ux+vx`$ is a
nontrivial group-connected subgraph, excluded by Section 1.
The source allows adjacent $`u,v`$; its proof also explicitly
handles coincident endpoints by choosing a triangle.

Therefore an old-vertex triangle sharing an edge with $`T`$ can
add no edge.

## 3. Exact edge-sharing components and scope

Declare two edges lying in triangles equivalent when a sequence of
triangles, consecutive ones sharing an edge, connects them. Start
with any triangle of a class and expose its other triangles in an
edge-sharing traversal. Section 2 shows that every triangle adding
an edge also adds one new vertex by a triangle-tree step. All other
exposed triangles add no edges. At completion the whole edge class
is exactly a triangle-tree.

This traversal proves the needed definition bridge. It does not
replace the primary source's pair-of-edges triangle-path definition
of triangular connectivity by an assumed equivalence. The source's
Theorem 5.1 and Proposition 2, printed p. 1812, classify graphs with
that exact property; they are not needed in the traversal proof.

Distinct triangle components are edge-disjoint but can share vertices.
Each consumes at least two incident edges at every one of its
vertices. Since $`\Delta(\Gamma)\le5`$, a vertex belongs to at most
two components. Edges in no triangle remain outside the decomposition.

There is no bound here on the size or number of components, or on
the graph of their attachments. No spanning triangle-tree is forced,
and the published spanning-tree flow theorem is not promoted to
$`\Gamma`$. A triangle-tree contraction also needs an exact residual
lift before it can be used in the seven-port minimum.

## Written-proof review

The coordinating and independent Mahler reviewers passed the complete
actual proof and the exact primary passages, including the
adjacent-endpoint use of Lemma 2.4(ii), the neighbor-tree induction,
traversal equality and component-membership count. Both reviewers then
read and passed the complete saved proof and navigation at the reviewed
hashes. Scoped Markdown, local targets, control bytes and whitespace
checks passed. The final change records only those completed reviews.
No numerical test, formal verification, order bound or conjecture
resolution is claimed.
