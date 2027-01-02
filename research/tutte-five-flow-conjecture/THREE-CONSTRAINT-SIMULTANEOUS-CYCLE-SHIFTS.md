# Simultaneous flow shifts and the cactus obstruction

Let $`h`$ be a mod-five circulation whose exact zero set is $`F`$. Give each marked edge its own adjustable current. If each unmarked edge depends on at most two parameters, then a degree bound on their interactions forces **every connected obstruction to be a cactus**. Under that degree bound, three available values at every parameter suffice to repair every zero simultaneously, regardless of the number of parameters.

## Constructing the lists and forbidden pairs

Fix an orientation. For each $`i\in F`$ choose a circulation $`v_i`$ restricting to the $`i`$th unit vector on $`F`$. One choice is a cycle through $`i`$ avoiding the other marked edges, signed appropriately. Arbitrary circulation directions work too. For the maximum-cut construction, a base circulation and directions exist by [MX9–MX12](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md).

Consider the circulation

```math
 h(x)=h+\sum_{i\in F}x_i v_i.
```

Its value on marked edge $`i`$ is $`x_i`$. Initialize the list at each parameter to $`\mathbb F_5^*`$. For every unmarked edge $`e`$ let $`S_e=\{i:v_i(e)\ne0\}`$. Assume $`|S_e|\le2`$, a hypothesis on the chosen directions. An empty set gives an already nonzero value. If $`S_e=\{i\}`$, remove $`-h(e)/v_i(e)`$ from the list of $`i`$. Write $`L_i`$ for the final list, counting duplicate exclusions once. If $`S_e=\{i,j\}`$, fix an order on the indices and forbid

```math
 x_j=\phi_e(x_i),\qquad \phi_e(x)=a_ex+b_e,\qquad
 a_e=-v_i(e)/v_j(e)\ne0,\quad b_e=-h(e)/v_j(e)\ne0.
```

Let $`D`$ be the loopless multigraph on the parameters with an edge for each binary constraint. Duplicate affine functions on the same ordered pair can be merged. Constraints with no forbidden pair in the lists can be removed. Each remaining constraint forbids a matching since its map is injective. Its inverse also has nonzero constant term. A choice of one value per list avoids all these matchings exactly when $`h(x)`$ is nowhere-zero.

## Classification under the degree bound

Suppose a connected component of $`D`$ satisfies $`d_D(i)\le |L_i|`$ at each vertex, counting multiplicity. If it is uncolourable, every degree equals the corresponding list size. Every block with an edge is a bridge or a cycle, allowing a cycle of two parallel edges. At each cut vertex the list partitions among its incident blocks. Each block is uncolourable on its restricted lists, whose sizes equal the degrees within that block. An isolated vertex is uncolourable precisely when its list is empty.

For general forbidden matchings the correspondence-colouring theorem of Bernshteyn, Kostochka and Pron allows additional blocks, including cliques and their uniform edge multiples. The following direct proof uses the affine maps and the common missing value zero. [General theorem, Theorem 9](https://arxiv.org/pdf/1609.00763).

A strict surplus at one vertex of a connected degree-feasible component gives a greedy colouring. Root a spanning tree at that vertex and colour children before parents. Each nonroot vertex has an uncoloured parent, so at most its degree minus one colours have been forbidden. At the root its surplus suffices. Thus every list of an uncolourable component is tight.

If the component splits into two connected parts $`A,B`$ meeting only at a cut vertex $`u`$, let $`P_A,P_B\subseteq L_u`$ be the values extendible in the two parts. They are disjoint since any common value glues the two choices. At most $`d_A(u)`$ values of $`L_u`$ are outside $`P_A`$, since any larger collection of such values used as the root list in $`A`$ gives a colouring by the greedy argument. The analogous bound for $`B`$ and $`|L_u|=d_A(u)+d_B(u)`$ force $`P_A,P_B`$ to partition the list, with sizes $`d_B(u),d_A(u)`$. Give $`A`$ the local list $`P_B`$ at $`u`$, and $`B`$ the list $`P_A`$. Both restrictions are uncolourable and degree-feasible. Induction gives the claimed block restrictions.

In an uncolourable block with an edge, fix any value at any vertex $`u`$ and delete $`u`$. The remaining graph is connected, including the one-vertex remainder of a two-vertex block. Each remaining vertex loses at most one colour for each edge to $`u`$. Its list is therefore degree-feasible, and any surplus would give a completion. Consequently every edge from $`u`$ forbids a colour at its far end for every choice at $`u`$. Applying this at both ends shows that every edge map carries its local list bijectively onto the other local list. All local lists have one common size $`s`$ and the block is $`s`$-regular.

For $`s=4`$ the lists are $`\mathbb F_5^*`$. An affine bijection carrying one onto the other must fix the unique missing point, contradicting $`b_e\ne0`$. For $`s=3`$ write the complement of each local list as $`\{0,c_i\}`$. Each edge map from $`i`$ to $`j`$ must send $`0`$ to $`c_j`$ and $`c_i`$ to $`0`$. In normalized coordinates $`y_i=x_i/c_i`$, every forbidden equality becomes $`y_j=1-y_i`$. Choosing $`y_i=2`$ everywhere is admissible since the normalized list is $`\{2,3,4\}`$ and $`1-2=4`$ in the field. This contradiction excludes size three. A connected regular block of degree one is a single edge, and one of degree two is a cycle. This proves the classification.

On a cycle block each local list consists of two values. A forbidden bijection leaves exactly one allowed bijection along each edge. Compose the allowed bijections once around the cycle, using the second parallel edge for the return in a digon. The block is uncolourable exactly when the resulting permutation exchanges the two starting values. A bridge has singleton local lists and their unique pair is forbidden.

## Consequences for a critical cover

If every component satisfies the degree bound and every $`|L_i|\ge3`$, the directions give a simultaneous nowhere-zero flow. A finite connected cactus with an edge has a vertex of degree at most two, by taking a noncut vertex of an end block or any vertex of a single block. Tightness there contradicts its list size. Thus it suffices for each direction to see at most one distinct nonzero exclusion on singly used edges and at most $`|L_i|`$ incident binary constraints. In particular four binary constraints are allowed at a parameter with all four shifts available.

Even when the chosen directions violate the degree bound, take an inclusion-minimal uncolourable induced set of parameters, keeping the original lists and their mutual constraints. It is connected and has internal degree at least its list size at every vertex, since any colouring after deleting that vertex must forbid all its values. Thus either some internal degree strictly exceeds the list size or every internal degree equals it and the cactus classification applies. Every two-parameter-per-edge packet in a genuine counterexample must contain such a set.

The earlier [edge-disjoint construction](UNBOUNDED-ISOLATED-MATCHING-INTERACTIONS.md) has no binary constraints. The present theorem permits overlapping directions on arbitrarily many edges. Constructing suitable directions satisfying the support and degree hypotheses in an arbitrary minimum counterexample remains open. Failure on one family of directions alone would leave the other circulations untested.

A [three-parameter extension](THREE-PARAMETER-WITNESSES-FOR-SIMULTANEOUS-SHIFTS.md) obtains a greedy surplus by cancelling the constant term on one physical edge. It handles components spanned by suitable triples, including those with additional higher-arity constraints.
