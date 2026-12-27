# Transferring the last forward edges in an infinite-color Ramsey problem

OpenAI Codex and Cinna Davis · 27 December 2026

All graphs are simple. A copy is an ordinary subgraph. Write $`G\to_\lambda H`$ if every map $`E(G)\to\lambda`$ is constant on the edges of some copy of $`H`$. We work in ZFC, with no restriction on the cardinality of $`G`$. The graph $`H`$ is finite and has at least one edge.

**Consequences.** Suppose that for each infinite $`\lambda`$ there is a $`K_{r+1}`$-free graph arrowing $`X`$ in $`\lambda`$ colors. If $`X`$ is finite and nonbipartite, the same statement holds for the cone over $`X`$ with $`K_{r+2}`$ forbidden. In particular for $`s\ge1`$ and $`t\ge2`$ one can force the join of $`K_s`$ with $`C_{2t+1}`$ while forbidding $`K_{s+3}`$. In place of the cycle one can also take any finite subgraph of a shift graph of width at least two, giving examples with arbitrarily high chromatic number at fixed clique bound.

For [Erdős 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085), when such a join target contains $`K_{s+2}`$ and the forbidden graph is a clique, this last result decides the pair. If the forbidden clique has size at most $`s+2`$, a one-color host is impossible. If it is larger, there is a host even for each infinite palette. We do not classify general forbidden graphs here.

The method extends the [finite clique induction](https://github.com/1337isnot1337/solved-conjectures/blob/00e653a185590b2833287b5eafbdbe3b6b71819a/research/erdos-596-edge-ramsey/clique-targets.md). A table keeps track of all the earlier outgoing colors of a candidate vertex. This allows simultaneous changes at many vertices, with their last edges going to different layers.

## 1. The hypothesis on a smaller host

Fix an infinite $`\lambda`$. Write $`h=|H|`$ and take a well-ordered set $`I`$ of cardinality $`(2^\lambda)^+`$. By the Erdős–Rado theorem every $`\lambda`$-coloring of pairs from $`I`$ admits a homogeneous set of size $`h`$. Put $`\nu=\lambda^{|[I]^2|}`$.

Let $`T`$ be a nonempty well-ordered graph. Forward means from a smaller to a greater vertex. Assume that for every coloring of $`E(T)`$ in $`\nu`$ colors one can do the following.

1. Order the vertices of $`H`$ as $`1,\ldots,h`$ and choose labels $`a_1,\ldots,a_h\in T`$ and a color $`f`$. Both the order and the labels may depend on the coloring. For each $`p`$ with a later neighbor let $`L_p`$ be its last such neighbor in this order.
2. For every edge $`pq`$ of $`H`$ with $`p\lt q\lt L_p`$ require a forward edge $`a_pa_q`$ of color $`f`$ in $`T`$.
3. For every $`p`$ with $`L_p`$ defined require some forward edge $`a_pb_p`$ of color $`f`$ in $`T`$. There is no restriction on how $`b_p`$ relates to $`a_{L_p}`$.

In other words, deleting one last edge per vertex leaves a graph that has to map into the forward edges of one color. Each vertex that lost an outgoing edge must also have a forward neighbor in that color. The map need not be injective.

**Theorem.** Under this hypothesis there is a well-ordered $`G\to_\lambda H`$ in which the earlier neighbors of each vertex admit a map to $`T`$ sending every forward edge to a forward edge. In particular, if $`T`$ has no $`K_{r+1}`$, then $`G`$ has no $`K_{r+2}`$.

## 2. Constructing the graph

Write $`N^+(t)`$ for the later neighbors of $`t`$ in $`T`$. Use $`\bot\notin\lambda`$ and put

```math
 D=(\lambda\cup\{\bot\})^{I\times T}.
```

Choose an infinite cardinal $`B`$ larger than $`|T|`$ and than the number of maps $`T\times I\to\mathcal P(D\times\lambda)`$. Set

```math
 Z=\mathcal P(B)^I,\qquad N=|B\times T\times Z|.
```

Construct $`G`$ by recursion in independent layers $`G_k`$, $`k\in I`$, ordered first by layer and then by an arbitrary well-order within each layer. At stage $`k`$ use every subset $`M`$ of the preceding layers for which $`G[M]`$ has a map sending forward edges to forward edges of $`T`$. For each such $`M`$ make $`(\lambda^{|M|}\cdot N)^+`$ vertices with earlier neighborhood exactly $`M`$. This uses only sets at each step. The earlier-neighbor property holds by definition. The predecessors of the latest vertex in a clique would have to map injectively to a clique in $`T`$.

## 3. Choosing blocks for a given coloring

Fix $`c:E(G)\to\lambda`$. In layer $`i`$ we will choose injections

```math
 p_i:B\times T\times Z\longrightarrow G_i,\qquad e_i:T\longrightarrow B
```

in that order. Call $`p_i(b,t,z)`$ a selected vertex in block $`b`$ of layer $`i`$. Use the notation $`v_i(t,z)=p_i(e_i(t),t,z)`$. We maintain that the selected vertices in a block have identical earlier neighborhoods and identical colors to each earlier neighbor.

At stage $`k`$ all earlier choices have been made. An entry $`v_i(t,z)`$ with $`i\lt k`$ is live at this stage if

```math
 z(j)=e_j[N^+(t)]\quad (i\lt j\lt k).
```

For $`b\in B`$ take $`M_b`$ to be the set of earlier live entries with $`b\in z(k)`$. The map $`v_i(t,z)\mapsto t`$ witnesses that $`M_b`$ is allowed. Indeed the map is well-defined by injectivity. For an edge in $`M_b`$ from $`v_i(t,z)`$ to $`v_j(u,y)`$ with $`i\lt j`$, selection at stage $`j`$ required $`e_j(u)\in z(j)`$. Liveness at $`k`$ implies $`u\in N^+(t)`$.

For each different $`M_b`$ select $`N`$ of its copies with the same vector of colors to $`M_b`$. There are at most $`\lambda^{|M_b|}`$ vectors and more than $`\lambda^{|M_b|}\cdot N`$ copies. Assign distinct vertices among these to $`p_k(b,t,z)`$, enough even when several blocks use the same set. Write $`s_b:M_b\to\lambda`$ for the common vector at stage $`k`$.

For an earlier entry $`v=v_i(t,z)`$ let $`\gamma_k(v)\in D`$ record, at $`(j,u)`$ with $`i\lt j\lt k`$, the color from $`v`$ to any selected vertex in block $`e_j(u)`$ at layer $`j`$. Record $`\bot`$ when the edge is absent or the index is outside this range. The block property makes this well-defined.

Use the following table at $`k`$, with empty entries at $`i\ge k`$.

```math
 S_b(t,i)=\{(\gamma_k(v),s_b(v)):\ v=v_i(t,z)\in M_b,\ z\in Z\}.
```

Some table occurs at least $`|T|`$ times by the choice of $`B`$. Choose $`e_k`$ injecting $`T`$ into blocks with that table. This completes the recursion. In particular the data used for the table concern only the current and previous stages.

## 4. Simultaneous transfer

After all choices have been made, put $`z_t(j)=e_j[N^+(t)]`$ for every $`j`$, and mark $`m_i(t)=v_i(t,z_t)`$. Each mark is live at every later stage. Color every forward edge $`tu`$ of $`T`$ by the matrix

```math
 f_{tu}(i,j)=c(m_i(t)m_j(u))\quad(i\lt j).
```

The edge exists because $`e_j(u)\in z_t(j)`$, and has the same color with any selected vertex in that block at layer $`j`$. There are at most $`\nu`$ matrices. Use the hypothesis of Section 1 to obtain an order of $`H`$, labels $`a_p`$, witnesses $`b_p`$ and one matrix $`f`$. Take $`i_1<\cdots\lt i_h`$ in $`I`$ with $`f(i_p,i_q)=d`$ for a fixed $`d`$ and all $`p\lt q`$.

Start with $`w_p=m_{i_p}(a_p)`$. For each $`p`$ having a later neighbor, work with the table at layer $`k=i_{L_p}`$. By the edge $`a_pb_p`$, we have

```math
 (\gamma_k(w_p),d)\in S_{e_k(b_p)}(a_p,i_p)
                         = S_{e_k(a_{L_p})}(a_p,i_p).
```

Choose $`x_p=v_{i_p}(a_p,y_p)`$ witnessing the membership on the right. In particular $`x_p`$ belongs to $`M_{e_k(a_{L_p})}`$ at this stage and sends color $`d`$ to the selected vertices in that block. For each $`p`$ without a later neighbor let $`x_p=w_p`$.

Every $`x_p`$ remains in the same layer and block as $`w_p`$. For an edge $`pq`$ of $`H`$ with $`p\lt q`$, if $`q=L_p`$, the membership just obtained gives $`c(x_px_q)=d`$. If $`q\lt L_p`$, the coordinate $`(i_q,a_q)`$ in $`\gamma_k(w_p)`$ is $`d`$ by $`f_{a_pa_q}=f`$. The equality $`\gamma_k(x_p)=\gamma_k(w_p)`$ gives the edge and color to $`x_q`$. This argument uses no condition on the word of the new endpoint $`x_q`$. Distinct layers ensure distinct vertices. This proves the theorem.

## 5. Cones

Let $`X`$ be finite and nonbipartite. Assume that for every infinite $`\mu`$ there is a $`K_{r+1}`$-free graph arrowing $`X`$ in $`\mu`$ colors. Take such a $`T`$ for $`\mu=\nu`$ with any well-order. To apply the theorem to the cone $`H`$ over $`X`$, refine a given $`\nu`$-coloring of $`T`$ by the bit indicating whether the greater endpoint has a still greater neighbor in the original edge color. This still uses at most $`\nu`$ colors.

Take a copy of $`X`$ monochromatic in the refinement, with original color $`f`$. It has a forward path of two edges. Otherwise every vertex is a source or a sink, allowing a bipartition. The first edge of that path has bit yes, so every edge of the copy has this bit. Therefore every vertex incident to an edge of the copy has a later neighbor in color $`f`$. For vertices with an outgoing edge this is immediate. For the other nonisolated vertices use the bit on an incoming edge.

Order $`X`$ by this copy and place the apex last. Use the copy as labels, reassigning isolated vertices of $`X`$ to any label with a later edge of color $`f`$. Give the apex an arbitrary label. Deleting every last forward edge removes precisely the edges to the apex. All hypotheses hold and $`G`$ omits $`K_{r+2}`$. Since the conclusion is for every infinite palette, this can be iterated to join $`X`$ with any finite clique.

## 6. Starting from shifts

For $`t\ge2`$ let $`S_t(L)`$ have as vertices the increasing $`t`$-tuples in a linear order $`L`$, with edges directed by

```math
 (x_1,\ldots,x_t)\longrightarrow (x_2,\ldots,x_t,y)
 \quad(x_t\lt y).
```

Take any order of $`H`$ for which, after deleting all last forward edges, the remaining forward edges map to directed edges of $`S_t(\mathbb Q)`$. For $`T`$ use $`S_t(\kappa)`$ in lexicographic order for a sufficiently large cardinal $`\kappa`$. Each $`t+1`$ element subset of $`\kappa`$ gives a single directed edge, from its first to its last window. By Erdős–Rado, for any $`\nu`$ colors we can take a homogeneous set of coordinates large enough for all the finitely many rational coordinates used in the map, with one extra greatest coordinate. Transfer the map in order. Appending that extra coordinate after dropping the first gives a forward neighbor of the common color for every label. The theorem applies.

The shift graph has no odd closed walk shorter than $`2t+1`$. Here is a verification. Traverse such a putative walk in the direction with more forward steps than backward ones. Give the steps signs $`+1`$ and $`-1`$, respectively. Rotate the walk so every suffix has nonnegative sum, by cutting at a maximum of the original partial sums. There are fewer than $`t`$ backward steps. Track a coordinate, starting at position one. On a backward step move the position up by one. On a forward step decrease it by one unless it is already one, in which case stay at one. The position never exceeds $`t`$, and it ends at one since the final position minus one is the largest excess of backward over forward steps on a suffix, including the empty suffix. The coordinate value is unchanged except on forward steps at position one, when it strictly increases. There is at least one such step by the positive total sum. This contradicts return to the starting tuple.

Consequently $`G`$ has no $`K_4`$. In fact its earlier neighborhoods have no odd cycle shorter than $`2t+1`$. For $`H=K_3`$ deletion leaves just one forward edge, so this also gives a base case for the clique induction. For $`H`$ the cone over a finite subgraph $`X`$ of $`S_t(\mathbb Q)`$, order $`X`$ lexicographically and put the apex last. The remaining edges are exactly those of $`X`$. Applying Section 5 a further $`s-1`$ times proves the announced join result. If $`X`$ is edgeless and nonempty the first cone is bipartite, so for this case take instead any finite shift subgraph containing $`X`$ and an edge, and use subgraph containment. The same enlargement handles empty $`X`$.

Here are details on the range of examples.

* For two disjoint increasing $`t`$-tuples $`A,B`$ and a point $`x`$ with $`A\lt x\lt B`$ coordinatewise, the sliding windows in $`AB`$ and $`AxB`$ give paths from $`A`$ to $`B`$ of lengths $`t`$ and $`t+1`$. Their interiors are disjoint since only the second path uses $`x`$ and all its internal windows do so. This gives $`C_{2t+1}`$.
* The finite shifts $`S_t([n])`$ have unbounded chromatic number as $`n`$ increases. A proper $`q`$-coloring yields a proper $`2^q`$-coloring of $`S_{t-1}([n])`$ by recording the set of colors of all one-coordinate continuations. Adjacent shorter windows differ since their concatenation with overlap has a color in the first set and absent from the second. Iterate down to $`S_1([n])=K_n`$.

The shifts and their use for targets before coning are discussed in [the earlier shift note](https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-596-edge-ramsey/shift-odd-cycle-witnesses.md). That note also gives the two-path example. The cone construction here concerns the **target**. The [iterated cone obstructions](https://github.com/1337isnot1337/solved-conjectures/blob/b55f5ad5bbf1e7fcd2e066ebfe3d7afdab3247da/research/erdos-hajnal-finite-countable-edge-ramsey/ITERATED-CONES.md) concern the **forbidden graph**. The infinite-color triangle case has independent proofs and is not a new claim. See the [source discussion in the clique paper](https://github.com/1337isnot1337/solved-conjectures/blob/00e653a185590b2833287b5eafbdbe3b6b71819a/research/erdos-596-edge-ramsey/clique-targets.md#1-the-starting-point).
