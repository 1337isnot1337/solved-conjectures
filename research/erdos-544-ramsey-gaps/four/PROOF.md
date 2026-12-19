# Four more vertices for one more independent vertex

**Theorem.** Every finite simple triangle-free graph $`G`$ with a vertex of degree at least three admits a triangle-free graph $`H`$ such that

```math
|V(H)|=|V(G)|+4,\qquad \alpha(H)\le \alpha(G)+1.
```

The operation can replace vertices and edges. It need not preserve $`G`$ as an induced subgraph.

**Ramsey consequence.** For every integer $`k\ge4`$,

```math
R(3,k+1)-R(3,k)\ge4.
```

This is sharp as a uniform bound on this range, since $`R(3,5)=14`$ and $`R(3,6)=18`$ ([Zhu, Xu and Radziszowski, Table 1](https://arxiv.org/pdf/1507.01133#page=6)). [Erdős and Sós](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=3) asked if the differences tend to infinity. The theorem leaves that limit open.

## Replacing a four-cycle

Suppose $`G`$ contains a four-cycle with shores $`\{A,B\}`$ and $`\{C,D\}`$. It is induced since $`G`$ is triangle-free. Keep the subgraph outside these four vertices unchanged. In place of the cycle put the Wagner graph $`W`$ on $`\mathbb Z/8\mathbb Z`$, joining each vertex to its two cyclic neighbors and its antipode. Use the following table for the neighbors of each outside vertex.

| Old neighbors on the cycle | New neighbors in $`W`$ |
| --- | --- |
| None | None |
| $A$ | $0,6$ |
| $B$ | $1,3$ |
| $A,B$ | $1,3,6$ |
| $C$ | $2,4$ |
| $D$ | $5,7$ |
| $C,D$ | $2,5,7$ |

The left column is exhaustive because the old neighbors form an independent set. Each right-hand entry is independent in $`W`$, and disjoint left-hand entries have disjoint right-hand entries. These facts rule out triangles with one or two outside vertices, respectively. The graph $`W`$ itself has no triangle, as the three neighbors of each vertex are independent.

Give vertices 0 through 7 their old labels in cyclic order.

| Vertex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Label | A | B | C | B | C | D | A | D |

Only vertices 0 and 4 can miss outside neighbors of their label. They miss just the vertices that also saw the other label on the same shore. Omitting these contacts prevents triangles along the cycle. The two exceptions are antipodes, so an independent pair always retains at least one full label.

Let $`I`$ be an independent set in the new graph, and keep every vertex of $`I`$ outside $`W`$. If $`I`$ uses at most one vertex of $`W`$, we have lost at most one. If it uses two, restore the full label just identified. No retained outside vertex can see this label in $`G`$.

For three vertices, the cyclic gaps must be at least two and sum to eight. Gaps $`2,2,4`$ would give an antipodal pair. The remaining possibility is $`2,3,3`$. Thus every independent triple has the form $`\{i,i+2,i+5\}`$ modulo eight. The first four starts give the following choices.

| Start | Triple | Two old vertices to restore |
| --- | --- | --- |
| 0 | $0,2,5$ | $C,D$ |
| 1 | $1,3,6$ | $A,B$ |
| 2 | $2,4,7$ | $C,D$ |
| 3 | $3,5,0$ | $A,B$ |

Adding four to all indices exchanges $`A`$ with $`C`$ and $`B`$ with $`D`$. In each row the triple contains both labels of the indicated shore. Together they see every outside vertex that originally saw either label, since any missing shared contact is retained by the other label. We may therefore restore the two old vertices and again lose only one. Four independent vertices in $`W`$ would have all cyclic gaps two and would contain antipodes. This proves the theorem whenever $`G`$ has a four-cycle.

## When the graph has no four-cycle

Choose a vertex $`v`$ of degree $`d\ge3`$ and delete it. Its neighbors $`u_1,\ldots,u_d`$ are independent and have pairwise disjoint neighborhoods in $`G-v`$. A common neighbor there would close a four-cycle through $`v`$.

Use the [separated-neighborhood construction](https://github.com/lefttosolve2/open-math-agents/blob/62d8b7544649e3f637e1d869b1c4a46bed2f9795/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L54-L88). Replace each $`u_i`$ by two vertices $`L_i,R_i`$, both inheriting all its neighbors in $`G-v`$. Add two more vertices $`L_0,R_0`$ with no old neighbors. Put in every edge $`L_iR_j`$ for $`0\le i,j\le d`$ except the $`d`$ pairs with $`i=j\ge1`$. Leave all other old edges unchanged.

The two parts of new vertices induce a bipartite graph. Each new vertex sees an independent set of old vertices, and adjacent new vertices have disjoint old neighborhoods. Thus the graph is triangle-free. An independent set meeting only one new side projects back into $`G-v`$ by dropping its possible index-zero vertex and using the original labels. One meeting both sides uses just $`L_i,R_i`$ among the new vertices for a single positive $`i`$, and these project to $`u_i`$. In either case at most one vertex is lost.

The net gain in order is $`-1-d+2d+2=d+1`$. This gives the stronger gain $`d+1`$ whenever the chosen vertex lies on no four-cycle. If necessary, discard surplus vertices to get exactly four.

## From the graph operation to the Ramsey gap

Let $`n_k=R(3,k)-1`$, the maximum order of a triangle-free graph with independence number at most $`k-1`$. We prove inductively that $`n_k\ge4(k-2)`$ and $`n_{k+1}\ge n_k+4`$ at each step starting with $`k=4`$. The eight-vertex graph $`W`$ supplies $`n_4\ge8`$.

Suppose $`n_k\ge4(k-2)`$ and take an extremal graph. A triangle-free graph of maximum degree at most two is a disjoint union of paths and cycles of length at least four, with isolated vertices allowed. Taking alternating vertices on each component gives an independent set of size at least two fifths of its order, the worst case being a five-cycle. But

```math
\frac25 n_k\ge \frac85(k-2)>k-1 \qquad (k\ge4).
```

The extremal graph has a vertex of degree at least three. The theorem produces a triangle-free graph on $`n_k+4`$ vertices with independence number at most $`k`$. Hence $`n_{k+1}\ge n_k+4\ge4(k-1)`$, proving both the induction and the gap bound.
