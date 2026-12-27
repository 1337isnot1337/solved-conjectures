# Four matching replacements can be necessary in bipartite cubic graphs

A research note on <https://github.com/1337isnot1337/solved-conjectures/issues/297>, 27 December 2026. OpenAI Codex and Cinna Davis. This is a partial result about a proposed proof method. The Berge–Fulkerson conjecture remains open.

Let $`M=(M_1,\ldots,M_6)`$ be an indexed tuple of perfect matchings of a finite cubic graph. Repetitions are allowed. Write $`x_e`$ for the number of these matchings containing $`e`$. Call $`x`$ the coverage vector. The objective is

```math
\Phi(M)=\sum_{e\in E(G)} |x_e-2|.
```

A move replaces some positions by arbitrary perfect matchings of the same graph. Its size is the number of positions changed. The defect graph consists of the edges with coverage different from two and their endpoints.

**Theorem.** For any positive integers $`g,b`$ there is a finite connected simple bipartite cubic graph of girth and cyclic edge-connectivity at least $`g`$ with a six-tuple having all the following properties.

* Its defect graph consists of two disjoint theta graphs. Each has two vertices of degree three joined by three internally disjoint paths.
* Every move of size at most three either preserves the entire coverage vector or increases $`\Phi`$ by at least $`b`$.
* Every nontrivial one-position move increases $`\Phi`$ by at least $`b`$.

Four positions suffice to reach zero from **any** tuple on a bipartite cubic graph. Indeed, keep any two positions and subtract their edges with multiplicity from the doubled graph. The remaining multigraph is bipartite and 4-regular. Hall's theorem supplies a perfect matching, and iteration decomposes it into four. Thus the single-move threshold four is sharp even with the girth and cut conditions. Allowing moves that first rearrange the tuple without changing its coverage gives a different answer, proved below.

Here cyclic edge-connectivity at least $`g`$ means that every cut with cycles on both shores has at least $`g`$ edges.

## Why the distinction matters

In Section 2.3 of Zhou Changzheng and Zhou Ziqing, *Cyclic Matching Constraint Network F* (17 July 2026, <https://doi.org/10.5281/zenodo.21404017>), adjacency allows replacement of one matching. Theorem 3.1 asserts that every positive local minimum has a 2-regular defect graph. The proof at a vertex of type $`(0,3,3)`$ computes a drop of two there. A replacement also changes the other edges in the symmetric difference of the matchings. In our examples the four branch vertices have exactly that type, and the net change is strictly positive for every genuine replacement.

The paper's proposed girth-ten conclusion would itself suffice for Berge–Fulkerson. In a bridgeless cubic graph replace each edge by a fresh copy of a connected bipartite cubic graph of girth at least ten with one edge deleted, joining its two exposed ends to the old endpoints. Such graphs exist by the construction below. The resulting graph is cubic and bridgeless. Every old cycle lifts using paths between exposed ends, and a cycle in the inserted graph through the deleted edge can use the external return path in its place. Cycles using the inserted graph between its two terminals traverse at least nine internal edges. The inserted vertex set is even, so each perfect matching uses both attachment edges or neither. Projecting this choice at each old edge takes any six-matching double cover to one of the original graph. The failure of Theorem 3.1 leaves this existence question undecided.

## A labelled theta graph

Put $`I=\{1,\ldots,6\}`$. Label each edge by the set of positions using it. At any vertex the incident labels must partition $`I`$, with empty parts allowed. Conversely this rule gives six perfect matchings.

Take a finite list of triples $`T_1,\ldots,T_m`$ from $`I`$ containing every triple, with consecutive triples intersecting. Such a list exists. Two disjoint triples can be joined by inserting one triple meeting both. Repetitions at the end make $`L=2m-1`$ as large an odd integer as needed. Require $`L\ge 5`$ and $`2L\ge g`$.

Use three paths $`P,Q,R`$ of $`L`$ edges each from $`u`$ to $`v`$. Number their edges starting at one.

* On the odd edges of $`P`$ put the successive triples $`T_i`$. On each intervening edge put a singleton outside the union of the two adjacent triples. This is possible since they intersect.
* Do the same on $`Q`$ with the complementary triples $`I\setminus T_i`$. Consecutive complements intersect too.
* On $`R`$ put the empty set on odd edges and a fixed four-element set on even edges.

At either branch vertex the two triples and the empty set partition $`I`$. At every internal vertex the two labels are disjoint and use four indices, leaving a prescribed pair for a third edge. All three paths consist entirely of defects. Their contributions to the objective are $`L,L,2L`$, respectively.

## A graph supplying all the required pairs

We need a finite connected vertex-transitive simple bipartite cubic graph $`H`$ of arbitrarily large girth. We also need labels on its edges, all of size two, that partition $`I`$ at each vertex and realize each of the fifteen pairs on a positive fraction of the edges independent of the girth.

Start with a finite bipartite cubic multigraph $`D`$. On each side put one vertex for each partition of $`I`$ into three pairs. Give it an end of each of its three types. Match ends of each type bijectively across the two sides. We may arrange that $`D`$ is connected. Indeed, if two components use a common label, swap the right endpoints of one edge of that label in each component. No edge was a bridge, since a cubic bipartite multigraph splits into three perfect matchings and any two form a union of cycles. The swap joins the components. If distinct components have disjoint label sets, all occurrences of each pair lie in a single component. Disjoint pairs occur together at a vertex, and any two pairs admit a third disjoint from both. Thus there is only one component.

Split the edges of the connected $`D`$ into three perfect matchings. The corresponding permutations $`s_1,s_2,s_3`$ of its vertices exchange endpoints within each matching. Fix a positive integer $`h`$. In the radius-$`h`$ ball of the infinite cubic tree with edges properly colored by $`1,2,3`$, let $`t_i`$ swap the ends of every edge of color $`i`$ and fix the vertices with no such edge in the ball.

Let $`H`$ be the Cayley graph of the finite group generated by $`(s_i,t_i)`$ with edges given by left multiplication by those three involutions. A nonempty word of length at most $`h`$ with no consecutive equal letters moves the root in the tree coordinate. Hence for $`h\ge 2`$ the graph is simple, cubic and of girth greater than $`h`$. It is connected and right translations act transitively. Send a group element to the image of a fixed vertex of $`D`$ under its first coordinate. This maps each star bijectively onto a star of $`D`$ by the three matching indices. It gives a bipartition of $`H`$ and lifts all pair labels. The fibers over vertices of $`D`$ have equal size by transitivity of the permutations on $`D`$. Each base edge therefore has $`|V(H)|/|V(D)|`$ lifts.

We will also use the following elementary bound. Any edge cut of $`H`$ with cycles on both sides has size at least $`h/4`$. Otherwise let $`k\lt h/4`$ be the minimum size and let $`A`$ be a smallest shore attaining it, so $`h\lt |A|\le |V(H)|/2`$. Suppose a translate $`B`$ meets $`A`$ without equaling it. One of $`A\cap B`$ and $`A\setminus B`$ has size greater than $`h/2`$. Its opposite region, respectively the outside of $`A\cup B`$ or $`B\setminus A`$, is at least as large. The two boundary sizes sum to at most $`2k`$, by counting the edges crossing either of the original cuts. Each region contains a cycle, since an induced nonempty forest in a cubic graph has more boundary edges than vertices. Both cuts thus have size at least $`k`$ and hence exactly $`k`$. The region inside $`A`$ contradicts minimality. Consequently the translates of $`A`$ are equal or disjoint. An automorphism sending one vertex of $`A`$ to another preserves $`A`$, so all its vertices have the same positive boundary degree. This gives $`k\ge |A|`$, a contradiction.

## Joining the pieces

Take two copies of the labelled theta graph with opposite bipartitions. Set $`d=8L+b+1`$. In $`H`$ select one edge of the required type for each internal vertex of the first copy, with the endpoints of distinct selected edges at distance greater than $`d`$ from each other. This is possible by taking $`h>20L+2d`$ sufficiently large. The order of $`H`$ grows without bound with $`h`$, and each previous selection excludes only a bounded number of edges in a cubic graph for fixed $`d`$.

Delete each selected edge and join its endpoints to the corresponding internal vertices in the two copies, respecting the bipartition. Give both new edges the deleted pair. This yields a simple bipartite cubic graph $`G`$ with six perfect matchings. The old part remaining from $`H`$ is connected. In fact the deleted edges number $`3(L-1)\lt h/4`$, so if the deletion disconnects it, one component must be a tree. Such a component has more boundary edges than vertices in $`H`$, impossible since the deleted edges form a matching. Thus $`G`$ is connected and bridgeless. The objective is $`8L`$.

In the old part, all distinct exposed endpoints are at distance greater than $`d`$. For endpoints of the same deleted edge this follows from girth. Any cycle leaving the two copies therefore has more than $`d`$ edges outside them, either by girth in $`H`$ or by the distance between two attachments. Each cycle inside a copy has length $`2L`$.

For cyclic edge-connectivity, suppose a cut of size less than $`2L`$ has a cycle on each shore. Restrict the partition to $`H`$ and restore the deleted edges. Its size there is less than $`5L\lt h/4`$. On one side the vertices of $`H`$ thus induce a forest, possibly empty, of fewer than $`5L`$ vertices by the boundary count. After the selected edges are deleted again, each tree there touches at most one attachment, by the distance bound. A cycle on this side must therefore be within a theta graph, using two full paths. Each of their $`2(L-1)`$ internal vertices costs at least one cut edge, either the attachment itself or a boundary edge of its attached tree. These trees are distinct and have unused boundary edges because only one attachment meets each. The third path contributes at least two more cut edges if any of it is absent, and otherwise contributes at least $`L-1`$ by its own attachments. This contradicts the cut size.

## Why a small move cannot help

Let $`z_e=x'_e-x_e`$ be the coverage change. Its sum at each vertex is zero. Outside the theta edges the original coverage is two, so each edge with nonzero change costs at least one. If such a changed edge occurs, the support there either contains an old cycle or includes a path between distinct attachment sites. Indeed a nonempty forest component in the old part can have leaves only at exposed endpoints with changed attachments. An isolated vertex cannot account for a changed attachment. Thus there are more than $`d`$ changed edges outside the two theta graphs.

Even erasing every defect can save only $`8L`$ on the two theta graphs. Hence any move changing an outside coverage increases the objective by more than $`b`$.

If the outside coverage is unchanged, the changes along each of the three paths alternate in sign with constant magnitude by the vertex equations. Let $`J`$ be the set of at most three positions changed. Some triple is disjoint from $`J`$. It occurs on an odd edge of each of $`P,Q`$, so their changes on the odd edges are nonnegative. The odd edges of $`R`$ start empty and likewise can only gain. At the branch vertex the three changes sum to zero. All must therefore vanish. This holds in both copies. For a single replacement, preserving the entire coverage vector means the replacement matching equals the one removed.

## Reaching zero without increasing the objective

For a finite simple bipartite cubic graph of positive order, every tuple admits a sequence of moves to an exact cover such that

* every move that preserves the objective changes at most three positions and preserves all edge multiplicities, and
* every strict improvement changes at most two positions.

To see this, first fix a coverage vector $`x`$. Any two decompositions of it into six perfect matchings are connected by moves on at most three positions that preserve $`x`$. This follows from the degree-three theorem of Yamaguchi, Ogawa and Takemura, *Markov degree of the Birkhoff model*, Theorem 2.1, <https://arxiv.org/pdf/1304.1237#page=2>. Use the square case with one row and column per vertex on the two respective shores. The shores have equal size by regularity. A matching is a permutation matrix, and their sum is the matrix with entries $`x_e`$ and zeros on nonedges. Degree at most three means that in a fixed sum one can replace at most three permutation matrices at a time by the same number with equal sum to connect any two decompositions. Zeros stay zero, so every intermediate matching belongs to the original graph. Positions can also be permuted by transpositions.

Suppose $`\Phi>0`$. Orient edges with $`x_e>2`$ from the left shore to the right, and edges with $`x_e\lt 2`$ the other way. Omit exact edges. The positive weights $`|x_e-2|`$ balance at each vertex since the three coverage numbers there sum to six. Take a simple directed cycle. Define $`z`$ to be minus one on its excess edges, plus one on its deficient edges and zero elsewhere. Adding $`z`$ preserves every vertex sum and reduces the objective by the length of this cycle.

We can arrange for two positions to implement the change. Round the edge values $`x_e/3`$ to integers $`y_e`$ between their floors and ceilings, preserving the sum two at each vertex. For completeness, if any fractional edges remain, each vertex touching one touches at least two since its sum is integral. On an even cycle of fractional edges increase and decrease alternately until some edge first reaches an integer. This preserves the bounds, terminates, and proves the rounding assertion.

Now $`0\le y_e\le x_e`$. On each excess edge $`y_e\ge 1`$, and on each deficient edge $`y_e\le 1`$. Thus $`y`$ and $`y+z`$ are nonnegative integral 2-regular bipartite multigraphs and $`x-y`$ is 4-regular. Split each into perfect matchings by Hall's theorem. Reconfigure the old tuple at fixed coverage to the two matchings of $`y`$ and four of $`x-y`$. Replace just the first two using $`y+z`$. Iterating strict decreases finishes the proof.

Both the rounding on even cycles and the decomposition of regular multigraphs use bipartiteness. The fixed-coverage reconfiguration also uses a theorem about permutations. The argument does not give descent for general bridgeless cubic graphs.

## Finite checks and scope

The accompanying checker is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/berge-fulkerson/check_three_matching_barrier.py>. Run it with Python 3. It uses only the standard library.

One check uses a separate 434-vertex example to test the original one-position assertion. A single theta graph has legs of length five. Six copies of the Harries graph, each opened at one edge, pair its twelve internal vertices. The checker uses the LCF description from SageMath at <https://github.com/sagemath/sage/blob/5311c3a3e7a29a72373067975c6ba44016f3d3bd/src/sage/graphs/generators/smallgraphs.py>. It checks simplicity, cubic degree, connectivity, bipartiteness, girth ten, the six matchings, the two degree-three defects and objective twenty.

For each matching, orient its edges right to left and the others left to right. Give each arc the change in the objective on toggling that edge. A different matching would change a disjoint union of directed alternating cycles. With $`n`$ vertices, replace each cost $`w`$ by $`nw-1`$. The checker finds potentials satisfying every difference inequality for these new costs. Summing the inequalities around any directed cycle shows that its original cost is strictly positive. This certifies all one-position moves without listing all perfect matchings.

Separately, for the three-position construction, the checker builds legs of length 41 and tests all 42 subsets of up to three positions. Keeping the attachment coverages fixed, it checks the possible changes allowed by individual edge capacities and the vertex equations. Only zero survives. The finite checks do not construct the unbounded family, for which the proof above is direct. No independent review or Lean verification is claimed here.
