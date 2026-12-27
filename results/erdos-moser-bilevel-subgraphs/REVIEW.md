# Review of the largest guaranteed bilevel subgraph

OpenAI Codex and Cinna Davis · 26 December 2026

The notation and theorem numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/PROOF.md>.

## What the original problem asks

P. Erdős and L. Moser, *On the representation of directed graphs as unions of orderings* (1964), vol. 9, pp. 125–132, <https://real.mtak.hu/189065/>. The last paragraph of p. 132 asks for estimates for a single number of edges guaranteed in an undirected bilevel subgraph of every ordinary graph with a given number of edges, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=8>. Their variable $`e`$ counts edges. We use $`m`$ for this count and $`\mathrm e`$ for the base of natural logarithms. The host order is unrestricted. Theorem 3 treats a separate version with prescribed order.

On p. 127 the two levels of each block have all cross edges in one direction. One level can be empty. The two orderings in Lemma 2 list each vertex once, grouping the levels of each component together, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=3>. In the construction on pp. 129–130 the authors remove edges incident to both levels before selecting the next component, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=6>. Forgetting directions therefore gives vertex-disjoint complete bipartite components. Other host edges may be omitted. Requiring only edge-disjointness would let every edge form its own component. Requiring induced copies would already rule out a two-edge star inside a triangle.

Even in a four-cycle, the largest attainable count is four while the initial interval ends at two. Consequently a lower bound on the maximum packing alone would leave a gap in the literal question. Theorem 1 constructs every count through a common integer threshold in every host. A single host with a bound on all packings then gives the required upper bound for any common exact count. The witnesses for different target counts in one host may be different subgraphs.

## What follows from earlier work

Erdős and Moser announce $`s(m)>c'\sqrt m\log m`$ for an absolute positive constant on p. 132. They omit the argument there. The common-neighbor count in Lemma 3 and the alternating star forests in the proof of Lemma 5 are precedents for Section 3, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=6>. The descending construction allows a vertex on an earlier large side to become a root. Only the edges to that vertex are lost from its earlier block.

### The random graph argument

Chung, Erdős and Spencer, *On the decomposition of graphs into complete bipartite subgraphs*, Studies in Pure Mathematics (1983), 95–101, bound the total number of vertex occurrences in a decomposition or cover. Their lower-bound proof restricts the ratio $`ab/(a+b)`$ simultaneously for all bicliques of part sizes $`a,b`$ in a random graph of density about $`1/\mathrm e`$. See p. 97, <https://fanchung.ucsd.edu/mypaps/fanpap/fc29decomposition.pdf#page=3>, and the manuscript, <https://www.renyi.hu/~p_erdos/1983-20.pdf#page=4>. For a vertex-disjoint packing, summing the denominators costs at most the number of vertices. This already gives the upper order in the Erdős–Moser question.

Allow any fixed density parameter $`0\lt q\lt1`$. Take $`n=\lceil\sqrt{2m/q}\rceil+1`$, so that $`m/\binom n2\le q`$. A split of $`k=a+b`$ vertices with $`ab>k\log(4n)/\log(1/q)`$ occurs with probability at most $`(4n)^{-k}`$ in the uniform graph with $`m`$ edges. There are at most $`(2n)^k`$ splits for each $`k`$. Some graph therefore satisfies

```math
b(G)\le \frac{n\log(4n)}{\log(1/q)}
=\left(\frac{1}{\sqrt{2q}\log(1/q)}+o(1)\right)\sqrt m\log m.
```

The coefficient is minimized at $`q=\mathrm e^{-2}`$ because $`z\exp(-z/2)`$ is maximal at $`z=2`$ for $`z=\log(1/q)`$. Thus a change of density in the earlier argument gives the sharp upper constant. Decompositions may reuse vertices across blocks, so an upper bound on the cost of a decomposition does not in itself give the matching lower bound for a disjoint packing.

### An upper bound using bipartite hosts

The upper bound $`O(\sqrt m\log m)`$ also follows immediately from two graph estimates of A. R. Block, S. Brânzei, H. K. Maji, H. Mehta, T. Mukherjee and H. H. Nguyen, *P₄-free Partition and Cover Numbers & Applications*, ITC 2021, article 16. On p. 16:13, the proof of Lemma 14 bounds the number of edges in a single union of disjoint bicliques in a balanced bipartite graph without $`K_{t+1,t+1}`$, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=13>. On p. 16:14, the proof of Corollary 7 gives the needed dense graphs with $`t=O(\log N)`$, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=14>.

Here is the deduction with the exact edge count. Take $`N=\lceil2\sqrt m\rceil`$ and edge probability $`1/2`$ between two parts of size $`N`$. By those estimates there is, for large $`m`$, a graph with at least $`(1-o(1))N^2/2>m`$ edges and no $`K_{t+1,t+1}`$ for $`t+1=\lceil2\log_2 N\rceil`$. Delete edges to leave exactly $`m`$. In every remaining biclique the smaller side has size at most $`t`$. The larger sides of a packing are disjoint, so the total edge count is at most $`2Nt=O(\sqrt m\log m)`$. The cited estimates and the 1964 lower bound thus already give the order of growth.

Theorem 1 bounds the product of the part sizes relative to their sum over **all** shapes of bicliques. In Section 2 the factor $`\binom nk`$ for their union, in place of counting ordered lists of vertices, yields the negative $`\log\log n`$ correction. In the lower bound the density estimates for pairs of classes give a matching leading constant and a deficit of the same order.

A related optimization problem appears in V. Acuña, C. E. Ferreira, A. S. Freire and E. Moreno, *Solving the maximum edge biclique packing problem on unbalanced bipartite graphs*, Discrete Applied Mathematics **164** (2014), 2–12, <https://www.sciencedirect.com/science/article/pii/S0166218X11003556>. With disjointness on the full vertex set and a sufficiently large component budget, their objective on bipartite inputs equals $`b(G)`$. The extremum here ranges over all simple graphs with a prescribed edge count. Theorem 4 guarantees an attainable range and does not compute $`b(G)`$.

## Checks on the proof

### The two roles of a vertex

A final large-side vertex of label $`i`$ in Section 3 was unused at the end of stage $`i+1`$. A final large-side vertex with larger label may already have been used at that time. It was eligible to become a root because roots never return to large sides. This is why the common-neighbor bound applies to different labels. For equal labels or overlapping subsets, a selected vertex cannot be common to all the selected neighborhoods in a loopless graph. Empty remnants contribute zero and their roots stay marked.

The reserve uses at most $`TL+1`$ vertices and costs at most $`2n(TL+1)`$ ordered adjacent pairs. Once isolates are removed, either the star forest suffices or $`n\le10Xh`$ and the maximum degree is at least $`X/(5h)`$. This exceeds all the polylogarithmic reserve sizes used here. The estimates retain the original edge parameter after setting vertices aside.

### The deficit estimate

Section 5 keeps the original classes when moving roots to stars. For each star, using all available neighbors leaves the center with no neighbors in the final pool. If $`s`$ leaves move altogether, the net gain is at least $`s/2`$. Thus at most $`2(P-B)`$ vertices leave the pool. Edges from roots to these vertices must still be counted. They give the term $`4|R|(P-B)`$ in the ordered count. When a new star is larger than the reserve, it can still be taken edge by edge after the old bicliques.

In (6), $`i/j`$ saves at least $`(j-i)/(3h)`$ from one. The bound retains half this saving. For the small indices, the ratio to $`\alpha i j/D^2`$ is eventually below $`1/4`$ even before subtracting the low-index allowance. The additive errors over the retained rectangles total $`O(n^2h^6/X)`$ because their areas sum to at most $`n^2`$.

A pointwise estimate $`\ell_i\le5\log h`$ in (6) would lose the precision sought in Section 5. After averaging, the cost of $`\ell_i`$ is bounded by an arbitrarily small fixed multiple of the mean distance between the two indices, plus a constant. This uses the convergent sum of $`\exp(-\lambda |z|)`$ over all integers. If $`q>0`$, the ratio of the low-index root cost to the saving in (7) is at most

```math
\frac{8|R|D^2}{\alpha rB_0}=O(1/r).
```

For $`q=0`$ that cost vanishes. Thus the ordered count has an error of order $`X^2/h`$, which becomes $`O(X)`$ after solving for the packing size. The argument does not give a second-term coefficient or a finite exact formula.

### Stability, density and construction

The top diagonal in Section 6 uses the trivial density bound one. Its normalized value tends to $`1/4`$, strictly below $`4/\mathrm e^2`$, so it cannot carry a positive fraction of the limiting weight. Choosing the largest index in the retained core gives one stage at which the whole core was unused. That single stage controls all subrectangles. The lower bound for any rectangle follows by subtracting the other three from the known total, even for overlapping row and column sets.

In Theorem 3 the probability of adjacency for two independent uniform vertices is $`2m/n^2`$, including the possibility that they coincide. At $`p=\mathrm e^{-2}`$ both formulas give $`F(p)=1/2`$. On the upper-bound side this is precisely where the number of vertices used by the random graph reaches $`n`$ to first order. The theorem assumes a fixed limiting density strictly between zero and one.

The algorithm chooses both sets of vertices before updating the classes. A label-$`i`$ vertex costs exactly $`i`$ old edges when moved, even if other vertices leave the same block, since those edges have different large-side endpoints. The gain is $`L-(i+1)j`$. A failed mean test supplies (2) for large classes. It need not exclude exceptional subsets with many common neighbors. This explains why Section 6 uses the descending construction. No polynomial-time construction of the upper examples is asserted.

## Scope of review

Separate OpenAI Codex readings checked the original question, the leading and exact-count arguments, stability, the density formula, the deficit calculation and the polynomial-time guarantee. These are mathematical checks of the underlying arguments. No external referee report is claimed. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/FORMALIZATION.md) covers Theorems 1 to 3 and the update counts and packing guarantees in Theorem 4. It proves existence for the final choice of size. The running-time argument remains written.

The literature checks included citations of the original paper and searches under bilevel graphs, vertex-disjoint bicliques, maximum edge biclique packing, bipartite cluster graphs and biclique partitions. We found no earlier derivation of the matching sharp lower constant for disjoint packings in the sources checked. Citation coverage was incomplete, and we make no claim to priority for the order of growth or the random graph method.
