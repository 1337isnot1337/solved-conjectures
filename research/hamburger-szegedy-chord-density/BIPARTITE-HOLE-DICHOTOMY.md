# Chord-rich cycles or bipartite holes

For the [Hamburger–Szegedy conjecture](https://www.erdosproblems.com/642), every witness-free bipartite graph has a large pair of mutually anticomplete sets on opposite shores. The following constructive statement preserves asymmetry and also applies to other chord ratios.

## Statement

Fix integers $`a,b\ge1`$ and rational $`\rho>0`$. Let $`G=(L,R;E)`$ be simple and bipartite. Put
```math
T=a+b+\lceil 2\rho\min(a,b)\rceil,\qquad
M_*=T+2(a+b)-3.
```
In polynomial time one can find a cycle of chord fraction at least $`\rho`$ or an anticomplete pair $`X\subseteq L,\ Y\subseteq R`$ of sizes $`a,b`$ provided either:

- $`G`$ has a matching of size at least $`M_*`$; or
- its shores have sizes at least $`M_*+a-1`$ and $`M_*+b-1`$ respectively.

In particular, for $`a=b=k`$ and $`\rho=1`$ the balanced thresholds per shore are $`8k-3`$ with a perfect matching, and $`9k-4`$ in general.

## From matching to either a long cycle or a hole

Use a maximum matching of size $`M`$. If $`M<M_*`$ under the shore-size requirement, the unmatched vertices on the two shores have no edges between them and number at least $`a,b`$. Otherwise index matched pairs as $`(L_i,R_i)`$ and let each nonmatching edge $`L_iR_j`$ give an arc $`i\to j`$. We use the standard [matching–digraph correspondence](https://doi.org/10.1137/110837188) and a [directed DFS](https://arxiv.org/abs/1009.3721).

Stop DFS at the instant the $`a`$th vertex is finished. The finished set sends no arc to the unvisited set. If at least $`b`$ vertices remain unvisited, the finished left endpoints and any $`b`$ unvisited right endpoints give a hole. No matching edge is a problem because the index sets are disjoint. Otherwise the DFS stack is a directed path with at least $`M-a-b+1`$ vertices. Its last $`a`$ vertices and first $`b`$ vertices are disjoint by the lower bound on $`M`$. If there is no arc from the last set to the first, they give another hole in the same way. An arc closes a directed cycle of length at least
```math
(M-a-b+1)-a-b+2=M-2(a+b)+3\ge T.
```
Using each matching edge $`L_iR_i`$ and each directed-cycle edge $`L_iR_j`$ gives a simple alternating cycle of length $`2t`$ in $`G`$, with $`t\ge T`$.

## A compact hole inside a sparse-chord cycle

If the alternating cycle has at least $`2\rho t`$ chords, it already meets the target. Otherwise let $`c=\min(a,b)`$ and use the shore on which the requested hole has size $`c`$. Take a cyclic interval of $`c`$ successive vertices of that shore in the cycle order. Since $`c<t`$, it touches exactly $`c+1`$ distinct neighbors along rim edges. Under a uniformly random start each vertex lies in the interval with probability $`c/t`$. Each chord has exactly one endpoint on this shore, so the expected number of chord incidences at the interval is less than $`2\rho c`$. Some interval therefore has at most $`\lceil2\rho c\rceil-1`$ such incidences. Its total number of neighbors on the opposite shore *within the cycle support* is at most
```math
c+1+\lceil2\rho c\rceil-1=c+\lceil2\rho c\rceil.
```
At least the requested number of opposite-shore vertices remain unused by that neighborhood, by $`t\ge T`$. They give the hole. The smaller-shore interval is contiguous in that shore's induced cyclic order, not necessarily a set of consecutive vertices in the ordinary cycle. A sliding sum of incident chord counts finds such an interval. Including matching and DFS, all steps are polynomial.

The balanced dichotomy came from the project's background research, using a uniformly random subset and a convex hypergeometric estimate; the interval argument above gives the same balanced thresholds, a compact hole on the cycle branch, and the asymmetric and variable-ratio form. General bipartite-hole criteria for Hamiltonicity, such as [McDiarmid–Yolov](https://arxiv.org/abs/1604.00888), use different hypotheses.

## The missing separator implication

A hole forbids edges in one rectangle but says nothing directly about the complementary rectangle. To make this explicit, in a balanced $`d`$-regular graph with shores of order $`m`$, an anticomplete $`k`$-by-$`k`$ hole $`(X,Y)`$ yields a partition $`(X\cup(R\setminus Y),\ (L\setminus X)\cup Y)`$ into two parts of size $`m`$. Each part spans exactly $`dk`$ edges, and exactly $`d(m-2k)`$ edges run between them. For $`k\approx m/8`$ this is still about three quarters of all edges. The [girth-scale fragmentation criterion](GIRTH-SCALE-FRAGMENTATION.md) needs a much cheaper cut, so even regularity does not turn one such hole into the required fragmentation. The full conjecture remains open.
