# Best split scores for a fixed root

Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155), at order 15. Fix **any** one-factorization of $K_{16}$ and **any** root $z$. Among the 5,005 choices of six ordinary vertices $S$, at least **108** admit a legal split of score at most **48**, and at least **904** admit one of score at most **49**. These counts are nested.

The [order-15 reduction](README.md) prescribes the added vertex as root. I use [Boruszewski's endgame score and discard rules](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) and the [rooted profile argument](rooted-starts.md). A score of at most 39 guarantees completion. The bounds here leave a gap even with the [additional score-40 criteria](https://github.com/NOELOO6/wild-number/blob/main/cases/k15/endgame/parity40.md). Higher scores need not mean failure.

## Ten cuts on six points

Discard a seven-set if any color has three edges inside it. Call a color with two internal edges a double. Write $h$ for the number of doubles meeting the root and $d$ for the number of other doubles. Each root double forbids the unordered split of $S$ having its three ordinary endpoints as a part. All other splits into triples are legal.

For each nonroot double draw an edge on the two points of $S$ it **misses**, retaining multiplicity. The four endpoints of the double meet each triple twice exactly when the missed pair crosses the cut. Hence the split score is $36+h+3j$ where $j$ counts crossing edges in this multigraph. In particular, for $1\le h\le3$ a score at most 39 requires and suffices that a legal cut be a union of components on each side.

Here is the **maximum over starts of the minimum legal score**, separately for every feasible pair $(h,d)$. The maximum concerns a single start, so it makes no assertion about the simultaneous worst case over a whole factorization.

| $d$ | $h=0$ | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | – | – | – | – | – | – | 42 |
| 1 | – | – | – | – | – | 44 | 45 |
| 2 | – | – | – | – | 46 | 47 | 48 |
| 3 | – | – | – | 45 | 46 | 47 | 51 |
| 4 | – | – | 44 | 48 | 49 | 50 | 54 |
| 5 | – | 46 | 47 | 48 | 49 | 53 | – |
| 6 | 45 | 46 | 47 | 51 | – | – | – |
| 7 | 45 | 46 | – | – | – | – | – |

There are at most six root doubles, $h+d\ge6$ by the 21 edges and 15 colors, and $h+2d\le15$ by the ordinary edges. The [checker](start_cuts.py) enumerates multisets of $d$ missed pairs. Each pair occurs at most three times because its complementary four-set has just three perfect matchings.

To attain minimum crossing count at least $t$, all cuts with fewer crossings must be forbidden. Thus $t$ is at most entry $h+1$ of the sorted list of ten crossing counts, counting from one. For each candidate improving the current best, the checker tries each pairing on each complementary four-set, with no edge used twice. Then it tries root doubles, each using a fresh root edge and a remaining ordinary edge disjoint from it. It covers the required cuts first in fixed order, which is possible by reordering any feasible set of root doubles. Any remaining doubles are unrestricted apart from the matching and edge constraints. Give each unused edge a fresh color. The checker also rescores a witness per entry directly from double endpoints.

Every such partial coloring extends to the full graph. With $r$ vertices still to add, join each old vertex to its missing colors in a bipartite graph. Each old vertex has degree $r$ and every color has degree at most $r$, initially because seven vertices are present and nine remain. By the bipartite edge-coloring theorem a single class of an $r$-edge-coloring is a matching covering all vertices of degree $r$ on both sides. Use it to color the edges to the next vertex. A color of degree $r$ drops to $r-1$. Every smaller degree was at most $r-2$ by parity with the number of old vertices, so it can rise by one. This proves the invariant through the last vertex.

## Counting starts across a factorization

Use the seven classes $A_0,A_1,A_2,A_3,B_0,B_1,B_2$ in that order from [the rooted lemma](rooted-starts.md). The subscript counts ordinary internal edges and $B$ means that the root edge is present. For a limit $L$ mark a profile if $A_3=B_2=0$ and the entry at $h=B_1,d=A_2$ is at most $L$. Every marked profile guarantees a legal split within the limit.

For each limit the checker supplies an integer price on **unordered pairs of classes**, including equal classes. The prices in `PRICES` were found by linear programming. The proof uses just two integer checks.

1. Over all 304 final profiles enumerated by [the existing transition routine](start.py), sum the prices over all 105 unordered color pairs. This sum is at most $D$ for a marked profile and at most zero otherwise.
2. For every fixed pair of colors sum its price over all 5,005 choices of $S$. This is at least $P$. Indeed the pair forms alternating even cycles of lengths at least four. Record the root cycle length first and sort the rest. The eleven possibilities determine the pair up to relabeling fixing the root and exchange of colors. The checker visits every six-set in each representative.

Summing in the two orders gives at least $\lceil105P/D\rceil$ marked sets.

| Limit $L$ | Scale $D$ | Minimum sum $P$ | Guaranteed six-sets |
| --- | ---: | ---: | ---: |
| 48 | 915390 | 940800 | 108 |
| 49 | 9870 | 84910 | 904 |

Run `python3 research/wild-number-complete-graphs/start_cuts.py` at the repository root with Python 3.10 or later. This is a finite computation with a written proof, without Lean verification. The unrestricted order-15 case remains open here.
