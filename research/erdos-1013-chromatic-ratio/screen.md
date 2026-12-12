# The constraints that suffice and a test on 80 minimum graphs

This note uses the [palette transversals](linear.md) $\tau_r$. It gives a reduction independent of the auxiliary graph. The census answers a question about the construction on one order. It gives no extrapolation to the ratio limit.

## Removing redundant constraints

Write $t=k-r$ and use $N(C)$ for the union of the open neighborhoods of members of $C$. For an optimal $k$-coloring, write $T$ for the union of the $r$ classes with labels in $A$. The constraint to meet is exactly

```math
 W(f,A)=\bigcap_{j=1}^t N(C_j),
```

where $C_1,\ldots,C_t$ are the color classes outside $T$. In minimizing the transversal, **only inclusion-maximal $r$-colorable sets $T$ need to be considered**. Indeed enlarge $T$ to such a set, recolor it using the $r$ labels and restrict the other classes to its complement. The displayed intersection can only shrink. The new coloring uses all $k$ labels by chromaticity. Conversely each such $T$ with any proper $t$-coloring of its complement gives an original constraint.

The maximal sets can be generated without listing the base graph's optimal colorings. Start with all maximal independent sets. To pass from $j$ to $j+1$, take all unions of a current set and a maximal independent set, retaining the inclusion-maximal unions. Each union is $(j+1)$-colorable, since the intersection can be assigned to the first set. Every $(j+1)$-colorable set is contained in one such union by extending its first $j$ classes together and its remaining class separately. This proves the recurrence.

## An obstruction at each vertex

Suppose $G$ is vertex-critical, as holds at minimum order. For any $v$, every test set $S$ meeting all the constraints satisfies

```math
 |S\cap N(v)|\ge k-r,\qquad
 \sum_{x\in S}\deg(x)\ge n(k-r).
```

In fact $S\cap N(v)$ must see at least $k-r$ labels in **every** $(k-1)$-coloring of $G-v$. Give $v$ a private label. If at most $k-r-1$ other labels occur on that intersection, take $A$ to be $r$ of the remaining nonprivate labels. Every member of $W(f,A)$ sees $v$ and has its own label in $A$. None is selected, a contradiction. Sum over $v$ for the second bound.

When $r=k-1$, the necessary condition is exact. A total dominating set meets the neighborhood of every nonempty color class. Hence $\tau_{k-1}$ is the total domination number. More generally, if $\Delta$ is maximum degree, any test with $q\ge r$ shadows per selected vertex pays at least $nr(k-r)/\Delta$ for the shadows alone. A sublinear cost requires $r(k-r)=o(\Delta)$.

## Census

The [House of Graphs data](https://houseofgraphs.org/TrianglefreeKChrom) list the 80 triangle-free five-chromatic graphs of order 22. The minimum order and completeness are inputs from [Jensen and Royle](https://doi.org/10.1002/jgt.3190190111) and [Goedgebeur](https://doi.org/10.1002/jgt.22467). We reuse the same file pinned for [the seven-color deletion problem](https://github.com/1337isnot1337/solved-conjectures/blob/fb3a1da5287fa28cd59be5264283f2a1a3753642/research/erdos-1011/SEVEN.md). That calculation asks whether all optimal colorings have an independent rainbow set. Here the constraints quantify over colorings and palettes, and the sought transversal is unrestricted.

| Palette size | Maximal sets across 80 graphs | Complement colorings up to permutation | Transversal size and number of graphs |
| --- | --- | --- | --- |
| 2 | 78,209 | 9,163,822 | 14 on 3, 15 on 63, 16 on 14 |
| 3 | 34,603 | 105,166 | 8 on 25, 9 on 55 |
| 4 | 1,760 | 1,760 | 5 on all 80 |

In particular, none of these graphs improves on the order $2\cdot22+1=45$ of the ordinary Mycielskian by the uniform test model in [the linear-cost note](linear.md). For $r=2,3,4$ respectively, the extra cost is at least $2\cdot14+h(2)$, $3\cdot8+h(3)$ and $4\cdot5+h(4)$, using $h(2)=2$, $h(3)=5$ and $h(4)=11$ [as in the small orders](https://houseofgraphs.org/TrianglefreeKChrom). For $r=1$ every vertex is needed. This does not rule out irregular attachments or other lifts.

## Replay

From the repository root run the following commands. The first check pins the order of the graph6 data.

```sh
set -eu
tmp=$(mktemp -d)
curl -fsSL https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6 -o "$tmp/tf22.g6"
echo "ec4358eaeb681842b09e73a8c7ea8bdc9779ab08852661d2975af767727419ab  $tmp/tf22.g6" | sha256sum -c -
g++ -std=c++20 -O3 -Wall -Wextra -pedantic research/erdos-1013-chromatic-ratio/census.cpp -o "$tmp/census"
"$tmp/census" < "$tmp/tf22.g6"
```

The [program](census.cpp) rejects triangles, a four-coloring or the absence of a five-coloring. It takes the maximal unions above by marking complements and all their supersets. Only minimal complements are retained. For each complement a recursion assigns the next vertex to each permissible old color or the first unused one. This enumerates each partition once. The program then marks every superset of each constraint. Its final maximization runs over unmarked masks, exactly the vertex sets one can omit while hitting every constraint. The first 80 output rows give the input row number followed by $\tau_2,\tau_3,\tau_4$.

## Source and author checks, 12 December 2026 UTC

* The original [Oxford paper, pp. 98–99, item 6](https://users.renyi.hu/~p_erdos/1971-25.pdf#page=2) writes $g(3,n)$ for the chromatic minimum. The displayed ratio just before the introduction of Ramsey numbers is the target. I checked the scan, [problem 1013](https://www.erdosproblems.com/1013), [discussion](https://www.erdosproblems.com/forum/thread/1013) and [claims](https://www.erdosproblems.com/forum/thread/1013/proof-claims), both catalogues, branches and open and closed GitHub matches. The [earlier screen](PRIOR.md) records the distinction from the inverse problem, sharp constants, small orders, and the edge threshold. The additional [proposed reduction step at Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/172732/files) assumes the relative difference estimate.
* I searched for consecutive chromatic orders, the minimum order of triangle-free graphs, chromatic lifts, shadows, rainbow independent sets, local coloring and Kneser graph colorings. [Aravind et al.](https://arxiv.org/abs/1912.13328) find an independent set with many colors in a given coloring. The present auxiliary graph has a short **fixed list** of independent sets tested against all colorings. The pair construction uses the ordinary disjointness relation. The second construction controls color incidences before choosing any of the graph edges.
* I checked recent arXiv records, the available Semantic Scholar citations of Davies–Illingworth and Hefty et al., DataCite including Valency, the problem report, Hexagon, Palomar, the OpenAI index, MathDiscoveries and aiXiv. I also checked GitHub issues and PRs for Omega, formal-conjectures, the Justin Sun Prize, Open Math Agents and Mathlib, personal repositories, local source snapshots of Principia and Omega, Lee Marshall's releases and indexed paths, and the graph-theory-AI, 10m-u and count-ex-machina catalogues. OpenAlex rate-limited citation queries and the Ulam PDF returned 404. The search is bounded, including index-only checks for some collections. I found no proof of the consecutive limit.
* I checked the census totals above and separately computed all 80 values at $r=2$ by generating maximal bipartite vertex sets directly, without the maximal-independent-set recurrence. They agreed. In the auxiliary proof I checked that the random supports are fixed before conditioning the edge sample and that the incidence estimate covers lists and representatives chosen **after** the supports. The two existential arguments use inequalities, without relying on the finite tests. No independent review or Lean verification is claimed.
