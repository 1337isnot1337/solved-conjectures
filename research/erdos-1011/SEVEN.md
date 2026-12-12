# The seven-color linear coefficient is 23

**Partial result for [Erdős #1011](https://www.erdosproblems.com/1011).** With the [general notation and bounds](PROOF.md), we have $g(7)=23$. In particular, for an integer $C_7$ with $-276\le C_7\le408$,

```math
f_7(n)=\left\lfloor\frac{(n-23)^2}{4}\right\rfloor+C_7+1
\qquad(n\ge 23+2^{24}).
```

The [order-23 computation](DELETIONS.md) improves the upper bound to $276$ and the sufficient order to $12675$. The [general support argument](SUPPORT.md#5-seven-colors) gives $385$ and $197783$ without the order-23 census. The [43-vertex base](SMALL-LIFT.md) improves the lower bound to $-191$. The value of $C_7$ and the sharp cutoff remain undetermined.

## Proof

The minimum order of a triangle-free five-chromatic graph is 22 by Jensen and Royle. Goedgebeur established that there are exactly 80 such graphs on 22 vertices up to isomorphism. We use these published computer-assisted results and the corresponding [House of Graphs census](https://houseofgraphs.org/TrianglefreeKChrom). See [Goedgebeur's paper](https://arxiv.org/pdf/1707.07581) and its [journal version](https://doi.org/10.1002/jgt.22467).

Suppose deleting 22 vertices from a triangle-free graph requiring seven colors leaves independent parts $P,Q$. The deleted graph needs at least five colors and hence exactly five, since removing one vertex leaves a graph colorable with at most four. It therefore belongs to the census.

The [certificates](seven-colors.txt) exhibit a proper five-coloring of each census graph such that every independent set misses a color. Each vertex of $P$ has an independent neighborhood in the deleted graph. Give it a missing color and give every vertex of $Q$ color six. This contradiction rules out deletion of 22 vertices. Section 1 of the [general proof](PROOF.md) now gives $g(7)=23$.

One of the census graphs has 72 edges. The twice-iterated Mycielski construction in Section 1 gives a correction of at least

```math
9\cdot72-2\cdot22^2+2\cdot22=-276.
```

A deletion of 23 vertices leaving a bipartite graph in this class is minimum. Its independence number is at most 12, since the complement within the deletion of any independent set must still need four colors and thus have at least 11 vertices by Chvátal's theorem. Section 3 gives a correction of at most $23^2-11^2=408$. Applying Section 4 proves the formula.

## Reproduction

From the repository root, with Python 3.10 or later, run

```sh
set -e
corpus=$(mktemp)
trap 'rm -f "$corpus"' EXIT
curl -fsSL https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6 -o "$corpus"
python3 research/erdos-1011/seven.py "$corpus"
```

The [verifier](seven.py) pins the graph6 data by SHA-256. Each certificate row corresponds to the same row of the data and gives five decimal masks, with bit zero representing vertex zero. The verifier checks that each row partitions all 22 vertices into five nonempty independent sets, then checks that every choice of one vertex from each set spans an edge. This excludes every independent set meeting all colors. All 80 certificates passed, and the maximum edge count was 72. The check uses the published classification and does not rerun its generation. No Lean verification is claimed.

A separate check decoded the census with NetworkX and enumerated maximal cliques of each complement. Each missed at least one of the five colors. This checks the certificates independently of the transversal loop, subject to the same census dependency.

## A criterion at arbitrary chromatic number

Here is the general reduction behind the test, recorded as a research argument. Let $k\ge 2$ and let $H$ be a minimum-order triangle-free $k$-chromatic graph. Set $h=h(k)$. A rainbow set has pairwise distinct colors.

There exists a triangle-free graph requiring $k+2$ colors with $H$ as the subgraph induced by a bipartizing deletion **if and only if** every proper $k$-coloring of $H$ contains an independent rainbow $k$-set. Consequently $g(k+2)=h$ precisely when some such $H$ satisfies the rainbow condition. Otherwise $g(k+2)=h+1$ by [Section 1](PROOF.md). This leaves open which alternative occurs in general.

If the condition fails, color the first independent part by missing colors and the second by a fresh color, as above. Conversely, add independent parts $P,Q$ to $H$. For each independent set $A$ in $H$, including the empty set, give each part one vertex labeled $A$, adjacent in $H$ exactly to $A$. Join opposite vertices just when their labels are disjoint. These rules exclude triangles.

Suppose this graph has a proper coloring from $k+1$ colors. The vertex of $Q$ labeled by the empty set sees all of $P$, so some color $c$ is absent from $P$. Recolor each vertex $x$ of $H$ originally colored $c$ with the color of the vertex of $P$ labeled by its neighborhood in $H$. That neighborhood is independent. This change is proper since the changed vertices are independent and the replacement color avoids their neighbors. The new coloring on $H$ uses the other $k$ colors.

Take an independent rainbow $k$-set $S$ for the new coloring. If no vertex of $S$ changed, the vertex of $P$ labeled $S$ must have color $c$, which is impossible. Otherwise, in the original coloring the vertex of $Q$ labeled $S$ sees color $c$ on $S$, every unchanged color there, and every replacement color on the corresponding vertices of $P$. Indeed the neighborhood of each changed vertex of $S$ is disjoint from $S$. This exhausts the palette, a contradiction. Finally any deletion of size $h$ witnessing $g(k+2)=h$ induces a graph of chromatic number exactly $k$ by minimality of $h$, so the criterion applies.
