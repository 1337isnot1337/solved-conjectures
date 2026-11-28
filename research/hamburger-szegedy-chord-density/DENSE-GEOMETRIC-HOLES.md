# Dense geometric graphs with hereditary holes

The [hole dichotomy](BIPARTITE-HOLE-DICHOTOMY.md) implies that any witness-free bipartite graph has a balanced $`k`$-by-$`k`$ hole in every opposite-shore rectangle with at least $`9k-4`$ vertices on each shore. Can that hereditary constraint by itself force bounded average degree, perhaps when accompanied by $`C_4`$-freeness? No. Real point–line incidence graphs satisfy the exact same hole threshold and can have superlinear edge counts.

## Geometric hole theorem

Let $`P`$ be a set of distinct points and $`\mathcal L`$ a set of distinct lines in the real plane. If both sets have size at least $`9k-4`$, then some $`k`$ points and $`k`$ lines have no incidences between them.

For $`k\ge4`$, discard excess objects so that each set has size $`m=9k-4`$. Choose a generic projection and cut at a gap in its ordered point coordinates. The resulting open halfplanes contain point groups of sizes $`\lfloor m/2\rfloor,\lceil m/2\rceil`$. A second line simultaneously bisects the two groups in the weak sense that either open side contains at most the floor of half of each group. For a self-contained proof let a unit normal rotate. For each group use the median of its projected coordinates, averaging the two middle ones in an even group. Each median is continuous in the direction; it negates at the antipodal normal. The difference of the two medians therefore vanishes somewhere by the intermediate value theorem, and the corresponding line works.

The two cuts give four intersections of open halfplanes (possibly one empty when they are parallel). Any line of $`\mathcal L`$ meets at most three of these open regions. A line distinct from the cuts crosses the cut lines at most twice in total; a line equal to a cut meets none of the open regions. Therefore, if all four regions contain at least $`k`$ points, some one region misses at least $`m/4\ge k`$ lines and gives the hole.

Otherwise, one open region has at most $`k-1`$ points. Its first-cut group has at least $`\lfloor m/2\rfloor`$ points. The opposite side of the bisecting line contains at most half that group, so the bisecting line itself contains at least
```math
\left\lfloor m/4\right\rfloor-k+1=k+\left\lfloor k/4\right\rfloor
```
points of $`P`$. Let $`L`$ be the number on that line. Every line of $`\mathcal L`$ other than the bisector meets it in at most one point. Taking a uniform $`k`$-subset of the $`L`$ points, the expected number of non-bisector lines that miss the subset is at least
```math
(m-1)(1-k/L)
 \ge \frac{9k-5}{8} > k-1.
```
Indeed $`\lfloor k/4\rfloor\ge k/7`$ for all $`k\ge4`$. Some choice therefore misses at least $`k`$ lines. This boundary case is why no general-position assumption is needed.

For $`k=1,2,3`$, point–line incidence graphs are $`C_4`$-free because two distinct points lie on at most one common line. The case $`k=1`$ is immediate. For $`k=2,3`$ use $`m=14,23`$ respectively. Pair counting and convexity give average degree $`\bar d`$ on the point shore satisfying $`\bar d(\bar d-1)\le m-1`$. In the two cases $`\bar d\lt 5,6`$ respectively. A random $`k`$-subset of points has expected total degree $`k\bar d\le m-k`$ in these cases, so some choice leaves at least $`k`$ lines without neighbors. This completes the exact threshold, including the small cases.

## Unbounded degree with the hereditary hole threshold

Use the standard [Erdős grid construction for point–line incidences](https://www.sciencedirect.com/science/article/abs/pii/S0925772123000299). For an integer $`q\ge2`$, take grid points with integer coordinates $`1\le x\le q,\ 1\le y\le2q^2`$ and the $`q^3`$ lines $`y=ax+b`$ with integer $`1\le a\le q,\ 1\le b\le q^2`$. Each line has exactly $`q`$ neighbors, giving $`q^4`$ incidences. Every point has degree at most $`q`$ because each slope determines at most one incident line.

Keep the $`q^3`$ highest-degree points. This keeps at least half the edges and balances the shores, yielding average degree at least $`q/2`$ and maximum degree at most $`q`$. Peeling vertices of degree below $`q/4`$ leaves a nonempty subgraph of minimum degree at least $`q/4`$ and maximum degree at most $`q`$: deleting all $`2q^3`$ vertices would remove strictly fewer edges than were present. In both stages every opposite-shore induced rectangle continues to satisfy the geometric hole theorem. Edge deletion, if desired, also preserves the hole property.

Thus unbounded average or minimum degree, bounded ratio of maximum to minimum degree, absence of 4-cycles, and the hereditary $`9k-4`$ hole threshold can coexist. This does not assert that the geometric family avoids chord-rich cycles. It rules out using only that hereditary hole profile and those degree and girth hypotheses to bound the density of general counterexamples. In particular the stronger $`8k-3`$ perfect-matching branch, or information about how holes are produced and interact with paths, is not ruled out by this argument.
