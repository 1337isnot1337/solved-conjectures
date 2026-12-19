# Bollobás–Eldridge–Catlin: exact packing below half-cap neighborhood defect

**Status:** Proved exact BEC for two graphs with the stated local defect bound, without a minimum degree, degree gap, moderate-degree fraction, cap-ratio assumption, or supplied partition. The unrestricted conjecture remains open. Direct written self-audit only; no independent review, Lean or priority claim.

Fix $`0\le \rho<1/2`$. In a graph with maximum degree at most $`A-1`$, suppose the open neighborhood of each vertex contains at most $`\rho A`$ missing unordered pairs. For sufficiently large $`A`$, there is a partition into pieces of order at most $`A`$ with the weighted exterior bounds below. If two $`n`$-vertex graphs satisfy this hypothesis at cap parameters $`A,B`$ sufficiently large and $`AB\le n+1`$, then they pack.

## Exact cap bound for pivot extraction

Run the [maximum-degree pivot extraction](PIVOT-RECOGNITION-NO-DEGREE-GAP.md) with stopping parameter $`\mu`$ and satellite threshold $`\lambda d`$, where $`0<\lambda\ll\mu\ll1`$ are fixed and $`d`$ is the current residual maximum degree. Its proof allows these parameters independently. A block $`P`$ is the dense core $`S`$ and $`O(1)`$ satellites. The core has at most $`\rho A`$ missing pairs and every member of $`P`$ has at least $`\lambda d`$ neighbors in $`S`$. Since $`d\ge\mu A`$, every member of $`P`$ has $`\Omega(A)`$ neighbors in $`P`$. The block has $`O(A)`$ missing pairs in total: count pairs in $`S`$ and then all pairs having a satellite endpoint. All constants in this argument depend only on the fixed parameters.

Suppose $`|P|=A+t>A`$. Call a vertex typical if it has at most $`\sqrt A`$ nonneighbors among the other members of $`P`$. The $`O(A)`$ total missing-pair bound implies that the number of atypical vertices is $`O(\sqrt A)`$. Every atypical $`y`$ has a typical neighbor $`v`$ in $`P`$, since the internal degree of $`y`$ is $`\Omega(A)`$. The pairs joining $`y`$ to its nonneighbors in $`N(v)\cap P`$ are missing pairs in the open neighborhood of $`v`$. There are at most $`\rho A`$ of these, and at most $`1+\sqrt A`$ vertices of $`P`$ are outside $`N(v)`$. Therefore $`y`$ has at most $`\rho A+1+\sqrt A`$ nonneighbors in $`P`$ (excluding itself).

Let $`U`$ be the number of missing pairs joining two typical vertices and $`V`$ the number joining one typical and one atypical vertex. Ignore missing pairs having two atypical endpoints. Each of the $`U`$ pairs has at least $`A-O(\sqrt A)`$ common neighbors in $`P`$: remove the two endpoints and the union of their nonneighbors. Each of the $`V`$ pairs has at least $`(1-\rho)A-O(\sqrt A)`$ common neighbors in $`P`$ by the same count and the atypical endpoint bound. Charge a pair to its common neighbors. The number of charges is at least

~~~math
A(U+V/2)-O(\sqrt A)(U+V)
~~~

because $`\rho<1/2`$. The maximum-degree cap requires each typical vertex to have at least $`t`$ internal nonneighbors, so

~~~math
2U+V\ \ge\ t\bigl(|P|-O(\sqrt A)\bigr)\ \ge\ |P|-O(\sqrt A).
~~~

Together with $`U+V=O(A)`$, the lower bound on charges is $`A|P|/2-O(A^{3/2})`$. But each vertex in $`P`$ receives at most $`\rho A`$ charges by its open neighborhood hypothesis, for an upper bound of $`\rho A|P|`$. At fixed $`\rho<1/2`$ and large $`A`$ this is a contradiction. Thus every extracted block has order at most $`A`$. This argument uses the aggregate missing-pair budget, not a uniform near-completeness assumption on the satellites.

## Packing the recognized pieces

The pivot estimate supplies the following properties unchanged. An extracted piece has order at least $`\mu A/2`$. Each extracted vertex has only $`O(1)`$ neighbors in all later vertices. Every vertex has at most $`\lambda A+O(1)`$ neighbors collectively in earlier extracted pieces. Group the final residual vertices into pieces of size $`A`$ and at most one smaller nonempty terminal piece. Declare the terminal piece special only if its size is below $`A/2`$. The residual degrees are below $`\mu A`$. Apply the same decomposition at cap $`B`$ in the second graph.

Use a simple bipartite incidence grid with the piece orders as row and column degrees. If both special pieces exist, forbid their intersection. For any subset of $`k`$ rows, the unrestricted column capacity is $`\sum_j\min(k,b_j)`$ with column orders $`b_j\le B`$. This sum is $`n`$ for $`k\ge B`$. For $`1\le k<B`$ it is at least $`kn/B\ge kA-k/B>kA-1`$ and hence at least $`kA`$ by integrality. A missing cell reduces capacity only if the subset contains the special row and $`k`$ is no greater than the special column size (hence $`k<B`$), and by at most one. The included special row already lowers row demand to at most $`kA-1`$. These are all the cuts for grid realization.

Pin each special-piece label to its grid position. No position has two pins, and each opposite piece contains at most one pin of either respective graph. Independently permute the free labels in every ordinary piece. Use the [weighted pinned remainder calculation](MODERATE-DEGREE-NEAR-CLIQUES.md), whose random step does not use a part-count surplus. Here its bounds are:
- Exterior free-neighbor weight is $`O(\lambda/\mu+\mu)+o(1)`$ with weight inverse to the neighbor's free pool size. Earlier extracted pieces have order at least $`\mu A/2`$; later neighbors of extracted vertices number only $`O(1)`$; ordinary residual parts have order at least $`A/2`$ and residual degrees below $`\mu A`$. The same applies at cap $`B`$.
- For the unary bans induced by a special-piece pin, a free label has $`O(1)`$ special neighbors if extracted and at most $`\mu A`$ if left over. Dividing by its own pool size gives $`O(\mu)+o(1)`$; an anchored position uses at most one opposite pin, whose exterior free-neighbor weight satisfies the first bound.
- A simple grid rules out internal–internal edge collisions. A mixed internal–exterior collision with an exterior pin is covered by a unary ban. For the remaining mixed and both-exterior events, the weighted pinned remainder calculation bounds the sum per fixed label or grid position using the same exterior weights, at most one opposite pin per piece, and the absence of doubly pinned positions.

Choose $`\mu`$ small and then $`\lambda/\mu`$ small. The canonical injection lopsided local lemma makes every collision avoidable. The bounds apply separately to each cap, so there is no ratio condition.

## Scope and attribution

For odd $`A`$, $`K_{A+1}`$ minus a perfect matching has maximum degree $`A-1`$ and exactly $`(A-1)/2`$ missing pairs in each open neighborhood. Any partition into pieces of size at most $`A`$ splits it, and a vertex in a smallest nonempty part has at least $`(A-1)/2`$ exterior neighbors. This is an obstruction to cap-sized sparse-interface recognition at $`\rho=1/2`$, not a BEC counterexample.

BEC is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. For the structural comparison see [Harris–Schneider–Su](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf); for the probabilistic step see [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). [Kim–Liu](https://arxiv.org/html/2612.10346v1) give the general asymptotic and bounded-smaller-cap exact theorems, and note the earlier [Kun announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) in the large-order setting. The targeted primary-source review did not establish priority or verify a complete unrestricted exact proof.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/708829dd15f6478cdcc39898197a81e92ec20b52/research/bec-half-cap-neighborhood-defect.md). [Audit](AUDIT.md#asymmetric-grids-and-half-cap-recognition).
