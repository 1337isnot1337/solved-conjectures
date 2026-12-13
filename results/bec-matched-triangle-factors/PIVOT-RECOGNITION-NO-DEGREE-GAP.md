# Bollobás–Eldridge–Catlin: near-clique pieces without a degree-gap assumption

**Status:** Proved a graph-structure reduction toward exact BEC. This note does **not** yet prove packing for the full structural class it recognizes. Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

Fix $`C\ge0`$ and $`0<\varepsilon<1/4`$. Let a graph have degree cap A−1 and at most CA missing unordered pairs inside each open neighborhood. There is no minimum-degree assumption and no gap between allowed degrees. For all sufficiently large A, the graph has a partition with the following properties:

- Each part, except possibly one low-degree remainder, has order between $`c_\varepsilon A`$ and $`A+B_{C,\varepsilon}`$ for fixed positive constants $`c_\varepsilon,B_{C,\varepsilon}`$.
- Every vertex has at most $`\varepsilon A`$ exterior neighbors.
- The exceptional remainder can be taken to consist of vertices whose degree within the final leftover graph is at most $`\varepsilon A/4`$.

Unlike [strict cap-sized recognition](NEAR-CLIQUE-RECOGNITION.md), this construction permits pieces a bounded amount above A and pieces whose order is a constant fraction below A. Those permitted size discrepancies are why it is currently a reduction and not an application of the simple-grid packing theorem.

## Extract a block at the largest remaining degree

Set $`\mu=\lambda=\varepsilon/4`$. Work inside the current residual graph. Neighborhood missing-pair bounds survive taking induced subgraphs. While its maximum degree d is at least $`\mu A`$, choose a vertex u of residual degree d. Define the core S to be u and the neighbors v with $`|N[u]\setminus N[v]|\le d/10`$, with neighborhoods in the residual graph.

The sum of $`|N[u]\setminus N[v]|`$ over residual neighbors v is at most 2CA. Thus at most $`20CA/d=O_{C,\mu}(1)`$ neighbors are omitted. In particular $`|S|=d+1-O_{C,\mu}(1)`$. Every vertex of S has at least $`d-d/10-O_{C,\mu}(1)`$ neighbors in S. Also S is a subset of $`N[u]`$ and has at most CA internal missing pairs. Its boundary in the residual graph is bounded by

~~~math
e(S,V_{\rm rem}\setminus S)
\le |S|(d+1-|S|)+2CA=O_{C,\mu}(A).
~~~

Add to S every residual vertex outside S with at least $`\lambda d`$ neighbors in S. Call the resulting block G₀. The number of added vertices is O(1), because their incident edges into S come out of this boundary and $`d\ge\mu A`$. Every vertex v in G₀ has at least $`\lambda d`$ neighbors in S for large A.

For v in G₀ let Y be its neighbors left outside G₀ in this residual graph. Between $`N(v)\cap S`$ and Y there are at most $`e(S,V_{\rm rem}\setminus S)`$ present edges and at most CA missing edges; all such pairs lie in v's open neighborhood. Hence

~~~math
\lambda d\,|Y|\le CA+e(S,V_{\rm rem}\setminus S)=O_{C,\mu}(A).
~~~

So each extracted vertex has only a bounded number b of neighbors in **all later vertices together**. On the other hand a vertex left behind has fewer than $`\lambda d`$ neighbors in the core and at most the bounded number of added vertices. Its neighbors in this one removed block thus number at most $`\lambda A+O(1)`$. Remove G₀ and repeat. Each block has order at least $`\mu A/2`$ and at most A+O(1).

## Count exterior neighbors in all earlier blocks at once

Fix a vertex v when it is extracted, or when it remains in the terminal residual graph. Suppose it has h neighbors in earlier blocks, with counts $`h_i`$ per block. The bound just proved gives $`\max h_i\le\lambda A+c`$ for a fixed c. Cross-block pairs among these h neighbors number at least

~~~math
\frac12\bigl(h^2-\sum_i h_i^2\bigr)\ge \frac12 h(h-\lambda A-c).
~~~

Present cross-block edges among them number at most bh: count each from its earlier endpoint, whose total number of later neighbors is at most b. As every other such pair is missing in v's open neighborhood, one has

~~~math
\frac12 h(h-\lambda A-c)-bh\le CA .
~~~

For $`h\ge\lambda A`$ this gives $`h\le\lambda A+c+2b+2C/\lambda`$; for smaller h the desired order bound is immediate. So the number of neighbors in **all** earlier blocks is at most $`\lambda A+O(1)`$, without a factor for the number of extraction steps. An extracted vertex's later neighbors add only b.

When the algorithm stops, group leftover vertices into parts of size A and, if necessary, one remainder. A leftover vertex has at most $`\mu A`$ neighbors in the leftover graph and at most $`\lambda A+O(1)`$ earlier. Since $`\lambda+\mu=\varepsilon/2`$, all exterior bounds hold for sufficiently large A. The extracted parts and full leftover parts have the advertised lower size bound, while the one remainder can be arbitrarily small. This proves the structure assertion.

The remaining packing difficulty is to handle substantial variation below the cap **together with** bounded oversize, without imposing the orientation capacity and swap margins as separate hypotheses. The reduction shows where that difficulty sits; it does not dispose of it.

**Attribution.** This uses a separate maximum-degree pivot and missing-pair count, related in purpose to [Harris–Schneider–Su's almost-clique decomposition](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf). Original graph packing conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. [Kim–Liu](https://arxiv.org/abs/2612.10346) prove the unrestricted asymptotic threshold. A targeted primary-source check did not establish priority or verify unrestricted exact BEC.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/386cfddaeca99118f422a3c7148b2c10a9a74fb5/research/bec-near-clique-pivot-no-degree-gap.md). [Audit](AUDIT.md#pivot-extraction-and-moderate-degrees).
