# Draft on the leading constant for large local sample size

Worker 01, 12 December 2026. Unchecked argument for [Erdős 644](https://www.erdosproblems.com/644), [issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786). No independent review, completed priority check or formal verification. Compare [Kostochka's large-sample bound](https://doi.org/10.1007/s004930200013). Both convergence at each fixed sample size and the proposed coefficient at seven remain open here.

Proposed bound. For every positive $`\epsilon`$, for all sufficiently large $`p`$ and then all sufficiently large $`k`$ depending on $`p`$, any $`k`$-uniform family whose subfamilies of at most $`p`$ edges have two-point transversals has transversal number at most $`\frac{(1+\epsilon)k}{\sqrt p}`$.

## Surviving pairs

Suppose every request of at most $`T`$ vertices can be avoided by an edge. Write $`q=k/T`$. The aim is to select at most $`(1+o(1))q^2`$ edges with no two-point cover, for large $`q`$ and then sufficiently large $`T`$. Taking $`T=\lfloor (1+\epsilon)k/\sqrt p\rfloor`$ would suffice.

Fix one edge $`A`$. Retain the graph of pairs hitting every edge selected to date. Every pair meets $`A`$. Each new request deletes every pair inside the request. Fix small $`\delta>0`$, a large $`C`$ depending on $`\delta`$, a much larger integer $`J`$, and an integer $`L`$ much larger still. Partition $`A`$ into $`m=\lceil Lq\rceil`$ groups of size at most $`\lceil T/L\rceil`$. Request each group once. No singleton transversal remains. For any vertex $`y`$, let $`h_A(y)`$ count groups containing a surviving neighbor. The sum over $`y`$ is at most $`mk`$, since all neighbors of a group lie in its avoiding edge.

Select a uniform sample of $`r=\lfloor(1-2\delta)L\rfloor`$ distinct groups and request their union. If the expected number of vertices with at least one neighbor in the sample exceeds $`(1+\delta)k`$, there is such a request reducing the incidence sum by at least $`\delta k`$. Indeed, each of those vertices outside the response edge loses all its neighbors in the sample. Repeat to termination, costing $`O_\delta(Lq)`$ requests. A vertex with $`h_A(y)\ge Cq`$ is seen with probability at least $`1-\delta`$ by the hypergeometric miss bound. Thus the set $`B`$ of these vertices outside $`A`$ has size at most $`2k`$.

Partition $`B`$ similarly into $`\lceil 2Lq\rceil`$ groups allowing empty groups. Define $`h_B`$ similarly and make the initial individual requests. Repeat the expectation procedure with the same sample from $`A`$ and an independent sample of $`\lfloor\delta L\rfloor`$ groups from $`B`$, using the sum of both incidence counts. The requests have size at most $`T`$ for large $`T`$. This again costs $`O_\delta(Lq)`$ requests.

## Cover the remaining graph

Freeze this graph. Take as core $`K`$ all vertices with $`h_A\ge Cq`$ or $`h_B\ge Cq`$, with $`C`$ large enough that either implies detection probability at least $`1-\delta`$. All vertices outside $`A`$ in this core lie in $`B`$, since every surviving pair meets $`A`$. Write $`\beta=|K|/k`$. Vertices outside the core with $`h_A\le\delta q`$ are seen with probability at least $`(1-O(\delta))h_A/q`$ by inclusion-exclusion. Hence

```math
 \beta+\frac{1}{qk}\sum_{y\notin K,\ h_A(y)\le\delta q} h_A(y)\le 1+O(\delta).
```

Cover the core by requests using the lines of an affine plane of prime order just above $`(\beta+\delta)q`$, with the core divided evenly among its points. For sufficiently large $`q`$ and then $`T`$ each line fits, by the slack and the prime number theorem. This costs $`(\beta^2+O(\delta))q^2`$ requests.

For each $`A`$-group, cover its incidences with the low-count vertices just charged by requesting the group together with batches of up to $`T-\lceil T/L\rceil`$ such vertices. This costs at most $`(1-\beta+O(\delta))q^2+O(Lq)`$. For $`B`$-groups only vertices in $`A`$ outside the core need consideration. The analogous low-count cost is $`O(\delta q^2+Lq)`$.

For either partition there remain medium counts between $`\delta q`$ and $`Cq`$ outside the core. For $`A`$-groups there are $`O(k/\delta)`$ such vertices by the same detection estimate at $`\delta q`$. For $`B`$-groups there are at most $`k`$. Work with the outstanding incidences. As long as at least $`\delta k`$ vertices still have at least $`\delta^3q`$ outstanding groups, sample $`\lfloor L/3\rfloor`$ groups. Each such vertex has probability bounded below independently of $`q`$ of having at least $`J`$ hits, by requiring even just the first $`J`$ draws to hit. For sufficiently large $`q`$ the expected number exceeds $`T/2`$. Request these groups with $`\lfloor T/2\rfloor`$ successful vertices. Each step clears at least $`J\lfloor T/2\rfloor`$ incidences. This costs $`O(Cq^2/(\delta J))`$. Vertices dropped below the new threshold have total residual incidence count $`O(\delta^2 qk)`$, so the earlier group batching adds $`O(\delta^2q^2+Lq)`$. Split the entire opposite side into batches of size $`\lfloor T/2\rfloor`$ and pair every such batch with every half-size batch of the last fewer than $`\delta k`$ vertices. This costs $`O(\delta q^2+q)`$.

The leading cost is then bounded by $`(\beta^2+1-\beta+O(\delta))q^2`$ once $`J`$ is sufficiently large. The proposed conclusion uses $`0\le\beta\le1+O(\delta)`$. All constants and the order of choices still require review.
