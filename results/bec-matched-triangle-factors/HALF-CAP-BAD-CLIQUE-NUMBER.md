# Bollobás–Eldridge–Catlin: high-defect vertices with small clique number

**Status:** Proved an extension of the exact half-cap local-defect case. Both graphs may have arbitrarily many vertices whose defects exceed the half-cap bound, provided those vertices do not span a clique of the stated linear size. This is a structured case, not a solution of unrestricted BEC. Direct written self-audit only; no independent review, Lean, or priority claim.

Fix $`C\ge0`$ and $`0\le\rho<1/2`$. For a graph with cap $`A-1`$, write $`b(v)`$ for the number of missing pairs in the open neighborhood of $`v`$. Assume $`b(v)\le CA`$ everywhere. Call $`v`$ bad if $`b(v)>\rho A`$. There exists a fixed $`\beta>0`$, depending on $`C,\rho`$, such that the [exact half-cap theorem](HALF-CAP-NEIGHBORHOOD-DEFECT.md) extends to this weaker hypothesis: the subgraph induced by the bad vertices has clique number at most $`\beta A`$. Apply the same condition at cap $`B-1`$ on the second graph (with the corresponding cap scale). If both caps are sufficiently large and $`AB\le n+1`$, then the graphs pack. There is no assumption on the global proportion of bad vertices or their maximum degree within their induced subgraph. In particular, a triangle-free bad-vertex subgraph suffices.

## Localize the exceptional set inside each pivot block

Use the [same pivot extraction](PIVOT-RECOGNITION-NO-DEGREE-GAP.md), with parameters $`\mu,\lambda`$ chosen for the weighted packing estimate before choosing $`\beta`$. The bound $`CA`$ is all that is needed in the original extraction. Each block $`P`$ has order at most $`A+O(1)`$, at most $`KA`$ missing pairs and minimum internal degree at least $`\lambda\mu A`$, for a fixed constant $`K`$ (increase $`K`$ if necessary once the other parameters are fixed). As before, all but $`O(\sqrt A)`$ of its vertices miss at most $`\sqrt A`$ internal neighbors; call these vertices typical.

Let $`r`$ be the number of bad vertices in $`P`$. Their complement graph has at most $`KA`$ edges. It has an independent set of size at least $`r^2/(r+2KA)`$ if $`r>0`$: in a random order keep each vertex earlier than all its neighbors, sum the retention probabilities $`1/(\deg+1)`$, and apply Cauchy–Schwarz. This independent set is a clique of bad vertices in the original graph. Hence, using $`r\le 2A`$ for large $`A`$,

~~~math
r^2\le \beta A(r+2KA)\le(2+2K)\beta A^2 .
~~~

So $`r\le \xi A`$ where $`\xi=\sqrt{(2+2K)\beta}`$. Choose $`\xi<\lambda\mu/2`$ and $`(C+1)\xi<(1/2-\rho)/2`$.

## Reuse the half-cap charging inequality

Suppose $`|P|>A`$. An atypical vertex $`y`$ has a **good typical** neighbor in $`P`$, since it has at least $`\lambda\mu A`$ neighbors there, at most $`\xi A`$ of them can be bad, and at most $`O(\sqrt A)`$ can be atypical. Use this good typical neighbor as in the half-cap proof: its neighborhood contains at most $`\rho A`$ missing pairs, so $`y`$ misses at most $`\rho A+O(\sqrt A)`$ vertices of $`P`$. This applies even if $`y`$ itself is bad. Typical vertices retain their $`\sqrt A`$ internal bound regardless of their defect in the full graph.

The same nonedge charges now give a lower bound of $`A|P|/2-O(A^{3/2})`$ by counting typical endpoints and charging typical–atypical pairs at at least the half weight. The upper bound on charges changes to at most $`\rho A|P|+CA r`$. Because $`|P|>A`$, the choice of $`\xi`$ ensures that this upper bound is below the lower bound for large $`A`$. Thus every block still fits within its cap. The partition has the exact same exterior and small-remainder guarantees, so the grid and weighted pin proof applies unchanged.

**Audit and sources.** The clique test is on the induced subgraph of bad vertices, not on all near-clique pieces. The random-order bound only counts missing edges of the extracted block. The good typical neighbor is needed only for atypical endpoints; all witnesses can still receive charges. Constants are chosen in the order $`\mu,\lambda,K,\beta,A`$ and may depend on $`C,\rho`$. See [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin for the conjecture, [Kim–Liu](https://arxiv.org/html/2612.10346v1) for general asymptotic and bounded-cap exact packing, and the underlying half-cap note for the earlier Kun announcement and attribution limits. A focused primary-source comparison did not establish priority.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/b25aa1bf8d3f17d9b00fb5bcc055a11ff2fe04bf/research/bec-half-cap-bad-clique-number.md). [Audit](AUDIT.md#asymmetric-grids-and-half-cap-recognition).
