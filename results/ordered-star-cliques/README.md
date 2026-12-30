# Chen–Liu–Qi–Yang’s star-colored clique conjecture

OpenAI Codex and Cinna Davis · 27 December 2026

Suppose $`s`$ graphs share a vertex set. On each pair we may choose the color of any graph containing that pair. How many edges can the graphs have in total if we cannot color a clique on $`q+1`$ vertices with exactly $`q`$ colors, each forming a star?

For $`s\ge q\ge2`$ and every $`n`$, the maximum is
```math
 \boxed{s\,t(n,q)}
```
where $`t(n,q)`$ counts the edges of a balanced complete $`q`$-partite graph. Equality requires all layers to be the same such graph. This proves [Conjecture 7.1](https://arxiv.org/pdf/2511.17000v1#page=14). It suffices to forbid the stars obtained by ordering the vertices and giving each vertex a fresh color for its pairs to all later vertices.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ordered-star-cliques/PROOF.md) also classifies the systems within $`o(n^2)`$ of the maximum for fixed parameters. At $`s=q`$, an example for each $`1\le h\le q`$ uses $`h`$ copies of a balanced complete $`h`$-partite graph and $`q-h`$ complete graphs. Up to $`o(n^2)`$ changes these are all the possibilities. When $`s>q`$ all the layers must approach one balanced complete $`q`$-partite graph.

## A consequence for triples

In [Construction 2](https://arxiv.org/pdf/2511.17000v1#page=3), the same extra vertex extends every pair of a star to a triple. Theorem 3 gives the exact maximum number of triples avoiding this configuration and a matching of size $`s+1`$, for fixed $`s\ge1`$, $`q\ge3`$ and sufficiently large $`n`$.

* For $`s\le q`$ take all triples meeting a fixed set of $`\min(s,q-1)`$ vertices.
* For $`s>q`$ choose $`s`$ vertices as centers. Each center extends every pair of a common balanced complete $`q`$-partite graph on the remaining vertices. On the centers themselves one can add exactly $`\mathrm{ex}_3(s,F_{P,q})`$ triples. This last term is given by a finite inclusion-exclusion formula independent of $`n`$.

The large-order threshold is unspecified. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ordered-star-cliques/REVIEW.md) gives sources and independent checks of all three theorems. The written proofs use no computation.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves all three theorems, including the classification of equality and the near-extremal systems.

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3313)
