# Seven common neighbors in Terwilliger’s finiteness problem

**Partial theorem.** Let $`G`$ be a connected simple graph of fixed finite degree. Suppose adjacent vertices have a constant number of common neighbors, and vertices at distance two have exactly seven common neighbors. Then $`G`$ is finite.

The [proof](PROOF.md) gives an explicit diameter bound. Together with [Chen’s Theorem 1.5](https://arxiv.org/pdf/2610.36620v2#page=4), this gives finiteness for all amply regular graphs with at least seven common neighbors at distance two, with no restriction on the other two parameters. Throughout, the count for pairs at distance two is constant.

The main step forces every edge into a large clique in the parameter range where the general curvature estimate falls short. Starting with an edge in no such clique, the proof counts four-cycles inside a neighborhood. A second count at a different vertex bounds them by the number of common neighbors still available outside that neighborhood. The [comparison](CERTIFICATE.md) keeps the sizes of the cliques used at both steps.

**Scope.** This proves the case $`s=2`$, $`c=7`$ of [Terwilliger’s conjecture](https://arxiv.org/pdf/2610.36620v2#page=6). The smaller values of $`c`$ remain unresolved in general, and the problem for larger $`s`$ has separate open cases. [Tracking issue #1666](https://github.com/1337isnot1337/solved-conjectures/issues/1666)

**Verification.** The written proof uses the [C++17 integer checker](check.cpp) as an essential step. See [reproduction instructions](CERTIFICATE.md#4-reproduction) and the [source record and self-audit](REVIEW.md). No Lean formalization, independent mathematical review or refereeing.
