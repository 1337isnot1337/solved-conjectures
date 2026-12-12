# Six and seven common neighbors in Terwilliger’s finiteness problem

Let $`G`$ be a connected simple graph of finite degree $`k`$. Suppose the common-neighbor count is $`L`$ for adjacent vertices and $`\mu`$ for vertices at distance two.

* **Seven.** If $`\mu=7`$, the graph is finite for every $`k,L`$. The [proof and diameter bound](PROOF.md) use an essential [integer comparison](CERTIFICATE.md). Starting at an edge in no large clique, the proof counts four-cycles twice, weighting the lower count by the sizes of the cliques encountered.
* **Six.** If $`\mu=6`$, the graph is finite for every sufficiently large $`k`$, uniformly in $`L`$. The [proof](SIX.md) leaves only finitely many possible exceptional pairs $`(k,L)`$, without specifying a cutoff. It labels each neighbor outside a maximal clique by the set of points that it sees there. The [comparison of label sizes](LABELS.md) leaves one equality pattern, which the lower-order terms exclude. The [neighborhood partition argument](SIX.md#1-a-partition-of-a-neighborhood) also gives a sufficient condition for $`\mu=4`$.

Together with [Chen’s Theorem 1.5](https://arxiv.org/pdf/2610.36620v2#page=4), the first result gives finiteness for every such graph with $`\mu\ge7`$. Both are **partial results** on [Terwilliger’s conjecture](https://arxiv.org/pdf/2610.36620v2#page=6). The case $`\mu=6`$ for unrestricted degrees, smaller values and some higher girths remain open in general. [Tracking issue #1666](https://github.com/1337isnot1337/solved-conjectures/issues/1666)

**Checks.** For seven, [compile and run the C++17 checker](CERTIFICATE.md#4-reproduction). For six, run `python3 check_six.py` to check the scalar inequalities and the counting identities on small halved cubes. [Sources, scope and self-audit](REVIEW.md). No Lean formalization, independent mathematical review or refereeing.
