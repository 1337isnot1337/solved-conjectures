# A just infinite group with a proper dense normal subgroup

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

A profinite group is hereditarily just infinite if it is infinite and every nontrivial closed normal subgroup of each open subgroup is open. Caprace and Monod ask in [Problem 3.2](https://arxiv.org/pdf/1801.05187#page=2) of their problem list whether such a group can have a proper dense normal subgroup.

**Answer.** Yes. There is an example that is not virtually abelian.

The condition on abelian subgroups excludes trivial examples such as the integers inside the $`p`$-adic integers. Nikolov and Segal proved that in a finitely generated just infinite profinite group that is not virtually abelian every normal subgroup is closed ([Corollary 1.15](https://arxiv.org/pdf/1102.3037#page=7)). So any example has to be infinitely generated.

## What is proved

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/just-infinite-dense-normal-subgroup/PROOF.md) constructs a hereditarily just infinite profinite group $`G`$ as an inverse limit of finite soluble groups. It has a finite subset whose normal closure is dense in $`G`$ but is not all of $`G`$.

## Idea of the proof

Each finite group in the sequence is obtained from the previous one by adding three layers $`U`$, $`W`$ and $`V`$. They are elementary abelian groups for three different primes. Each layer acts without fixed points on the next one. So a normal subgroup that contains one layer contains all later ones, and this makes $`G`$ hereditarily just infinite.

The layer $`V`$ contains large powers of simple modules, yet every simple submodule of $`V`$ still acts without fixed points on the next layer. The layer $`U`$ is chosen so large that a subgroup $`P`$ with few generators leaves a big part of $`V`$ untouched. More precisely, the quotient of $`V`$ by all elements $`gv-v`$ with $`g\in P`$ is larger than any fixed power of the order of the group that acts on $`V`$.

A product of a bounded number of conjugates of finitely many elements can then reach only a small part of $`V`$ in late stages. By Baire's theorem the normal closure of a finite set is never the whole group. Since $`G`$ is just infinite, some finite set has a dense normal closure.

## Verification

**Lean status:** full. The theorem is [formalized in Lean](FORMALIZATION.md). There has been no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/just-infinite-dense-normal-subgroup/AUDIT.md) records the independent internal readings and the search for earlier work.
