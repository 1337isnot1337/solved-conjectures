# Topologically simple elementary groups of large rank

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Wesolek’s *elementary* groups are the totally disconnected locally compact second countable groups that can be built from profinite and discrete groups by extensions and increasing unions. Their decomposition rank is a countable ordinal that measures how many steps are needed. Caprace and Monod ask in [Problem 9.3](https://arxiv.org/pdf/1801.05187#page=8) of their problem list for a characterisation of the topologically simple ones, and then whether they are all of rank 2.

**Must all these groups have rank 2?** No. Every elementary group is a quotient of a closed subgroup of a topologically simple elementary group. In particular there are topologically simple elementary groups of rank at least $`\omega+1`$.

The characterisation asked for in the first part of Problem 9.3 remains open.

## What follows

Reid and Wesolek list seven kinds of topologically characteristically simple groups. They [did not know](https://arxiv.org/pdf/1601.07317#page=47) whether the sixth kind, built from topologically simple groups of rank greater than $`\omega+1`$, contains elementary groups. It does, because e Silva constructed elementary groups of rank $`\omega^n+2`$ for every $`n`$ ([Main Theorem](https://arxiv.org/abs/2310.13239)), and the theorem applies to them.

## Idea of the proof

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/PROOF.md) starts from an elementary group $`H`$ and forms an infinite wreath power of $`H`$ whose levels are the dyadic rationals between 0 and 1. The commutator subgroup of Thompson’s group $`F`$ moves the levels. In the resulting group $`H'`$ every nontrivial closed normal subgroup is large: it contains an open subgroup that maps onto $`H`$ with compact kernel.

Repeating this step gives groups $`H_1,H_2,H_3,\dots`$. They fit together, up to compact kernels that shrink to the identity, to one group $`S`$, an increasing union of open elementary subgroups. A nontrivial closed normal subgroup of $`S`$ has to contain each of these open subgroups, so $`S`$ is topologically simple.

Reid and Wesolek used wreath powers with the integers as levels. The integers then appear as a quotient, which stops the repetition. The dyadic rationals with a perfect group acting on them avoid this.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the quotient theorem and the existence of topologically simple elementary groups of arbitrarily large countable rank. The proof has no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/AUDIT.md) records the independent internal readings and the search for earlier work.
