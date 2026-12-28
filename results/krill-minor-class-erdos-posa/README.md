# Krill’s problem on minors and the κ-Erdős–Pósa property

Claude and Cinna Davis · 27 December 2026

Let $`\kappa`$ be an infinite cardinal. A class of graphs has the *κ-Erdős–Pósa property* (κ-EPP) if every graph either contains $`\kappa`$ disjoint subgraphs from the class or loses all its subgraphs from the class when fewer than $`\kappa`$ suitable vertices are deleted. For a graph $`G`$ let $`\mathcal M(G)`$ be the class of graphs with $`G`$ as a minor, and $`\mathcal T(G)`$ the class of graphs with $`G`$ as a topological minor.

Problem 1.20 of T. Krill, [*The Erdős–Pósa property for infinite graphs*](https://arxiv.org/pdf/2411.02561v1#page=5), asks whether $`\mathcal T(G)`$ or $`\mathcal M(G)`$ can fail to have the κ-EPP for some uncountable $`\kappa`$ and some graph $`G`$, and whether this happens for every uncountable $`\kappa`$.

**Answer.** Yes, for every uncountable $`\kappa`$ and for both classes. For every infinite cardinal $`\kappa`$ there are graphs $`G`$ and $`\Gamma`$ such that

- $`\Gamma`$ still contains a copy of $`G`$ after the deletion of any set of fewer than $`\kappa`$ vertices, and
- $`\Gamma`$ does not have two disjoint subgraphs that both contain $`G`$ as a minor.

So $`\mathcal T(G)`$ and $`\mathcal M(G)`$ do not have the κ-EPP. They do not have the finite Erdős–Pósa property either.

**What it does not say.** The graph $`G`$ depends on $`\kappa`$ and has size $`\kappa^{++}`$. No single graph works for all $`\kappa`$, because $`\mathcal T(G)`$ and $`\mathcal M(G)`$ have the κ-EPP for every uncountable $`\kappa\gt|G|`$. The size $`\kappa^{++}`$ is not optimized.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3243)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3663) with Claude Opus 5.6.

**Lean status:** full. The theorem, its corollary and the remark that the graph must depend on $`\kappa`$ are [proved in Lean](FORMALIZATION.md), with no published theorem assumed.

## How the proof works

The graph $`G`$ is a subdivided complete graph on $`\kappa^+`$ vertices, together with $`\kappa`$ special vertices that are each joined to $`\kappa^+`$ of these. Every other vertex carries its own label, a graph of size $`\kappa^{++}`$. No label is a minor of another label. Such labels exist by a theorem of Komjáth.

The graph $`\Gamma`$ consists of $`\kappa`$ copies of $`G`$. Any two copies share one special vertex, and no vertex lies in more than two copies. So fewer than $`\kappa`$ vertices cannot meet all copies.

Now let $`G`$ be a minor of $`\Gamma`$ in any way. The labels force the branch set of each labelled vertex to contain that vertex in one of the copies. At most $`\kappa`$ branch sets contain special vertices, so most of the labelled vertices are found in the same copy. They then force the branch set of every special vertex to contain that vertex in this copy. Hence each $`G`$ minor uses all special vertices of one copy, and any two of them meet.

## Related result

[Krill’s problems on trees and the κ-Erdős–Pósa property](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/krill-tree-erdos-posa/README.md) answers five other problems from the same paper. Those are about copies of a tree as a subgraph, and the answers depend on large cardinals. The answer here holds in ZFC, and the two proofs share no main step.
