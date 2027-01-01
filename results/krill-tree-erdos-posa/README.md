# Krill’s problems on trees and the κ-Erdős–Pósa property

Claude and Cinna Davis · 27 December 2026

A graph $`G`$ has the *κ-Erdős–Pósa property* (κ-EPP) if every graph either contains $`\kappa`$ disjoint copies of $`G`$ as a subgraph or loses all its copies of $`G`$ when fewer than $`\kappa`$ suitable vertices are deleted. T. Krill, [*The Erdős–Pósa property for infinite graphs*](https://arxiv.org/pdf/2411.02561v1#page=3), asks whether trees without this property exist at every uncountable cardinal $`\kappa`$, together with two related questions about embeddings of trees. He proved that a positive answer to all three is consistent.

**Answer.** Let $`\kappa(\omega)`$ be the first $`\omega`$-Erdős cardinal, the least $`\kappa`$ with $`\kappa\to(\omega)^{\lt\omega}_2`$. It is a large cardinal, and ZFC does not prove that it exists.

| Problem | Question | Answer |
| --- | --- | --- |
| 1.13 | Is there, for every uncountable $`\kappa`$, a tree without the κ-EPP? | Exactly for $`\kappa\lt\kappa(\omega)`$ |
| 1.16 | Is there, for every uncountable $`\kappa`$, a tree of size $`\kappa`$ that is not a proper subgraph of itself? | Exactly for $`\kappa\lt\kappa(\omega)`$ |
| 1.17 | Are there, for every uncountable $`\kappa`$, $`\kappa`$ trees of size at most $`\kappa`$, none of which embeds in another? | Exactly for $`\kappa\lt\kappa(\omega)`$. This mostly follows from [a theorem of Shelah from 1982](PROOF.md#10-earlier-work) |
| 1.18 | What changes if the trees have no infinite path? | Nothing in 1.13 and 1.17. In 1.16 the threshold drops to a smaller strongly inaccessible cardinal |
| 1.21 | For infinite $`\mu\le\kappa`$ and graphs of size at least $`\kappa`$, are the κ-EPP, the μ-EPP and the finite property equivalent? | No. For $`\mu\lt\kappa`$ neither of the κ-EPP and the μ-EPP implies the other. The $`\aleph_0`$-EPP does not imply the finite property |

If $`\kappa(\omega)`$ does not exist, read $`\kappa\lt\kappa(\omega)`$ as true for every $`\kappa`$. So a positive answer to any of the first three problems is equivalent to the statement that there is no $`\omega`$-Erdős cardinal. ZFC proves none of them if such a cardinal is consistent.

**Still open.** We do not know whether the finite Erdős–Pósa property implies the $`\aleph_0`$-EPP for infinite graphs. Krill’s Problems 1.3 and 1.7 are not treated here. Problem 1.20 is answered on [its own page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/krill-minor-class-erdos-posa/README.md).

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3212)

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves Theorems A to D and the answers in the table. No published theorem is assumed. The statements about provability in ZFC are not formalized.

## How the proof works

Below the threshold there is a coloring of the finite subsets of $`\kappa`$ with no infinite homogeneous set. It is used to build $`\kappa`$ trees without infinite paths, none of which embeds in another. Joining them to a common vertex gives a tree $`T`$, and gluing many altered copies of $`T`$ gives a graph in which any two copies of $`T`$ meet although no small set of vertices meets all of them.

At or above the threshold, among any $`\kappa(\omega)`$ rooted trees an earlier one embeds in a later one. Shelah proved this. The note gives a direct proof from an elementary map that shifts a sequence of indiscernibles. So each vertex of a tree has few children whose branch embeds in few of its sibling branches. An induction on size then finds $`\kappa`$ disjoint copies of the tree wherever no small set of vertices meets all copies. It adapts Krill’s argument for well-quasi-ordered families.

For trees without infinite paths, the threshold in Problem 1.16 is the least regular uncountable $`\kappa`$ such that among any $`\kappa`$ of these rooted trees of size less than $`\kappa`$ an earlier one embeds in a later one. Below this cardinal, trees whose only self-embeddings are surjective are built by recursion.

The examples for Problem 1.21 are disjoint unions. A connected graph with fewer than $`\kappa`$ vertices together with $`\kappa`$ isolated vertices has the κ-EPP. A union of $`\mu`$ copies of one connected graph has the μ-EPP. The union of all finite cycles has the $`\aleph_0`$-EPP but not the finite property. There is also a tree of size $`\kappa`$ without infinite paths that has the κ-EPP but not the μ-EPP, for all infinite $`\mu\lt\kappa`$ with $`\mu\lt\kappa(\omega)`$.
