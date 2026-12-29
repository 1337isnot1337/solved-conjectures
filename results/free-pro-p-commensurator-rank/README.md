# Commensurators of free pro-p groups of different ranks

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`F_d`$ be the free pro-$`p`$ group of rank $`d\ge2`$. Its commensurator $`\mathrm{Comm}(F_d)`$ consists of the isomorphisms between open subgroups of $`F_d`$, where two of them count as equal if they agree on a smaller open subgroup. Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel ask in [Question 8](https://arxiv.org/pdf/2507.04120v3#page=54) of their paper when $`\mathrm{Comm}(F_d)`$ and $`\mathrm{Comm}(F_e)`$ are isomorphic as abstract groups, with no topology.

**Answer.** They are isomorphic exactly when $`(d-1)/(e-1)`$ is an integer power of $`p`$.

For $`p=2`$, ranks 2, 3, 5 and 9 give isomorphic groups and rank 4 gives a different one. The authors expected this answer. They explain why the condition is sufficient and why it is necessary for topological isomorphisms. They also prove the corresponding statement for a countable group built from a discrete free group ([Theorem 10.1](https://arxiv.org/pdf/2507.04120v3#page=41)).

## What is proved

Let $`E`$ be a free pro-$`q`$ group and $`F`$ a free pro-$`p`$ group, both of finite rank at least 2, for primes $`p`$ and $`q`$. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-pro-p-commensurator-rank/PROOF.md) shows that every isomorphism of abstract groups $`\psi:\mathrm{Comm}(E)\to\mathrm{Comm}(F)`$ is conjugation by an isomorphism between an open subgroup of $`E`$ and an open subgroup of $`F`$. This has three consequences.

* The primes are equal and the ranks satisfy the condition above.
* Every abstract isomorphism is a homeomorphism, so the abstract group determines the topology.
* Every automorphism of the abstract group $`\mathrm{Comm}(F)`$ is inner.

## Idea of the proof

Restrict $`\psi`$ to the elements of $`E`$ that it sends into $`F`$, and let $`\overline\Delta\subseteq E\times F`$ be the closure of the graph. A nontrivial closed subgroup of $`F`$ that is commensurated in $`\mathrm{Comm}(F)`$ is open. This leaves two cases. Either $`\overline\Delta`$ is the graph of an isomorphism between open subgroups, or it contains a product $`N_E\times N_F`$ of open subgroups.

In the second case let $`m`$ be the rank of $`N_E`$. Since the graph is dense in $`N_E\times N_F`$, there are generators $`x_1,\dots,x_m`$ of $`N_E`$ whose images lie in an open subgroup of $`F`$ of rank greater than $`m`$. Only the identity of $`\mathrm{Comm}(E)`$ commutes with all $`x_i`$. The images generate a closed subgroup of infinite index in $`F`$, and some nontrivial element of $`\mathrm{Comm}(F)`$ commutes with all of them. An isomorphism preserves centralizers, so this case is impossible.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem and both corollaries for all primes and finite ranks at least two. It also proves the five supporting lemmas and the facts they use. There is no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-pro-p-commensurator-rank/AUDIT.md) records two independent internal readings and the search for earlier work.
