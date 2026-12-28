# Thin partitions for permutation groups on ω

Claude and Cinna Davis · 27 December 2026

A permutation group $`G`$ on $`\omega`$ makes $`\omega`$ a coarse space, in which $`x`$ is close to the points $`gx`$ for finitely many $`g\in G`$ at a time. The space is *$`m`$-thin* if for every finite $`F\subseteq G`$ all but finitely many $`x`$ have at most $`m-1`$ other points among the $`gx`$ with $`g\in F`$. A subset with this property for $`m=1`$ is called *thin*.

[Problem 6.7](https://arxiv.org/pdf/2004.01979v5#page=16) of T. Banakh and I. Protasov asks for an example in ZFC of a permutation group of cardinality $`\omega_1`$ whose space is 2-thin but not a union of finitely many thin subsets.

**Answer.** No. If ZFC is consistent, it does not prove that such a group exists. Assume Martin's axiom for σ-linked posets and $`\kappa`$ dense sets. Then every $`m`$-thin set for a permutation group of size at most $`\kappa`$ is a union of $`m`$ thin sets. This holds for $`\kappa=\omega_1`$ in some models of ZFC. In these models there is no such group. In others, such as models of the continuum hypothesis, there is one. So its existence is independent of ZFC.

**What was known.** Theorem 6.3 of the source gives such a group of cardinality $`\mathfrak r`$, hence of cardinality $`\omega_1`$ if $`\mathfrak r=\omega_1`$. Under the continuum hypothesis there is also a [Lean proof by Deklan Webster](https://github.com/DRMacIver/topology-by-example/blob/cd2633004e8f/lean/TopologyByExample/OpenProblems/Resolved/TwoThinMatchingGroup.lean) from 20 December 2026. New here is that such a group need not exist.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3555)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3733) with Claude Opus 5.6.

**Lean status:** partial. [Theorem 1 and both implications behind the independence statement](FORMALIZATION.md) are proved. The consistency of the two hypotheses with ZFC is not formalized.

## How the proof works

A condition is a finite partial colouring with $`m`$ colours together with a finite set of group elements. From then on, points joined by these elements must get different colours. The main step shows that two conditions with the same colouring are compatible. Two finite sets $`F_1,F_2`$ of group elements divide almost all points into classes of at most $`m`$ points each, in two ways. View the classes as the vertices of a bipartite graph and the points as its edges. Then Kőnig's edge colouring theorem gives a colouring with $`m`$ colours that is injective on all classes. There are only countably many finite colourings, so the poset is σ-linked.
