# Bohr topologies, small groups and suitable sets

A *suitable* set in a topological group is a discrete set $`S`$ such that $`S\cup\{e\}`$ is closed and $`S`$ generates a dense subgroup. Every countable group, every locally compact group and every metrizable group has one. [Tkachenko's survey](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf) from 1997 asks two questions which turn out to have the same source of counterexamples.

- [Problem 5.3](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=46). Give a locally compact group its Bohr topology, the weakest one with the same continuous homomorphisms to compact groups, and assume that it is Hausdorff. Is there a suitable set? The answer was known to be yes for abelian groups and for Moore groups.
- [Problem 1.2](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=9). Does every topological group with fewer than $`\mathfrak c`$ elements have a suitable set?

**The answer to Problem 5.3 is no, in ZFC. The answer to Problem 1.2 is yes if and only if the continuum hypothesis holds.** One discrete group of cardinality $`\aleph_1`$ settles both. It consists of the continuous functions from a certain compact space $`K`$ to the alternating group $`A_5`$. Every finitely generated subgroup of it is finite.

**The idea.** The space $`K`$ is $`\omega_1`$ with one more point at infinity. Every limit ordinal $`\delta`$ is the limit of a sequence $`A_\delta`$ of smaller isolated points, and the topology has no other limits below infinity. A suitable set for the topology of pointwise convergence needs for almost all $`\delta`$ an element that is nontrivial at $`\delta`$, and so also at some point $`\xi_\delta\lt\delta`$ of $`A_\delta`$. By Fodor's lemma uncountably many of these points are the same. An argument with elementary submodels shows that a suitable set cannot have uncountably many elements which are nontrivial at one point. The second step is that this topology is the Bohr topology. Since $`A_5`$ is perfect, a homomorphism to a unitary group $`U(n)`$ can only depend on the values at fewer than $`n`$ points of $`K`$.

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bohr-suitable-sets/proof.md), two pages.
- [Sources, prior work and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bohr-suitable-sets/audit.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3724) with Claude Opus 5.6.

**Lean status:** full. The results are [proved in Lean](FORMALIZATION.md).

Claude and Cinna Davis. Claude found the proof. The result is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3562 .
