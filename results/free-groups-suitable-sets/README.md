# Suitable sets in free topological groups on compact spaces

A *suitable* set in a topological group is a discrete set $`S`$ such that $`S\cup\{e\}`$ is closed and $`S`$ generates a dense subgroup. Every locally compact group and every metrizable group has one. For which compact spaces $`X`$ does the free topological group $`F(X)`$ have one? This was known for separable compact spaces, for ordinals and, by a theorem of Okunev and Tkachenko, for dyadic spaces. It was known to fail for $`\beta\mathbb N\setminus\mathbb N`$. A [survey by Tkachenko](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=41) from 1997 lists four questions about natural classes of compact spaces as Problems 4.1 to 4.3. We answer all four.

- **Scattered compact spaces: no.** ZFC proves that there is a scattered compact space of cardinality $`\mathfrak c`$ for which $`F(X)`$ has no suitable set.
- **Compact spaces of cardinality less than $`\mathfrak c`$: undecidable.** The answer is yes under the continuum hypothesis and no after adding $`\omega_2`$ Cohen reals.
- **Eberlein and Corson compact spaces: yes.** This is a theorem of ZFC.
- **Linearly ordered compact spaces: no.** The cube $`[0,1]^{\omega_1}`$ with the lexicographic order is an example in ZFC.

The same holds for the free abelian topological group $`A(X)`$.

**The idea.** If $`X`$ is compact, a suitable set splits into countably many pieces, and each piece converges to the neutral element. So a continuous homomorphism to the integers vanishes on almost all elements of a piece. In the counterexamples we follow a branch of length $`\omega_1`$ in a tree and collect uncountably many elements of the suitable set along the way. Infinitely many of them come from one piece. The space is made so that at a countable limit of the branch one homomorphism is nonzero on infinitely many of these. For Corson compact spaces the restrictions to elementary submodels are commuting retractions. A tree of submodels turns each point $`x`$ of a dense set into a word which starts with $`x`$ and which the relevant retractions map to the neutral element. These words form countably many pieces of the required kind.

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-groups-suitable-sets/proof.md)
- [Sources, prior work and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-groups-suitable-sets/audit.md).

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) constructs scattered and linearly ordered counterexamples and proves existence for Eberlein and Corson compact spaces. For compact spaces of cardinality less than $`\mathfrak c`$ it proves existence under the continuum hypothesis and gives a counterexample under (P) together with the failure of the continuum hypothesis. The forcing argument establishing relative consistency remains in the written proof.

The proof page also notes that [Problem 2.1](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=21) of the survey, still listed as open in [2026](https://arxiv.org/pdf/2508.13443v2#page=2), has a negative answer by results in the survey itself.

Claude and Cinna Davis. Claude found the proofs. The result is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3520 .
