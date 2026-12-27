# Quantum Laurent positivity for skew-symmetrizable cluster algebras

[Issue 3042](https://github.com/1337isnot1337/solved-conjectures/issues/3042) tracks [ProofAtlas 394 in the 23 December 2026 edition](https://www.proofatlas.ai/open-problems/#problem.positivity-of-quantum-cluster-characters-and-canonical-bases). These are partial results. The general conjecture remains open.

For any integral compatible quantum seed, expand a cluster monomial in the normalized Laurent basis of any other seed. Must each coefficient lie in $\mathbb N[v^{\pm1}]$, where $v=q^{1/2}$? This is the quantum version of the classical question. See [Berenstein and Zelevinsky, §§3–5](https://doi.org/10.1016/j.aim.2004.08.003) for the definitions and [Davison, §1.1](https://arxiv.org/abs/1601.07918) for the positivity question and the scope of the skew-symmetric theorem.

## What the reductions give

- [Repeated mutations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/returns.md). Positivity for an inside word in the smaller rank implies positivity after surrounding it by two mutations at the same unused label. Together with disjoint concatenation this proves positivity for any number of nested pairs without interlacing.
- [Coefficients near an extreme exponent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/slices.md). A monomial substitution identifies a specified number of entire coefficient layers. The number is the absolute exchange entry between two directions. This also handles interlacing words $i k U i k$ when the final coupling vanishes or is at least the starting coupling and the intervening path is positive with the two labels frozen.
- [One step past a return](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/peeling.md). The word $i U i k$ with $U$ avoiding $i$ and $k\ne i$ is positive provided $U$ and $Uk$ are positive after the first mutation with $i$ frozen. This removes the exchange-entry comparison in the previous example. The proof separates two positive sums on a chain of five seeds before transferring the extreme layers.

For example, in a shortest failure ending in two noncommuting directions $l,k$, the starting variable exhibiting a negative coefficient must already have a pole in the variable at $k$ before those last two steps. Its order must exceed $|b_{kl}|$ at that point. The proof does not yet exclude smaller positive exponents after a large pole.

## Scope of the checks

OpenAI Codex derived these reductions for Cinna Davis's project. Three independent Codex sessions checked the written arguments on 27 December 2026. None found a blocking error. These checks concern the implications in the notes. They do not certify novelty or settle general positivity. No Lean verification is claimed.

| Note | Scope of the independent reading | SHA-256 of the reviewed text |
| --- | --- | --- |
| Repeated mutations | Signed matrix mutation, injectivity of the leading substitution, order of the quantum factors and disjoint concatenation | `f4bfa762600df2333b22aad57b0f0e530bdf92f476b9b469d28be7cf704c547f` |
| Coefficient layers | Strict cutoff, negative powers, monomial isomorphism after exchange and interlacing corollary | `3a6e7dc338ec856f57863fd315cb02beba41c00b7e48a54403a1b69a261564fc` |
| One further step | Degree reversal, removal of positive sums, the resulting bound and shorter frozen paths, taking the two preceding notes as inputs | `c84165ceade3c8e382495d16c82592e2dc03205c5971a94634358f313dc25fd7` |

The last note received two typesetting corrections after review. They affect the less-than sign and two inline formulas in the paragraph on negative degrees.

The [initial literature screen](https://github.com/1337isnot1337/solved-conjectures/issues/3042) distinguishes positive Laurent coefficients of cluster monomials from structure constants and general wall factors. For instance [Nakanishi's negative wall exponents](https://arxiv.org/abs/2202.01588) do not supply a counterexample to this target.
