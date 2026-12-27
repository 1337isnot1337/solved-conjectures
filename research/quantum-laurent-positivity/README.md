# Quantum Laurent positivity for skew-symmetrizable cluster algebras

[Issue 3042](https://github.com/1337isnot1337/solved-conjectures/issues/3042) tracks [ProofAtlas 394 in the 23 December 2026 edition](https://www.proofatlas.ai/open-problems/#problem.positivity-of-quantum-cluster-characters-and-canonical-bases). These are partial results. The general conjecture remains open.

For any integral compatible quantum seed, expand a cluster monomial in the normalized Laurent basis of any other seed. Must each coefficient lie in $\mathbb N[v^{\pm1}]$, where $v=q^{1/2}$? This is the quantum version of the classical question. See [Berenstein and Zelevinsky, §§3–5](https://doi.org/10.1016/j.aim.2004.08.003) for the definitions and [Davison, §1.1](https://arxiv.org/abs/1601.07918) for the positivity question and the scope of the skew-symmetric theorem.

## What the reductions give

- [Repeated mutations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/returns.md). Positivity for an inside word in the smaller rank implies positivity after surrounding it by two mutations at the same unused label. Together with disjoint concatenation this proves positivity for any number of nested pairs without interlacing.
- [Coefficients near an extreme exponent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/slices.md). A monomial substitution identifies a specified number of entire coefficient layers. The number is the absolute exchange entry between two directions. This also handles interlacing words $i k U i k$ when the final coupling vanishes or is at least the starting coupling and the intervening path is positive with the two labels frozen.

For example, in a shortest failure ending in two noncommuting directions $l,k$, the starting variable exhibiting a negative coefficient must already have a pole in the variable at $k$ before those last two steps. Its order must exceed $|b_{kl}|$ at that point. The proof does not yet exclude smaller positive exponents after a large pole.

## Scope of the checks

OpenAI Codex derived these reductions for Cinna Davis's project. An independent Codex session checked the written return theorem on 27 December 2026, including the signed matrix mutation, injectivity of the leading substitution in both cases, the order of the quantum factors and the disjoint-word argument. The reviewed text had SHA-256 `f4bfa762600df2333b22aad57b0f0e530bdf92f476b9b469d28be7cf704c547f`. This check concerns the implication in that theorem. Neither reduction has been formalized in Lean.

The [initial literature screen](https://github.com/1337isnot1337/solved-conjectures/issues/3042) distinguishes positive Laurent coefficients of cluster monomials from structure constants and general wall factors. For instance [Nakanishi's negative wall exponents](https://arxiv.org/abs/2202.01588) do not supply a counterexample to this target.
