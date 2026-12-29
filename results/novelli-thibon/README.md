# Novelli–Thibon's conjecture

Proof of the corrected form of Conjecture 5.7 for every pair of partitions and all independent parameters. The adjacent hook-coefficient formula is also proved. Two internal mathematical reviews passed.

**Lean status:** partial. Lean verifies the finite commutative monomial product, the Jacobi–Trudi and bialternant identities, and the hook coefficients under the stable alphabet premise. [Precise scope and receipts](FORMALIZATION.md). An [external Lean proof](#external-lean-proof-of-the-mission-goal) outside the shared package proves that the Schur expansion of the filling formula exists with the same coefficients in every alphabet of at least $`n`$ letters, together with the exponent sums behind the product. Its statement does not include the link to Definition 5.3 or the hook coefficients.

## Statement

Write the Schur coefficient of the modified multi-$`t`$ Macdonald function as

```math
\widetilde K_{\lambda\mu}(q,\mathbf t)
=\sum_{k,\alpha}c_{k,\alpha}q^k\mathbf t^\alpha.
```

Let $`d_\lambda`$ count standard tableaux of shape $`\lambda`$ in which 2 is above 1, in French notation. Then

```math
\prod_{k,\alpha}(q^k\mathbf t^\alpha)^{c_{k,\alpha}}
=\left(q^{n(\mu')}\prod_{j\ge1}t_j^{\mu_{j+1}}\right)^{d_\lambda}.
```

Equation (88) in the author manuscript prints the exponent as $`d_\mu`$. In the example immediately following it, $`\lambda=(3,2,1)`$ and $`\mu=(2,2,2)`$. The example gives exponent 8, which is $`d_\lambda`$. The printed exponent $`d_\mu`$ is 3. The proof establishes the formula with $`d_\lambda`$. [Source equation and example](https://arxiv.org/html/2502.09072v2#S5.SS7).

## Argument and scope

A word-standardization identity shows that any one inversion comparison contributes $`e_2p_1^{n-2}`$ to the fundamental expansion. Counting attacking edges and vertical comparisons gives every first parameter derivative at the unit point. The one-cell Pieri rule then identifies the exponent with $`d_\lambda`$.

The source's Carlsson–Mellit evaluation and its optional-edge expansion also give a product evaluation at the alphabet $`1-z`$. Extracting hooks proves the adjacent formula for every hook Schur coefficient. Both conclusions belong to this single named package. The separate Schur-positivity Conjecture 5.4 and general Yang–Baxter trace conjecture are outside its scope.

## Files

- [Complete proof](PROOF.md), including source conventions and the hook supplement.
- [Source and prior-resolution audit](SOURCES.md), with the searched literature, public proof archives and access limits.
- [Independent mathematical review](AUDIT.md), covering both conclusions; the coordinating reviewer also checked the proof independently in [issue 180](https://github.com/1337isnot1337/solved-conjectures/issues/180).
- [Exact checker](verify.py) and [recorded output](verification.json).

The checker uses the Python standard library. It independently converts the permutation expansion to Schur coefficients through Kostka numbers, checks 209 partition pairs and 135 hook coefficients through size six, and exactly reproduces the source's printed example. The all-size proof does not depend on this finite range.

```bash
python3 results/novelli-thibon/verify.py
```

## Original source

Jean-Christophe Novelli and Jean-Yves Thibon, *Noncommutative chromatic quasi-symmetric functions, Macdonald polynomials, and the Yang–Baxter equation*, Journal of Combinatorial Theory, Series A 220 (2026), 106130, [DOI 10.1016/j.jcta.2025.106130](https://doi.org/10.1016/j.jcta.2025.106130); [author manuscript, arXiv:2502.09072v2](https://arxiv.org/html/2502.09072v2), Conjecture 5.7 and the final sentence following it.

- [Partial Lean verification](FORMALIZATION.md)

## External Lean proof of the mission goal

[The q and t exponents of every signed monomial product](../../integrations/prove2me/missions/novelli-thibon/goal.lean) · [Lean proof](../../integrations/mission-proofs/monomial_product.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every partition $`\mu`$ of $`n\ge1`$, the modified function defined by its filling formula has a Schur expansion with integer Laurent coefficients that is valid at all positive $`q,t_j`$ in every alphabet of at least $`n`$ letters. In the coefficient of $`s_\lambda`$ the signed exponents of $`q`$ sum to $`n(\mu')d_\lambda`$ and those of $`t_j`$ to $`\mu_{j+1}d_\lambda`$. The shared theorem `sourceLaurentPolynomial_monomial_product` already proves the monomial product in each fixed alphabet of at least two letters, and `sourceShapeEvaluation_eq_specialization` links its Laurent polynomial to Definition 5.3. There each coefficient is extracted in one alphabet. This adds that the Schur expansion exists, with the same coefficients in every alphabet of at least $`n`$ letters. The displayed product, the link to Definition 5.3 and the hook coefficients are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
