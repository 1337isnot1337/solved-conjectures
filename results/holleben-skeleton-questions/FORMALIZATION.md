# Lean formalization of the answers to three questions of Holleben

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3765) with Claude Opus 5.6.

All three theorems of the written proof are proved in Lean, without assumed results. The questions are 8.1, 8.3 and 8.4 of [Holleben's paper](https://arxiv.org/abs/2404.12471). The final statements are in the [main module](../../lean/Conjectures/HollebenSkeletonQuestions.lean), in the namespace `HollebenSkeletonQuestions`.

## Results

| Statement | Lean theorem |
| --- | --- |
| Theorem 1, for every finite graph and every field | `theorem_one` |
| The formula for the second symbolic defect polynomial of a bipartite graph | `symbolicDefectPolynomial_of_isBipartite` |
| Question 8.1, for forests | `question_8_1` |
| Theorem 2, for every field | `theorem_two` |
| The complex in Theorem 2 is a triangulation of the sphere of dimension five | `twoTetrahedra_sphere` |
| Question 8.3 has the answer no, over every field | `question_8_3` |
| Theorem 3, in characteristic zero | `theorem_three` |
| The remark after Theorem 3, in characteristic $`p\gt N`$ | `theorem_three_of_charP` |
| Question 8.4, for pure simplicial forests in characteristic zero | `question_8_4` |

**Theorem 1.** Let $`\Delta`$ be the independence complex of a finite graph $`G`$ and let $`k\ge2`$. Then $`\mathrm{sdefect}(J_k,2)\ge f_k`$. Equality holds if and only if every induced subgraph with independence number $`k`$ is split at the core. Equality always holds if $`G`$ is bipartite. The written theorem also assumes $`k\lt\alpha(G)`$, which the Lean proof does not need. The theorem `dim_independenceComplex` shows that the dimension of $`\Delta`$ is $`\alpha(G)-1`$.

**Theorem 2.** Let $`\Delta`$ be the join of the boundaries of two tetrahedra. There is an $`M`$ such that for all $`m\ge M`$
```math
\mathrm{sdefect}(J_2,m)\gt\mathrm{sdefect}(J_3,m)\lt\mathrm{sdefect}(J_4,m).
```
The theorem `theorem_two_uniform` shows that one number $`M`$ works for all fields. The bounds behind it are `le_sdefect_two`, `sdefect_three_le` and `le_sdefect_four`. If $`n\ge1`$ and $`12n\le m`$, then the first and the third number are at least $`n^6-1`$ and $`n^6`$. For $`m\ge1`$ the second number is at most $`56(m+1)^5`$.

**Theorem 3.** Let $`\Delta`$ be a quasi-forest whose facets all have $`N`$ elements, and let $`L`$ be the sum of all variables. Then multiplication by $`L^j`$ from degree $`i`$ to degree $`i+j`$ of $`A(\Delta)`$ is injective for $`2i+j\le N`$ and surjective for $`2i+j\ge N+1`$. So $`A(\Delta)`$ has the strong Lefschetz property. The theorem `IsSimplicialForest.isQuasiForest` shows that simplicial forests are quasi-forests.

## Definitions

The [definitions](../../lean/Conjectures/HollebenSkeletonQuestions/Defs.lean) follow the written proof.

- **Complexes.** They are Mathlib's `PreAbstractSimplicialComplex` on a finite vertex set. Their faces are nonempty. `IsFace` adds the empty face, and `IsFacet` uses it.
- **Symbolic powers.** `symbolicPower I m` is an ideal in any commutative ring. It consists of the elements that lie in $`I^m`$ after localization at each minimal prime of $`I`$. For the squarefree monomial ideals used here, `symbolicPower_eq_iInf` proves that it is the intersection of the $`m`$-th powers of the minimal primes. For a radical ideal in a Noetherian ring, `symbolicPower_eq_iInf_associatedPrimes` gives the usual description with associated primes, and `facetIdeal_isRadical` shows that the ideals used here are radical.
- **Symbolic defect.** `sdefect I m` is the minimal number of generators of the module $`I^{(m)}/I^m`$ over the polynomial ring. Lean proves in `sdefect_eq_ncard` that it is the number of minimal monomial generators of $`I^{(m)}`$ outside $`I^m`$. As a check of the definitions, `sdefect_simplex` gives $`\mathrm{sdefect}(J_k,2)=\binom n{k+1}`$ for the full simplex on $`n`$ vertices and $`k\ge2`$. The description of $`I^{(m)}`$ by covers is `hasExponents_symbolicPower`.
- **Graphs.** Independence numbers, maximum independent sets, induced subgraphs, bipartite graphs and forests are Mathlib's.
- **Quasi-unimodality.** `AsymptoticallyQuasiUnimodal K Δ` says that there are a $`p\ge1`$ and an $`M`$ such that the coefficients of $`\mu_m(\Delta,t)`$ are unimodal for all multiples $`m\ge M`$ of $`p`$.
- **Squarefree algebra.** $`A(\Delta)`$ is the quotient of the polynomial ring by the Stanley–Reisner ideal and the squares of the variables. Lean proves in `exists_basis_squarefreeAlgebra` that the monomials of the faces, with the empty face, are a basis.
- **Lefschetz maps.** `mulPow` is the multiplication map between the graded pieces of the quotient. The strong Lefschetz property asks for a linear form $`l`$ such that every map $`\times l^j`$ from degree $`i`$ to degree $`i+j`$ is injective or surjective.
- **Sphere.** `realization` is the geometric realization in barycentric coordinates. The sphere is the unit sphere of the Euclidean space of dimension six.

## Proof

The Lean proof follows the written one, with these differences.

- The written proof cites the theorem of Stanley and Watanabe on $`K[x_1,\ldots,x_N]/(x_1^2,\ldots,x_N^2)`$. Lean proves it by induction on the number of variables, in `boolean_injective` and `boolean_surjective`. Only the numbers $`1,\ldots,N`$ must be invertible in $`K`$.
- For bipartite graphs the two extreme maximum independent sets are found by maximizing the part in one vertex class, instead of repeated exchanges.
- The bound for $`J_3`$ is $`56(m+1)^5`$. It counts the three positions of the largest entry and the five other entries.
- The homeomorphism with the sphere is explicit. The written proof states this fact without a proof.

The other modules are [symbolic powers](../../lean/Conjectures/HollebenSkeletonQuestions/Symbolic.lean), [graphs](../../lean/Conjectures/HollebenSkeletonQuestions/Graphs.lean), [the bounds for the sphere](../../lean/Conjectures/HollebenSkeletonQuestions/Sphere.lean), [its topology](../../lean/Conjectures/HollebenSkeletonQuestions/Topology.lean), [the Lefschetz maps](../../lean/Conjectures/HollebenSkeletonQuestions/Lefschetz.lean) and [the squarefree algebra](../../lean/Conjectures/HollebenSkeletonQuestions/Algebra.lean).

## Scope

The formalization covers Theorems 1, 2 and 3 of the [written proof](PROOF.md) and the remark after Theorem 3. Questions 8.2 and 8.5 are not treated there or here. The finite computations of `check.py` are not part of the Lean proof. The final theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
