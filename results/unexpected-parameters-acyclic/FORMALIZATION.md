# Lean formalization of unexpected systems of parameters of acyclic complexes

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3778) with Claude Opus 5.6.

All three theorems of the [written proof](PROOF.md) are proved in Lean, without assumed results. They answer Question 7.2 of [Holleben's paper](https://arxiv.org/abs/2510.10884). The final statements are in the [main module](../../lean/Conjectures/UnexpectedParametersAcyclic.lean), in the namespace `UnexpectedParametersAcyclic`.

## Results

| Statement | Lean theorem |
| --- | --- |
| Theorem 1, for every dimension $`d\ge2`$ | `theorem_one` |
| Theorem 1 (1), the cone over a polygon with $`2m`$ vertices | `theorem_one_disc` |
| Theorem 1 (2), the join of an edge with the boundary of a cross-polytope | `theorem_one_join` |
| Theorem 2, with the homeomorphism to the original complex | `theorem_two` |
| Theorem 3 | `theorem_three` |
| Such complexes exist exactly in the dimensions $`d\ge2`$ | `exists_hasUnexpected_iff` |
| The complexes can be taken with a contractible realization | `exists_contractible_hasUnexpected` |
| Lemma 4 | `isUnexpected_classSum` |
| Lemma 5 | `natDegree_hPolynomial_subdivision` |
| Lemma 6 | `faceCount_subdivision_sub` |

**Theorem 1.** For every $`d\ge2`$ there is one complex of dimension $`d`$ that works for all fields. It is a ball and a cone, and it is collapsible. Over every field it is acyclic and Cohen–Macaulay and has an $`a`$-unexpected system of parameters of total degree $`d(a-1)`$, for some $`a\ge2`$. The two special theorems name the systems. For the cone over a polygon with $`2m`$ vertices, $`m\ge2`$, they are $`L`$, $`u_1^2`$ and $`u_2^2`$ with $`a=3`$ and total degree 4. For the join with $`d\ge3`$ they are $`L`$, the sums $`x_i+x_i'`$ and $`v^2`$ with $`a=2`$ and total degree $`d`$.

**Theorem 2.** Let $`\Gamma`$ be Cohen–Macaulay and acyclic over $`K`$ and of dimension $`d`$. Suppose that $`d\ge6`$, or that $`d=5`$ and every face of dimension 4 lies in at most three facets. Then the barycentric subdivision is Cohen–Macaulay and acyclic, has dimension $`d`$, and has a realization homeomorphic to that of $`\Gamma`$. The sums of the vertices of each colour are a 2-unexpected system of parameters of total degree $`d`$.

**Theorem 3.** Let $`\Delta`$ be acyclic over $`K`$ and of dimension 0 or 1. Then it has no $`a`$-unexpected system of parameters of any total degree, for any natural number $`a`$.

## Definitions

The [definitions](../../lean/Conjectures/UnexpectedParametersAcyclic/Defs.lean) follow the paper and the written proof.

- **Complexes.** They are Mathlib's `PreAbstractSimplicialComplex` on a finite vertex type. Their faces are nonempty, and `IsFace` adds the empty face. A vertex of the type need not be a vertex of the complex. Then its variable is in the Stanley–Reisner ideal.
- **Homology.** `HomologyVanishes K Δ j` says that every reduced simplicial cycle on the faces with $`j`$ vertices is a boundary. The signs come from an order of the vertices, and the condition is stated for all orders. The theorem `homologyVanishes_iff` shows that one order is enough. `Acyclic` asks for this in all degrees.
- **Cohen–Macaulay.** `CohenMacaulay` is the definition of the paper. For every face, also the empty one, the reduced homology of the link vanishes below the dimension of the link. The equivalence with depth, which is Reisner's theorem, is not used.
- **Unexpected systems.** `IsUnexpected Δ d a t δ θ` contains the conditions (U1) to (U5), where $`\theta_i`$ is homogeneous of degree $`\delta_i\gt0`$. Condition (U1) says that the quotient of the face ring by the $`d+1`$ elements has finite dimension over $`K`$. In (U5) the part of degree $`-1`$ is zero. The bound $`t\ge\deg h_\Delta`$ follows from the other conditions, by `IsUnexpected.natDegree_le`.
- **The $`h`$-polynomial.** `hPolynomial` is defined by the numbers of faces. The theorem `hilbertSeries_mul_one_sub_pow` shows that it is the numerator of the Hilbert series of the face ring.
- **Balls and collapses.** `IsBall Δ d` says that the geometric realization is homeomorphic to the closed unit ball of the Euclidean space of dimension $`d`$. `Collapsible` asks for a sequence of elementary collapses to a single vertex.

## Proof

The Lean proof differs from the written one in these points.

- **Subdivisions.** The written proof uses that acyclicity and the Cohen–Macaulay property depend only on the topological space. Lean builds the barycentric subdivision by [stellar subdivisions](../../lean/Conjectures/UnexpectedParametersAcyclic/Stellar.lean) and shows that each step preserves both properties. The [homeomorphism](../../lean/Conjectures/UnexpectedParametersAcyclic/SubdivisionHomeomorph.lean) is proved separately.
- **Lemma 5.** Lean computes the coefficient of $`q^d`$ up to sign as $`\sum_\sigma(-2)^{\lvert\sigma\rvert}`$, summed over the faces of $`\Gamma`$ with the empty face. It is not zero by the Euler characteristics of the links.
- **Lemma 6.** Lean counts chains by their largest element. So the formula holds for all complexes of dimension at most $`d`$, for $`d\ge2`$, and purity is not needed.
- **Theorem 1.** The Cohen–Macaulay property is proved by removing vertices one at a time. The [homeomorphisms with balls](../../lean/Conjectures/UnexpectedParametersAcyclic/Balls.lean) are proved in full.
- **Theorem 3.** Lemma 7 is replaced by a count. If the ideal contained all forms of degree $`t`$, then the dimension of the face ring in degree $`t`$ would be at most the sum of its dimensions in the degrees $`t-\deg\theta_i`$. This is false. For $`t\ge a`$ the ideal does contain all forms of degree $`t`$, by induction along the rooted tree.

## Scope

The formalization covers Theorems 1, 2 and 3 and Lemmas 4, 5 and 6. The following is not formalized.

- Lemma 7 in general, which is Proposition 3.3 of the paper, and its consequence that the monomial algebra of an unexpected system fails the weak Lefschetz property. The proof of Theorem 3 does not need them.
- The remark, also the row for dimension 5 in the table of the [result page](README.md), that every triangulated ball of dimension 5 satisfies the condition in Theorem 2, and is acyclic and Cohen–Macaulay. In Lean these are hypotheses on $`\Gamma`$.
- Corollary 5.9 of the paper, which bounds the total degree by $`d(a-1)`$. Lean proves only that the systems in Theorem 1 have this total degree.
- The finite computations of `check.py`.

The final theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
