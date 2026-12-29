# Lean formalization of paths of finite length at non-peak points

The written proof is by Claude and Cinna Davis. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3786) with Claude Opus 5.6.

The Lean development proves Theorem 1, Theorem 2, Proposition 3 and Lemma 4 of the written proof, and the answer to the question of Øksendal. It has no unproved hypotheses. The two facts that the written proof cites from Gamelin's book are proved as well: the description of peak points by representing measures, and Bishop's theorem on the representing measures of two points of one Gleason part.

The namespace is `NonPeakPointsFinitePaths`.

## Definitions

Throughout, $`K`$ is a compact subset of $`\mathbb C`$.

* `R K` is the closure, in the algebra of continuous functions on $`K`$ with uniform convergence, of the functions $`p/q`$ with polynomials $`p,q`$ such that $`q`$ has no zero on $`K`$.
* `IsPeakPoint x` says that some $`f\in R(K)`$ has $`f(x)=1`$ and $`\lvert f\rvert\lt1`$ at all other points of $`K`$.
* `Represents μ x` says that $`\int f\,d\mu=f(x)`$ for all $`f\in R(K)`$.
* `GleasonRel x y` says that the supremum of $`\lvert f(x)-f(y)\rvert`$ over all $`f\in R(K)`$ with $`\lvert f\rvert\le1`$ is less than 2. `IsGleasonPart P` says that $`P`$ is a class of this relation, and `gleasonRel_equivalence` proves that it is an equivalence relation.
* `IsPathIn K γ` says that $`\gamma`$ is a Lipschitz map from $`[0,1]`$ to $`\mathbb C`$ with values in $`K`$.
* `lengthIn γ A` is the integral of $`\lvert\gamma'\rvert`$ over all $`s\in[0,1]`$ with $`\gamma(s)\in A`$, with values in $`[0,\infty]`$. `measurable_lengthIn` shows that it is a Borel function of the path if $`A`$ is a Borel set.
* `cauchyDiff μ x₀` is the function $`h`$ of formula (1), and `field μ x₀` is the vector field $`X`$ of Section 1.
* `IsTransportField K x₀ μ X` says that $`X`$ is integrable, vanishes outside $`K`$, and has the divergence $`\delta_{x_0}-\mu`$ in the sense of distributions, tested with smooth real functions of compact support.

## Theorems

* **Theorem 1**, `random_path`. If a probability measure $`\mu`$ on $`K`$ represents $`x_0`$, there is a random path in $`K`$ that starts at $`x_0`$, whose end has the law $`\mu`$, and whose mean length is at most $`2\sqrt{\lvert K\rvert/\pi}`$. The assumption $`\mu(\{x_0\})=0`$ is not needed.
* **Almost every point**, `ae_exists_path`. Let $`\mu`$ be a representing probability measure for $`x_0`$. For $`\mu`$-almost every $`y`$ there is a path of finite length in $`K`$ from $`x_0`$ to $`y`$. If $`\mu(\{x_0\})=0`$, the endpoints are distinct almost surely and the path can be chosen to be a simple arc (`ae_exists_simple_arc`).
* **Simple arcs**, `exists_simple_arc`. The image of a path with different ends contains the image of an injective Lipschitz path with the same ends.
* **The question of Øksendal**, `exists_arc_of_not_isPeakPoint`. If $`x_0`$ is not a peak point, a simple arc of finite length in $`K`$ terminates at $`x_0`$.
* **Theorem 2**, `gleason_path`. Two points of one Gleason part $`P`$ are joined by a path of finite length in $`K`$ that has length 0 outside $`P`$ and lies in $`\overline P`$.
* **Proposition 3**, `random_path_of_field`. Let $`x_0\in K`$ and let $`\mu`$ be a probability measure supported on $`K`$. If `IsTransportField K x₀ μ X` holds, one random path in $`K`$ from $`x_0`$ with endpoint law $`\mu`$ satisfies (4) for all Borel sets at once.
* **Lemma 4**, `gleasonRel_of_cauchyDiff_ne_zero`. If the probability measure $`\mu`$ represents $`x_0`$ and $`h(z)\ne0`$, then $`z`$ lies in the Gleason part of $`x_0`$.
* **Peak points**, `isPeakPoint_iff`. A point is a peak point if and only if the unit mass at the point is its only representing probability measure.
* **Bishop's theorem**, `exists_common_measures`. Two points of one part have representing probability measures that are absolutely continuous with respect to each other.
* **Gleason parts are Borel sets**, `IsGleasonPart.measurableSet`.

**Lean excerpt**

```lean
theorem exists_arc_of_not_isPeakPoint {K : Set ℂ} [CompactSpace K] {x₀ : K}
    (hx : ¬ IsPeakPoint x₀) :
    ∃ α : C(I, ℂ), IsPathIn K α ∧ Function.Injective α ∧ α 1 = x₀ ∧ lengthIn α univ < ⊤
```

## Differences from the written proof

The proof of Proposition 3 does not use the flow of Dacorogna and Moser or the theorem of Skorokhod.

1. For a bounded continuous weight $`w\ge0`$ let $`d_w(y)`$ be the infimum of the integrals of $`w`$ along curves from $`x_0`$ to $`y`$. A mollification of $`d_w`$ is a test function for the divergence of $`X`$, and this gives $`\int d_w\,d\mu\le\int w\lvert X\rvert\,dA`$.
2. Nearly shortest curves, chosen measurably, give a random path that satisfies the bound for one weight up to a small error.
3. Separation of convex sets in $`\mathbb R^n`$ gives one random path for finitely many weights.
4. The theorem of Prokhorov gives one random path for all weights, and approximation of closed sets by continuous functions gives the bound for all Borel sets.

The random path is defined on a probability space that consists of pairs of a Lipschitz constant and a path. The written proof uses $`[0,1]`$ with Lebesgue measure. The statement of Theorem 1 does not prescribe the space.

## Not covered

The remarks under "Relation to earlier work" are not formalized. They include the statement that $`R(K)=C(K)`$ if every path of finite length in $`K`$ is constant, which uses Bishop's peak point criterion.

## Sources

* [Main theorems](../../lean/Conjectures/NonPeakPointsFinitePaths.lean)
* [The algebra, peak points and Gleason parts](../../lean/Conjectures/NonPeakPointsFinitePaths/Algebra.lean)
* [The vector field and Lemma 4](../../lean/Conjectures/NonPeakPointsFinitePaths/Field.lean)
* [Weighted distances](../../lean/Conjectures/NonPeakPointsFinitePaths/Distance.lean)
* [Transport along a field](../../lean/Conjectures/NonPeakPointsFinitePaths/Transport.lean)

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
