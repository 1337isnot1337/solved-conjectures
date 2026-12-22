# Lean verification

**Complete for the four stated results.** The module [`CurgusMascioniExtremizer`](../../lean/Conjectures/CurgusMascioniExtremizer.lean) proves general attainment, the limiting value at infinity, the quadratic nonuniqueness example and the cubic example of the [written proof](PROOF.md). No step is assumed.

The problem was posed by Branko Ćurgus and Vania Mascioni in [Example 12.3, p. 21 of their preprint](https://faculty.curgus.wwu.edu/Papers/RootsOperFinal.pdf#page=21). Their Example 12.2 gives the related quadratic root formula. The repo credits Cinna Davis for the written resolution and does not claim exclusive priority.

## Definitions

- `differential a f` is the operator $`T=\sum_{j=0}^n a_jD^j`$ applied to a complex polynomial `f`, for `a : Fin (n + 1) → ℂ`.
- `bottleneck f g` is the infimum, over all enumerations of the two root multisets by `Fin f.natDegree`, of the largest distance between roots with the same index. For polynomials of the same positive degree, `bottleneck_le_iff` identifies it with the minimum over bijections between any two given enumerations.
- `maxShift T n` is the supremum of `bottleneck f (T f)` over the polynomials with $`1\le\deg f\le n`$.
- `diameter f` is the diameter of the set of roots of `f`.

Suprema are taken in the real numbers, where Lean gives an unbounded set the value 0. `maxShift_isGreatest` proves that, for $`a_0\ne0`$ and degree bound at least 1, the set in `maxShift` has a greatest element and that `maxShift` is that element. In particular the set is bounded.

## Theorems

**Lean excerpt**

```lean
theorem attainment (n : ℕ) (_hn : 1 ≤ n) (a : Fin (n + 1) → ℂ) (_ha : a 0 ≠ 0) :
    ∃ f : ℂ[X], 0 < f.natDegree ∧ f.natDegree ≤ n ∧
      bottleneck f (differential a f) = maxShift (differential a) n

theorem loss_at_infinity (n : ℕ) (_hn : 2 ≤ n) (a : Fin (n + 1) → ℂ) (_ha : a 0 ≠ 0) :
    Tendsto (fun R : ℝ => sSup
      {d : ℝ | ∃ f : ℂ[X], f.natDegree = n ∧ R ≤ diameter f ∧
        d = bottleneck f (differential a f)}) atTop
      (𝓝 (maxShift (differential a) (n - 1)))

theorem quadratic_nonuniqueness :
    let T := differential (n := 2) ![(1 : ℂ), 0, 1 / 2]
    maxShift T 2 = 1 ∧
    ∀ w ∈ Set.Icc (0 : ℝ) 1,
      let f : ℂ[X] := X ^ 2 - C (w : ℂ)
      bottleneck f (T f) = 1 ∧ diameter f = 2 * Real.sqrt w

theorem cubic_example :
    let T := differential (n := 3) ![(1 : ℂ), 2 / 3, 2 / 9, -4 / 27]
    maxShift T 3 = 2 ∧
    ∀ f : ℂ[X], 0 < f.natDegree → f.natDegree ≤ 3 →
      (bottleneck f (T f) = 2 ↔ ∃ c b : ℂ, c ≠ 0 ∧
        f = C c * ((X - C b - 1) ^ 2 * (X - C b + 1)))
```

- `attainment`: for every $`n\ge1`$ and every operator with $`a_0\ne0`$, some polynomial of degree between 1 and $`n`$ attains the supremum.
- `loss_at_infinity`: for every $`n\ge2`$ and every operator with $`a_0\ne0`$, the supremum over polynomials of degree exactly $`n`$ with root diameter at least $`R`$ tends, as $`R\to\infty`$, to the optimum over degrees between 1 and $`n-1`$.
- `quadratic_nonuniqueness`: for $`T=I+\tfrac12D^2`$ the optimum over degrees 1 and 2 is 1. Every $`X^2-w`$ with $`0\le w\le1`$ attains it and has root diameter $`2\sqrt w`$. Translation, Euclidean isometries of the roots and nonzero scalar multiples preserve the diameter, so different values of $`w`$ give inequivalent extremizers.
- `cubic_example`: for $`T=I+\tfrac23D+\tfrac29D^2-\tfrac4{27}D^3`$ the optimum over degrees 1 to 3 is 2. The extremizers are exactly the polynomials $`c(X-b-1)^2(X-b+1)`$ with $`c\ne0`$.

## Differences from the written proof

- Limits are taken along an ultrafilter instead of subsequences. Rouché's theorem is not used. `limit_eq` recovers the roots of a coefficientwise limit, with multiplicity, by dividing each linear factor whose root tends to infinity by minus that root.
- Formula (1) of the written proof is not stated as one theorem. Its two halves are `exists_matching`, which glues matchings of the clusters, and `cluster_le`, which restricts a matching to one cluster.
- The cubic lemma is not stated as a separate theorem. For $`F`$ and $`F-4`$, `cubic_far` determines the root triples when two roots of one are each at distance at least 2 from two roots of the other. `cubic_matching` then works directly with the roots of $`F-4`$ shifted by $`-1`$, which is what the operator needs: either some bijection from the roots of $`F`$ to these has all distances below 3, or the roots of $`F`$ are $`z-1,z-1,z-4`$ for some $`z`$. The case $`F-c`$ with a general constant $`c`$ is not formalized.
- The remark that a strict jump between consecutive optima forces maximizing sequences to have bounded root diameter, and to converge to an extremizer after normalization along a subsequence, is not formalized.

## Sources of the code

- The quadratic example imports [`CurgusMascioniQuadratic`](../../lean/Conjectures/CurgusMascioniQuadratic.lean). For the operator `I + D²/2` that module gives the root multisets of each quadratic and its image with a permutation of cost at most 1 (`arbitrary_quadratic_root_bound`), the case of degree one (`operator_linear_unchanged`), and the exact costs for `X² − s` with `s ∈ [0,1]` (`interval_root_extremizers`). Its theorem `no_isometric_relabelling` also rules out directly a Euclidean isometry between the root pairs for different parameters.
- The coefficientwise limit lemmas, the scaling of far factors and the recentring of products are adapted from the maintainer's module `CurgusMascioniLocalPolynomial` on the `research` branch (`CoeffTendsto` and its lemmas, `normalize_product`, `recenter_product`). The limit lemmas are restated for arbitrary filters, and the scaling is stated along an ultrafilter.

## Reproduction

Use the repository's pinned Lean 4.35.0 and Mathlib.

```sh
cd lean
lake build Conjectures.CurgusMascioniExtremizer
lake env leanchecker Conjectures.CurgusMascioniExtremizer
```

The build and the kernel replay passed. The four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

For `CurgusMascioniQuadratic` alone, an earlier strict build, an audit of all 50 owned declarations (42 theorems) with eight named endpoints, and a kernel replay passed. [Exact scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/curgus-mascioni-frechet/verification/lean-receipt.json).
