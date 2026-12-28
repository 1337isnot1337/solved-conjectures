# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3154) with Claude Sonnet 5.6. The [Lean module](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/BollobasErdosFixedIrrational.lean) uses the namespace `BollobasErdosFixedIrrational`. It covers the written results of sections 1 to 7 of the [proof](PROOF.md). The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. No published theorem is assumed: the differencing estimate, the equidistribution of the pair of phases and the overlap formula are proved in the file.

## Definitions

- `BelowThreshold α d i j` is $`\{\alpha(i-j)^2\}\lt d`$ for natural numbers $`i,j`$.
- `simultaneous α d p i j` is the set of $`t\in\{1,\ldots,p\}`$ passing the test with both $`i`$ and $`j`$ (the count of Remark 2), `codegree` removes $`i,j`$ from it, and `shortPaths` adds the edge indicator.
- `graph α d p` is the `SimpleGraph` on $`\{1,\ldots,p\}`$. `ncard_neighborSet`, `ncard_commonNeighbors` and `ncard_paths` identify `degree`, `codegree` and `shortPaths` with the degree, the number of common neighbors and the number of paths of length at most two of distinct vertices. `ncard_simultaneous_eq` shows that the count of Remark 2 is $`C_p(i,j)+2a_{ij}`$.
- `halfPeriodBias d` is $`A(d)`$, `F d y` is $`F_d(y)`$, `g d y` is $`g_d(y)`$, and `e x` is $`E(x)`$.

## The main statements

**Lean excerpt**

```lean
theorem codegree_deviations_and_short_paths :
    (∀ α d c : ℝ, Irrational α → 0 < d → d < 1 → 1 < c →
      0 < halfPeriodBias d ∧
      ∀ η : ℝ, 0 < η →
        (HasArbitrarilyLargePairs c fun _ p i j =>
          AllThreeRatesSatisfy α d p i j fun x => x < d ^ 2 - 2 * halfPeriodBias d / 5 + η) ∧
        (HasArbitrarilyLargePairs c fun _ p i j =>
          AllThreeRatesSatisfy α d p i j fun x => d ^ 2 + 2 * halfPeriodBias d / 5 - η < x)) ∧
    ∀ c : ℝ, 1 < c → c < (3 + Real.sqrt 5) / 2 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ 1 / Real.sqrt c + ε₀ < 1 ∧
      ∀ α : ℝ, Irrational α →
        HasArbitrarilyLargePairs c fun k p i j =>
          ∀ d : ℝ, d ≤ 1 / Real.sqrt c + ε₀ → shortPaths α d p i j < k
```

`HasArbitrarilyLargePairs c P` says that for every $`K`$ there are $`k\gt K`$, $`p=\lfloor ck\rfloor\gt k`$ and $`1\le i\lt j\le p`$ with `P k p i j`. With the definitions of the [mission statement](../../integrations/prove2me/missions/bollobas-erdos-fixed-irrational/goal.lean), which are the same as those here, this theorem proves that statement.

- `theorem_one` is Theorem 1 in the $`\liminf`$ and $`\limsup`$ form of (1), for each of the three counts.
- `table_same_differences` is the table of section 3: one sequence of differences serves both orders for every $`d`$ and $`c`$, with the sign fixed by the parity of $`aq`$. `two_orders` states the two resulting limits.
- `weyl_Icc`, `sum_e_int`, `exceptional_partners`, `corollary_moving`, `corollary_graph`, `half_threshold` and `fract_sq_inj` cover further remarks of the written pages.
- `corollary` is the Corollary for every $`c\gt 1`$ with the explicit slack $`\epsilon_0(c)=\min(d_0,1-d_0)^2/100`$. Its conclusion holds for all $`d\le d_0+\epsilon_0(c)`$, including nonpositive $`d`$.
- `dense_threshold`: for fixed $`(1+1/c)/2\lt d\lt 1`$ every pair has more than $`k`$ common neighbors once $`k`$ is large.

## The other sections

In the following, $`\alpha_p`$ tends to an irrational number, as in Proposition 2. Uniformity in the threshold is over $`0\le d\le 1`$.

| Written claim | Lean theorem |
| --- | --- |
| Overlap formula (3) and vanishing integral | `overlap_eq` (for $`0\lt d\lt 1`$), `integral_g` |
| Estimate (5), uniform in the linear coefficient, with the sum over $`0\le t\lt p`$ | `weyl` |
| Proposition 2: formula (4) | `simultaneous_estimate`, `codegree_estimate` |
| Proposition 2: degrees and edge count | `degree_estimate`, `edge_count` |
| Fourier series of $`F_d`$ and formula (8) | `overlap_hasSum`, `formula_eight` |
| The bound on the geometric mean $`D_p`$ (stated for the sum) | `norm_sum_e_le` |
| Each fixed difference gives $`d^2`$ | `fixed_difference` |
| Proposition 3: only $`o(p)`$ exceptional differences | `exceptional_differences` |
| Proposition 3: jumbledness (9) with $`\lambda_p=o(p)`$ | `jumbled`, `jumbled_uniform` |
| Proposition 4: varying irrational parameters | `varying_parameters` |
| The path property at $`d=c^{-1/2}+\epsilon\lt 1`$ for those parameters | `varying_parameters_paths` |
| Section 7: the two printed bounds fail | `not_upper_bound`, `not_two_sided_bound` |

The proof of jumbledness bounds the quadratic form by the Cauchy–Schwarz inequality and the row sums of the square of the centered adjacency matrix, without using operator norms.

## Not covered

The historical attributions, and the deductions from earlier approximation theorems described in the [review](REVIEW.md), are not formalized. Section 7 is formalized only as the failure of the two inequalities; nothing is said about the cited articles themselves.
