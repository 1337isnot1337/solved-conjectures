# Lean formalization of the barrier height theorems

Both theorems of this package are formalized, for the [prime-factor heights](PRIME-FACTORS.md) and for the [divisor heights](DIVISORS.md). No published theorem is assumed: every ingredient is proved in this collection or in Mathlib.

There are two root modules. [PrimeFactors.lean](../../lean/Conjectures/ErdosBarrierHeights/PrimeFactors.lean) has the results for the numbers of prime factors, and [ErdosBarrierHeights.lean](../../lean/Conjectures/ErdosBarrierHeights.lean) has the divisor results. Neither imports the other, because one file with both imports exceeds the package memory limit. Both are registered in the package. All declarations are in the namespace `ErdosBarrierHeights`.

## Definitions

- `barrierHeight f n` is the maximum of $`f(n-h)-h`$ over $`1\le h\lt n`$. `barrierHeight_isGreatest` and `barrierHeight_isGreatest_source` check it against the displayed maximum and against Erdős's form with $`m=n-h`$.
- `barrierLoc f n` is the smallest $`h`$ attaining the maximum.
- `IsUniqueMaximizer f n h` says that the maximum is attained at $`h`$ and nowhere else.
- `DensityOne P` says that the proportion of $`n\le X`$ failing `P` tends to zero. `TendstoInDensity` and `TendstoAtTopInDensity` are convergence to a real number and divergence to infinity in natural density. The lemmas `TendstoInDensity.exists_set` and `TendstoAtTopInDensity.exists_set` turn them into ordinary limits along one set of density one.
- `barrierRoot L`, `barrierScale L` and `barrierCenter L` are $`u_L`$, $`a`$ and $`b`$. `existsUnique_root` proves that the root exists and is unique, and `barrierRoot_div_sqrt_log_tendsto` proves $`u_L\sim\sqrt{\log L}`$.
- `DivisorLike b C f` is the hypothesis of the divisor theorem: $`f`$ is nonnegative and multiplicative, $`f(1)=1`$, $`f(p)=b`$ at every prime, and $`b\le f(p^j)\le C(j+1)^C`$ for $`j\ge1`$.
- `alphaRoot b`, `tailExp b`, `kappa b` and `betaExp b` are $`\alpha`$, $`r`$, $`\kappa`$ and $`\beta`$.

## Numbers of prime factors

- `barrier_joint_limit` is equation (1). For $`n`$ uniform on the integers from 2 to $`X`$, the two scaled heights, the two scaled locations and the scaled crossing count converge jointly in distribution to $`(G,E,G,E,Z)`$.
- `barrierLimitLaw_spec` identifies the limit. The three variables are independent, $`G`$ is standard Gumbel, $`E`$ is exponential of mean one, and $`Z`$ is centered Gaussian with variance $`\pi^{-1/2}`$.
- `barrier_joint_tail` states the law of one height and its location with distribution functions. For real $`x`$ and $`s\ge0`$, the proportion of $`n`$ with scaled height at most $`x`$ and scaled location above $`s`$ tends to $`e^{-e^{-x}}e^{-s}`$, for both functions.
- `common_unique_maximizer` says that, with probability tending to one, a single integer is the unique maximizer for both functions.
- `barrier_normalization` is equation (2), for both functions.
- `printed_product_tendsto_zero` and `printed_quotient_tendsto_atTop` treat the two groupings of the printed normalization. Their limits in density are zero and infinity.

The Lean proof of (1) keeps the comparison with independent Poisson variables but not every step of the written one. The comparison is reused from the Pomerance–Sárközy modules as a statement about laws and exceptional events. Displays (3) and (4), which put the same comparison on one probability space, are therefore not stated separately. The Poisson point process of Section 3 is replaced by a lower bound for the law of the winner on open sets, obtained from the local limit theorem. The other numbered displays are `mean_le_euler_product` for (5), `distant_event_tendsto` for (6), `poisson_threshold_uniform` for (7) and `poisson_far_tail` for (8). In (5) the local series are assumed to converge, since otherwise the bound is infinite. In (6) the integer $`n`$ is uniform on the window from $`\lceil\sqrt X\rceil`$ to $`X`$, and the theorem states the limit zero without the intermediate bound.

## Divisor heights

The main theorem is equation (2) of the divisor note, in the generality stated there.

**Lean excerpt**

```lean
theorem divisor_height_order (hb : 1 < b) (hf : DivisorLike b C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ X : ℕ in atTop,
      1 - ε < (((Icc 2 X).filter fun n =>
        c₁ * (Real.log X ^ kappa b * Real.log (Real.log X) ^ (-betaExp b)) ≤ barrierHeight f n ∧
        barrierHeight f n ≤ c₂ * (Real.log X ^ kappa b * Real.log (Real.log X) ^ (-betaExp b))).card :
          ℝ) / (Icc 2 X).card
```

- `exponents_spec` is equation (1): the root exists and is unique, $`r\gt1`$, and $`\alpha-1=(r-1)\kappa`$.
- `divisorLike_divisors` and `divisorLike_shifted` check the hypotheses for the divisor function and for the multiplicative function with values $`s+j`$ at $`p^j`$, where $`s\gt0`$.
- `divisor_height_density` and `divisor_function_height_density` say that the height tends to infinity in natural density, in general and for the divisor function.
- `divisor_log_height_tight` says that $`\log H_f(n)`$ differs from $`\kappa\log\log n-\beta\log\log\log n`$ by a quantity bounded in probability, for $`n`$ uniform on the integers from 3 to $`X`$.
- `kappa_two_approx` and `betaExp_two_approx` prove the decimal values $`\kappa\approx2.988206`$ and $`\beta\approx0.451245`$ for the divisor function, each with error at most $`10^{-6}`$.

The numbered inequalities of the proof are also formalized. They are `divisor_tail` for (3), `divisor_upper_rate` for (4), `sieve_sharp` for (5) and `success_moments` for (6). The sieve bound allows any fixed number of excluded classes per prime. Its error is a relative error together with a fixed power of the sieving limit. The moment bounds (6) are stated as sums over $`N\lt n\le X`$, which are $`X`$ times the probabilities in the text.

The lower bound follows the elementary proof in Sections 2–4 of the note. The alternative deduction from Goudout's theorem is not formalized.

## Scope

The questions listed as open in the [result page](README.md) are not addressed: divergence of the divisor height along every sequence of integers, the existence of infinitely many barriers, and the conjectures of Erdős #679.
