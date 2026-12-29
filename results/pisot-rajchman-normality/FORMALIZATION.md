# Lean formalization of Rajchman measures and normality in Pisot bases

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3815) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The Lean development proves Theorems 1 and 2 of [the main proof](PROOF.md), together with the [product criterion](JOINT.md), the [conditional averages theorem](POWERS.md) and [both constructions](CLASSIFICATION.md). It assumes no theorem from the literature. The final statements are in the [main module](../../lean/Conjectures/PisotRajchmanNormality.lean), and the supporting modules are in [this folder](../../lean/Conjectures/PisotRajchmanNormality). All names below are in the namespace `PisotRajchmanNormality`.

## Definitions

- `greedy b x` is $`T_b x=bx-\lfloor bx\rfloor`$ for every real $`x`$. `parry b` is the Rényi–Parry probability on $`[0,1]`$, with density proportional to `parryDensity b`, that is $`\sum_{j\ge0}b^{-j}\mathbf 1_{[0,T_b^j1)}`$.
- `Equidistributes x P` says that the averages of $`f(x_n)`$ over $`1\le n\le N`$ tend to $`\int f\,dP`$ for every bounded continuous real function $`f`$. `IsNormal b x` is this property for the iterates $`T_b^n x`$ and `parry b`. The functions are defined on the whole line. The iterates with $`n\ge1`$ and the probability live on $`[0,1]`$, so this is the same as testing continuous functions on $`[0,1]`$.
- `greedySeq b y n` is the vector $`(T_{b_i}^n y_i)_i`$ and `parryPi b` is the product of the probabilities $`P_{b_i}`$.
- `IsPisot b` says that $`b\gt1`$ is integral over the integers and that every complex root of its rational minimal polynomial other than $`b`$ has modulus less than one.
- `IsSelfSimilar μ p r t` says that $`\mu`$ is a probability on the line with $`\mu=\sum_j p_j(S_j)_*\mu`$ for $`S_j(u)=r_ju+t_j`$, where $`0\lt|r_j|\lt1`$, $`p_j\gt0`$ and the weights sum to one. The maps may reverse orientation and overlap. Mathlib's class `NullSingletonClass μ` says that $`\mu`$ has no atoms.
- `IsRajchman μ` says that $`\int e^{2\pi\mathrm i tx}\,d\mu(x)\to0`$ as $`|t|\to\infty`$.
- `IsChange μ f` says that $`f`$ is $`C^1`$ on an open set containing the support and that its derivative is nonzero almost everywhere for $`\mu`$.

## Main theorems

- `joint_normality_tfae` is Theorem 1. For an atomless self-similar probability and finitely many distinct Pisot bases, three statements are equivalent: the condition at each base (Rajchman, or some irrational $`\log_{b_i}|r_j|`$); almost sure joint equidistribution of the greedy orbits for each family of changes of variables $`f_i`$; the same for each family of affine maps $`x\mapsto a_ix+c_i`$ with $`a_i\ne0`$. The null set may depend on the maps.
- `pointwise_normal` answers Problem 4.3 for one Pisot base. `simultaneous_normality` gives one full-measure set that works for the identity maps and every finite set of Pisot bases satisfying the condition.
- `isPisot_iff_universal` is Theorem 2. For real $`b\gt1`$, the base is Pisot if and only if every atomless Rajchman self-similar probability is pointwise normal in base $`b`$.
- `exists_counterexample` takes a base $`b\gt1`$ that is not Pisot and $`0\lt d\lt1`$. It gives an atomless Rajchman self-similar probability with one common ratio in $`(0,1)`$, pairwise disjoint images of the support, and dimension greater than $`d`$. All orbits of points of the support stay at or below one $`c\lt1`$ with $`P_b((c,1])\gt0`$, and no point of the support is normal in base $`b`$. The dimension of the law, `lawDim`, is the infimum of the Hausdorff dimensions of its full-measure sets, and it equals the dimension of the support.
- `golden_joint_normality` and `not_isPisot_sqrt_two` cover the two examples in the introduction. The first is the joint statement for the golden ratio and its square. The second makes `exists_counterexample` apply to $`\sqrt2`$, and `sqrt_two_counterexample` states the result. As checks of the definitions, every integer $`n\ge2`$ is a Pisot number (`isPisot_natCast`), and its invariant probability is Lebesgue measure on $`[0,1]`$ (`parry_natCast`).

**Lean excerpt**

```lean
theorem isPisot_iff_universal {b : ℝ} (hb : 1 < b) :
    IsPisot b ↔ ∀ (m : ℕ) (μ : Measure ℝ) (p r t : Fin m → ℝ), IsSelfSimilar μ p r t →
      NullSingletonClass μ → IsRajchman μ → ∀ᵐ x ∂μ, IsNormal b x
```

## Supporting theorems

- **The product criterion.** `product_criterion` proves that the greedy vectors equidistribute for $`\bigotimes_iP_{b_i}`$ if and only if the vectors $`(b_i^ny_iv(b_i)\bmod1)_i`$ equidistribute for Haar probability. The bases need not be distinct. `trace_decomposition` is the decomposition with a contracting transverse error. `greedySeq_fract_iff` allows the starting points to be replaced by their fractional parts, and `powers_of_greedy` is the scalar consequence.
- **The invariant probabilities.** `mixing_prodGreedy`, `ergodic_prodGreedy` and `eq_parryPi` give mixing, ergodicity and uniqueness among absolutely continuous invariant probabilities for the product of the greedy maps, for all real bases greater than one.
- **The conditional averages theorem.** `powers_average` is formula (1) of that page. `ae_equidistributes_over` is the overshoot law (5), and `tendsto_average_ft_sq` is the vanishing mean square of the Fourier transform of an atomless probability. `lacunary_equidistributes` is the final consequence for lacunary frequencies in the Rajchman case.
- **The affine converse.** `exists_bad_scale` gives the scale $`a\gt0`$ and both positive-measure assertions about $`a(x-y)`$. `IsSelfSimilar.exists_blocks` finds a large Fourier coefficient in every block of $`L`$ consecutive exponents, and `liminf_ft_sq` deduces formula (1) of that page from it. `IsSelfSimilar.exists_liminf` combines the two. `ae_scalar_normal` proves that almost every scalar image of a fixed atomless probability is pointwise normal, for every base greater than one.
- **The counterexamples.** `exists_pow_not_isPisot` finds arbitrarily large exponents $`q`$ for which $`b^q`$ is not Pisot when $`b\gt1`$ is not Pisot. `mem_full_iff` identifies the finite set `full b n` with the left end points of the full cylinders of length $`n`$, and `le_card_full` is the bound $`F_n\ge b^n/(n+1)`$. `Separated.dim_eq` computes the dimension $`\log M/\log(1/\rho)`$ of the law and of its support for $`M`$ separated maps of ratio $`\rho`$.

## Differences from the written proof

- The written proof cites Brémont's theorem for the Fourier decay of the counterexamples. All their ratios are equal, and `isRajchman_of_not_isPisot` proves this case directly: for maps $`u\mapsto u/\beta+t_j`$ with $`\beta\gt1`$ and not all $`t_j`$ equal, the law is Rajchman unless $`\beta`$ is Pisot. Brémont's theorem for unequal ratios is not formalized and is not used.
- That case uses `isPisot_of_summable`, Pisot's theorem that $`\beta\gt1`$ is a Pisot number if the distances of $`\lambda\beta^n`$ to some integers are square summable for a real $`\lambda\ne0`$. It is proved here with Hankel determinants.
- Mixing is proved from a renewal equation for the greedy map instead of the triviality of the tail. That triviality is not a separate Lean statement.
- The other cited papers are used in the written text for attribution. Their more general theorems are not formalized.
