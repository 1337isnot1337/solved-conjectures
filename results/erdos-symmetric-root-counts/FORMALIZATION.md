# Lean formalization of the symmetric root count

The statements formalized here are those of [the short proof](PROOF.md) and [the sharp estimates](SHARP.md). The main module is [ErdosSymmetricRootCounts.lean](../../lean/Conjectures/ErdosSymmetricRootCounts.lean), with its parts in [the module directory](../../lean/Conjectures/ErdosSymmetricRootCounts/). All declarations are in the namespace `ErdosSymmetricRootCounts`.

The positive answer to the combined-count question, the counterexample under omitted scales and the two-sided estimates of order $`1`$, $`R^{-1/2}`$ and $`R^{-1/2}e^{-K(d)R}`$ are proved. Several intermediate formulas of the construction above density one are proved only as one-sided bounds or not at all. They are listed at the end.

## Definitions

`intervalNorm P` is $`\sup_{x\in[-1,1]}\lvert P(x)\rvert`$ for a complex polynomial `P`. `windowCount P n θ t` counts the real roots, with multiplicity, in the closed interval between $`\cos(\theta-t/n)`$ and $`\cos(\theta+t/n)`$. `HasCombinedCount P n θ d t₁ R` says that this count exceeds $`2dt/\pi`$ for every $`t_1\lt t\lt R`$. `clippedCount` intersects the angular window with $`[0,\pi]`$ first. `liftCount` counts the roots of the form $`\cos(\theta+s/n)`$ with $`\lvert s\rvert\le t`$.

`rate d` is $`K(d)=(2d/\pi)\log\cot(\pi/(4d))`$, and `rate_eq_arcosh` gives the form $`(2d/\pi)\,\mathrm{arcosh}\,\csc(\pi/(2d))`$ for $`d\ge 1`$. `peakScale d R` is $`1`$ for $`d\lt 1`$ and $`e^{-K(d)R}/\sqrt R`$ otherwise. `Literal`, `Fitting` and `Clipped` are the three endpoint conventions, and `IsConvention` says that a condition is one of them. `peakSup A n` is the supremum of $`\lvert P(\cos\theta)\rvert/\lVert P\rVert`$ over nonzero `P` of degree at most `n` and $`0\lt\theta\lt\pi`$ with `A P θ`. It is $`0`$ for an empty class.

## The answer to Erdős

- `norm_eval_le_of_liftCount`: for $`n\ge 1`$, $`P\ne 0`$ of degree at most $`n`$ and $`0\lt t_1\lt R`$, the count of angular preimages at every scale gives

```math
\lvert P(\cos\theta)\rvert\le \exp\left(\frac{2}{\pi}\left(dt_1-(d-1)R\right)\right)\,\lVert P\rVert .
```

  `norm_eval_le_of_combinedCount` is the same under the literal count.
- `norm_eval_lt_of_combinedCount` and `norm_eval_lt_of_clippedCount`: if $`d\gt 1`$, $`0\lt\eta\lt 1`$ and $`R\gt (dt_1+(\pi/2)\log(1/\eta))/(d-1)`$, then $`\lvert P(\cos\theta)\rvert\lt\eta\lVert P\rVert`$.
- `both_endpoints_fit`: if $`R/\min(\theta,\pi-\theta)\le n`$, both angular endpoints lie in $`[0,\pi]`$ for every $`0\le t\lt R`$.
- `combined_root_count`: for $`t_1,c_1\gt 0`$ there are $`t_2\gt t_1`$ and $`n_0`$ giving the half bound for every polynomial of degree $`n\gt n_0`$. It is stated in the same words as the prove2me goal `erdos-combined-root-count`.
- `eval_eq_zero_of_count_from_zero`: with $`t_1=0`$ and $`d\ge 0`$ the center is a root.
- `omission_counterexample`: for $`P=T_n`$, $`\theta=\pi-3\pi/(10n)`$, $`t_1=\pi/4`$, $`d=6/5`$ and every $`R\gt\pi/4`$: the positive endpoint is in range exactly for $`t\le 3\pi/10`$. On those scales both endpoints are in range and the count holds. The value at the center exceeds half the norm.

## The extremum

- `sharp_peakSup`: for $`d,t_1\gt 0`$ there are $`c,C\gt 0`$ and $`R_0\gt t_1`$ such that for all $`R\ge R_0`$, every $`n`$ with $`R\sqrt R\le n`$ and each of the three conventions,

```math
c\cdot\texttt{peakScale}(d,R)\le \texttt{peakSup}\le C\cdot\texttt{peakScale}(d,R).
```

- `peakSup_le`: for every $`n\ge 1`$, $`d\ge 1`$, $`0\lt t_1\lt R`$ and each convention,

```math
\texttt{peakSup}\le\sqrt{\frac{t_1+\pi/(2d)}{R}}\;e^{\,dt_1-K(d)R}.
```

  `upper_bound` is the underlying inequality for one polynomial. `peakSup_le_one` covers all densities.
- `sharp_examples`: for large $`R`$ and every $`n`$ with $`R\sqrt R\le n`$ there is a set `S` of exactly $`n`$ points of $`(-1,1)`$. The monic polynomial with these roots meets the count at center $`0`$, with more than $`2dt/\pi`$ roots strictly inside each window, and its central value has the stated order.
- `sharp_peak_order`: one statement with the upper bound for all $`n\ge 1`$ and, for $`R\sqrt R\le n`$, a real monic example of exact degree $`n`$ with distinct roots in $`(-1,1)`$. It is stated in the same words as the prove2me goal `erdos-polynomial-peak-order`.

## Intermediate statements

Upper bound: `norm_angular_le` is $`\lvert P(\cos(\theta+z/n))\rvert\le e^{\lvert\mathrm{Im}\,z\rvert}\lVert P\rVert`$. `log_le_integral_rounding` is the rounding term $`\tfrac12\log\big(R/(t_1+1/\kappa)\big)\le\int_{t_1}^R(1-\{\kappa t\})\,dt/t`$.

Small $`t_1`$ and small density: `norm_eval_le_exp_mul` gives $`\lvert P(\cos\theta)\rvert\le e\,t_1\lVert P\rVert`$, and `norm_eval_lt_half_of_small` the half bound for $`t_1\lt 1/(2e)`$. `chebyshev_qualifies` shows that for $`0\le d\lt 1`$, $`t_1\ge\pi/(2(1-d))`$, even $`n`$ and $`R\le n\pi/2`$ the polynomial $`T_n`$ itself has ratio one. `norm_deriv_angular_le` and `norm_derivative_le` are $`\lvert F'\rvert\le e\lVert Q\rVert`$ on the real axis and $`\lvert Q'\rvert\le 2en\lVert Q\rVert`$ on $`[-1/2,1/2]`$. `example_below` is the construction below density one.

Critical density: `mixed_bounds` gives $`2^{2h}\prod\le 4`$ on $`[-1,1]`$ and $`\lvert Q(0)\rvert^2=2m\varepsilon^2`$ with $`m=2h+1`$. `mixed_bound_neg` is the sharper bound $`1+m\varepsilon`$ for $`x\lt 0`$. `example_critical` is the construction.

Above density one:

- `Par.mass` and `Par.upot_eq`: the mass of the outer density, and the potential is constant on $`[b,1]`.
- `Par.mden_bounds`: two-sided bounds for the outer density.
- `Par.deficit_ge` and `Par.deficit_zero_le`: a lower bound for the deficit of the potential below $`b`$ and an upper bound for the deficit at the center.
- `integral_profile`: $`\int_0^1 H=2\sin\gamma\,\log\cot(\gamma/2)`$, and `artanh_cos` is $`\mathrm{artanh}(\cos\gamma)=\log\cot(\gamma/2)`$.
- `Dens.mass_ge`, `Dens.mass_le` and `exists_discretization`: cell masses, and the existence of increasing points in $`(b,1)`$ that replace the outer density with a uniformly bounded error. `nested_cell_ratio` compares the masses of nested cells.
- `psum_lg_far`, `psum_lg_near` and `psum_lg_zero`: the three error estimates for the middle roots.
- `example_super`: the construction.

## Not covered

- The measure $`\mu`$ is not defined as a measure, and the Cauchy transform of the arcsine law and the principal-value formula for $`U'`$ are not stated. The Lean proof obtains the potential by integrating Poisson kernels against the logarithm.
- The equality $`V_*-V(0)=K(d)R+O_d(1)`$ is proved only as the upper bound needed for the example. The bounds $`V_*-V(x)\ge c_dR`$ on the middle interval and $`V\le V_*+O_d(1)`$ on $`[-1,1]`$ occur inside the proof of `example_super`, not as named statements. That $`V_*`$ is the exact maximum, the integral formula for $`V_*-V(r)`$ and the monotonicity of $`U`$ are not proved.
- The comparisons with the literature, including Slepian's prolate matrix and Fourier extensions, are not formalized.
