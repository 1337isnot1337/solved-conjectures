# Lean formalization of the sharp cap discrepancy estimate

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#3996](https://github.com/1337isnot1337/solved-conjectures/pull/3996).

The target is the theorem of the written proof on the two questions Erdős asks after (9) of *Problems and results on diophantine approximations* (1964). The Lean development proves (1), (2) and the stated consequences. It assumes no published theorem.

[Lean source](../../lean/Conjectures/SphericalCapDiscrepancy.lean), with submodules in [lean/Conjectures/SphericalCapDiscrepancy](../../lean/Conjectures/SphericalCapDiscrepancy). All names below are in the namespace `SphericalCapDiscrepancy`.

## Definitions

| Lean | Meaning |
| --- | --- |
| `S2` | the unit sphere of three-dimensional Euclidean space |
| `prodDist X y`, `Pmax X`, `Amin n` | the product of chord distances $`P_X(y)`$, its maximum $`P(X)`$, and the infimum $`A_n`$ over all ordered tuples, repetitions allowed |
| `capCount X u x` | the number of indices whose point satisfies $`\lvert x_i-u\rvert^2\le4x`$ |
| `disc X` | the supremum of the absolute difference between `capCount X u x` and $`nx`$ over $`u`$ and $`0\le x\le1`$ |
| `excess X u x` | the signed difference `capCount X u x` minus $`nx`$ |
| `Dsup n b`, `DsupInj n b` | the supremum of `disc X` over tuples with $`P(X)\le e^bA_n`$, and the same over tuples of distinct points |
| `Ulead n b` | $`(3bn^2/2)^{1/3}`$ |

`toSphere_cap` proves that the closed cap of parameter $`x`$ has mass $`x`$ times the total mass of the surface measure, so `disc` is the cap discrepancy of the written proof. `exists_Pmax_eq_Amin` and `Amin_pos` show that $`A_n`$ is attained and positive.

## Theorem and consequences

| Lean name | Statement |
| --- | --- |
| `spherical_cap_discrepancy` | (1): for every $`B\gt0`$ there is $`C\ge0`$ with `Dsup n b` within $`C\sqrt n`$ of `Ulead n b` for all $`n\ge1`$ and $`0\le b\le B`$ |
| `spherical_cap_discrepancy_injective` | the same for `DsupInj` when $`0\lt b\le B`$ |
| `excess_upper`, `disc_upper` | every admissible tuple has cap excess and discrepancy at most $`U_n(b)+C\sqrt n`$ |
| `excess_lower` | some admissible tuple, with distinct points when $`b\gt0`$, has a closed cap of excess at least $`U_n(b)-C\sqrt n`$ |
| `spherical_cap_discrepancy_asymptotic` | (2): if $`b_n\ge0`$, $`b_n=o(n)`$ and $`b_n\sqrt n\to\infty`$, the ratios of `Dsup n (b n)` and of `DsupInj n (b n)` to `Ulead n (b n)` tend to one |
| `fixed_ratio` | for $`R\gt1`$ the supremum over $`P(X)\le RA_n`$ is $`(3\log R/2)^{1/3}n^{2/3}`$ up to $`C\sqrt n`$ |
| `disc_minimizer`, `minimizer_isLittleO` | every tuple with $`P(X)=A_n`$ has discrepancy at most $`C\sqrt n`$, hence $`o(n)`$ |
| `iInf_Pmax_injective` | the infimum of $`P`$ over tuples of distinct points is $`A_n`$ |
| `disc_eq_sSup_excess` | the supremum of the signed excess equals `disc` |
| `disc_cube_le` | $`D(X)^3\le C(1+b)n^2`$ for every $`b\ge0`$ and every admissible tuple |
| `Dsup_isLittleO` | if $`b_n\ge0`$ and $`b_n=o(n)`$, then `Dsup n (b n)` is $`o(n)`$ |
| `Prove2Me.sharp_uniform_discrepancy` | the statement of the separate [formalization goal](../../integrations/prove2me/missions/erdos-spherical-cap-discrepancy), with its definitions |

**Lean excerpt**

```lean
theorem spherical_cap_discrepancy (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ b ∈ Icc (0 : ℝ) B, |Dsup n b - Ulead n b| ≤ C * √n
```

## Numbered steps of the written proof

The polynomial is used in homogeneous coordinates: `ws n p t φ` is the weighted value $`p_*(t,\phi)`$, so no separate point at infinity is needed.

| Display | Lean |
| --- | --- |
| (3) | `isGreatest_J`, with `Mn` defined from `Amin` |
| (4) | `Hp_nonneg`, and `integral_Hp_total` for the polynomial of a tuple |
| (5) | `circleAverage_log_norm_mul_sub`, `mean_log_lin` |
| (6) | `hasDerivWithinAt_G` |
| (7), (8) | `integral_Hf_ge`, `exists_interval_Hf` (the constant in (8) is $`2/3-100d`$ for $`d\le1/1000`$) |
| (9) | `local_comparison`, stated for every interval of length at most $`w/n`$ |
| (10) | `Mult`, `abs_twoSided_ρ₁_le` for the exponent $`3/2`$, stated for the two-sided multiplier; the one-sided case is a step of its proof |
| (11) to (14) | `norm_gfun_le`, `exists_estimate12`, `exists_estimate13` |
| (15), (16) | `change_of_radius_sharp`, `change_of_radius`, `integral_comp_Tfun_le` (one interval; the summation is inside `master`) |
| (17), (18) | `em_eq_exp`, `em_le_gauss_sharp`, `sum_grid_le`, `exists_grid_ge` |
| (19), (20) | `master`; (19) is a step of its proof |
| (21), (22) | `excess_estimates`, for excess at least $`K\sqrt n`$, and (22) for excess at most $`n/1000`$ |
| (23), (24) | `construction`; the error term in (24) is $`C(q/n+q^5/n^4)`$, which is no weaker |
| (25) | `norm_ws_le_of_low`, `norm_ws_le_of_high` |
| (26) | `construction` proves that the closed cap holds at least $`\lfloor n/2\rfloor+q`$ points |

## Not covered

Equation (26) states an exact count of zeros for every choice of phases. `construction` states the lower bound for one choice, which is all the theorem uses.

Wagner's two bounds for $`A_n`$ and his inequality between discrepancy and the $`L^1`$ norm of the potential are quoted in the written proof as earlier work. The argument does not use them and they are not formalized. The consequence $`D(X)\ll n^{2/3}(1+b)^{1/3}`$ is proved independently as `disc_cube_le`.

The written proof leaves open the sharp order at $`b=0`$ and whether a minimizing tuple can have distinct points. Neither is claimed here.
