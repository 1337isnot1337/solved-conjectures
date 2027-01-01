# Lean formalization of the partial cube profiles

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4024](https://github.com/1337isnot1337/solved-conjectures/pull/4024) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/PROOF.md).

The Lean development proves Theorems 1 and 2 of the [written proof](PROOF.md), its formulas (1) and (7) to (14), and the further statements of the README listed below. No theorem has an unproved hypothesis, and no published result is assumed. The namespace is `PartialCubeProfiles`, and the dimension satisfies $`d\ge3`$ throughout.

## What the definitions model

* `W d` is the product law of independent uniform steps in the $`2d`$ signed coordinate directions. `pos ω n` is the position after $`n`$ steps, and `rad d n` is $`R_n=(\log n)^{1/(d-2)}`$.
* `Prof h D b` says that $`h\ge0`$ is measurable and lies in $`L^{2d/(d-2)}`$, has a square integrable weak gradient with $`\int|\nabla h|^2\le D`$, and satisfies $`\int h^2\le b`$. The bound $`b`$ may be infinite.
* `Pat d` is the set of finitely supported patterns with values in $`\mathbb Q_{\ge0}\cup\{\infty\}`$, and `cap V` is the constant $`c(V)`$.
* `gam r z ω i N` is the joint statistic $`\Gamma_r(z,\{i+1,\ldots,i+N\})`$ as a function of the coordinate (the occupation measure or a pattern) and of a continuous test function of compact support. `prof h` is $`\mathcal P(h)`$. The topology is pointwise convergence, which is product vague convergence.
* `LimitSet S T` records all parts of (1): $`T`$ is compact, every sequence of choices has a convergent subsequence, all limits lie in $`T`$, and every neighbourhood of every point of $`T`$ is met by $`S_n`$ for all large $`n`$. It also contains convergence in Hausdorff distance after any map to a metric space that is continuous on a set containing $`T`$ and $`S_n`$ for all large $`n`$.
* `Qual ω p b n l z i j` says that $`1\le i\le j\le n`$, that the number of times from $`i`$ to $`j`$ is at most $`bR_n^d`$, and that the walk visits at least the fraction $`p`$ of the cube with centre $`z`$ and radius $`l`$ at these times. `Dn ω p b n` is the largest such radius.
* `Ip p t` is the cost $`I_p(t)`$ of (9), `Ca d p b a` is $`C_{p,b}(a)`$, `rho d p b` is $`\rho(p,b)`$ and `Hpb d p b` is $`H_{p,b}`$.
* `ilc K w` is the law of the visits to the finite set $`K`$ by random interlacements at level $`w`$. It is defined by a Poisson number of independent walks that start in $`K`$ with the weights $`e_K`$.

## Theorem 1 and the local law

* `limit_set` is Theorem 1. Almost surely, for all $`0\lt b\le\infty`$ simultaneously, the statistics of all intervals of length at most $`bR_n^d`$ have the limit set (1). The same is proved for the intervals of length exactly $`\lfloor bR_n^d\rfloor`$ when $`b`$ is finite, and for the whole path when $`b=\infty`$.
* `fixed_upper` and `fixed_lower` are the bounds (7) and (8) at a fixed centre for finite times. `fixed_upper_top` and `fixed_lower_top` are the same bounds for the whole infinite path.
* `ks_mul_gg` gives $`c=1/g`$ for a single visit, so the density of distinct sites is $`1-e^{-h^2/g}`$.
* `local_law`, `last_exit` and `ilc_laplace` give the description by walks. The visits under `ilc K w` have the Laplace transform $`e^{-wc(V)}`$.
* `patt_lim` and `region_lim` say that the spatial average of every bounded function of the counts on a finite set $`K`$ converges to the average over $`y`$ of its mean under `ilc K (h y ^ 2)`. The average has a continuous weight of compact support in the first theorem, and is taken over a bounded region with null boundary in the second. Both assume that the joint statistics converge to $`\mathcal P(h)`$, as they do along the sequences of Theorem 1.

## The cost of one cube

* `exists_min`, `min_unique`, `min_cov`, `tz_lt`, `Ip_top` and `Ip_cont` contain §6.1: existence and uniqueness of the minimiser, exact coverage, the strict lower bound $`-2^dg\log(1-p)`$ for its mass, the exact range where the cost is infinite, and joint continuity.
* `fixed_cube` is (10), and `fixed_cube_profile` is the conditional limit given that event, with an exponential bound. For $`t=\infty`$, `fixed_cube_profile_top` states it for the statistics of the whole path.
* `euler`, `mini_potential`, `cost_top_iff`, `mass_used` and `mass_lt_top_iff` contain §6.3: the Euler equation, the Newton potential, positivity and comparison with $`|x|^{2-d}`$ at infinity, the mass $`t_*`$ from which the constraint has no effect, the strict decrease of the cost below it, and $`t_*\lt\infty`$ exactly for $`d\ge5`$.

## Theorem 2 and the count of centres

* `exists_rho`, `rho_iff` and `rho_unique` contain (11). The equation $`C_{p,b}(\rho)=1`$ has exactly one solution $`\rho\gt0`$, it is the largest radius at which the constraints can be met, and the profile there is unique. `rho_energy` says that this profile uses all the energy.
* `largest_cubes` is Theorem 2 with (12) and (13). Almost surely, for all $`0\lt p\lt1`$ and $`0\lt b\le\infty`$ simultaneously, $`D_n/R_n\to\rho(p,b)`$ and the volume has the corresponding limit. All centres of largest cubes satisfy $`|z|=n^{1/2+o(1)}`$. Along every sequence of witnesses with radii $`(\rho(p,b)+o(1))R_n`$, the centres satisfy the same estimate and the joint statistics converge to $`\mathcal P(H_{p,b})`$.
* `largest_patterns` gives all finite count patterns in bounded regions with null boundary around these cubes, and the limit of the visited fraction of every such region of positive volume. `largest_own_scale` gives the joint limit and the visited fractions in units of the cube radius, and `Hpb_mini_budget` identifies the profile at that scale for every budget.
* `rho_top_iff` says that a finite budget attains the unrestricted constant exactly when $`d\ge5`$. `rho_eq_top_iff` gives the exact threshold.
* `Hpb_not_flat` says that the unrestricted profile is not constant in its cube.
* `origin_stable` is the comparison in §7.2. For cubes centred at the origin the largest radius is almost surely constant from some time on.
* `centres` is (14). With $`\tau=\min(1,2\beta)`$, the number of distinct centres with $`|z|\le n^\beta`$ at the radius $`\lfloor aR_n\rfloor`$ is $`n^{\tau-C_{p,b}(a)+o(1)}`$ if $`C_{p,b}(a)\lt\tau`$, and it is eventually zero if $`C_{p,b}(a)\gt\tau`$.

## The stated goal

`moving_cube_limits` proves the formalization goal that accompanies the result. Its definitions are copied in `Mission.lean`. The only change is in the law of the walk, where the uniform measure on the steps has a new name in Mathlib and the assumption $`d\ge3`$ is not needed.

## Scope

The comparison with earlier literature is not formalized. The critical case $`C_{p,b}(a)=\tau`$ and the law at distance scale $`\sqrt n`$ are open in the written result and are not claimed here. The estimates (2) to (6) are intermediate steps of the written proof and are not listed as separate theorems.

[Lean source](../../lean/Conjectures/PartialCubeProfiles.lean) and [modules](../../lean/Conjectures/PartialCubeProfiles)
