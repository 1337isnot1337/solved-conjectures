# A Fourier bound at the measured radial-error scale

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This derives a restriction on the original near-floor sequence, without assuming a clustering or a decoder. It uses the grid obstruction to rule out the two-phase alternative of the previous microscopic phase limits.

Normalize to diameter one and centroid zero. Let $`R=(\mathop{\mathrm{avg}}_{p}|p|^2)^{1/2}`$, $`h=\max_p||p|-R|`$, and $`\delta=(\Delta-n+2)/n`$. Write $`\mu`$ for the empirical polar angular measure and $`M_k=\int e^{\mathrm{i}k\theta}\,d\mu`$. Consistently with previous checkpoints, consider only the near-floor regime: $`R\to1/2`$, $`h\to0`$, and angular arc discrepancy $`O(\delta)`$.

**Theorem.** There are positive absolute constants $`c,C,\delta_0`$ such that whenever $`n`$ is sufficiently large and $`\delta\le\delta_0`$, for all integers $`k\ge1`$ with $`kh\le c`$,
```math
 |M_k|\le C\big[\delta+kh\log(2/(kh))\big].
```
Take the last summand to be zero at $`h=0`$. Thus $`|M_{k_j}|\to0`$ along **every** choice of nonzero modes with $`|k_j|h_j\to0`$ in any near-floor sequence. This is directly useful when the *actual* radial error is smaller than the generic $`O(\delta)`$ bound. The preexisting arc discrepancy alone gives an $`O(k\delta)`$ estimate, which can be stronger when $`h`$ is comparable to $`\delta`$.

## 1. A two-grid gap with constants uniform in phase

There exist $`\eta,c_*>0`$ such that no diameter-one, centroid-zero isosceles-free set of sufficiently large size with $`\delta\le\eta`$ and with $`R`$ bounded between $`1/3`$ and $`2/3`$ can be fitted to the union of two concentric regular $`k`$-gons of radius $`R`$ within $`c_*/k`$, for *any* $`k\ge1`$. A single polygon is allowed as the union with coincident phases.

If this failed, take a near-floor sequence with fit $`o(1/k)`$ to such a union, with $`k`$ varying. If $`k`$ stays bounded on a subsequence, rotation compactness and the [uniform circular limit](finite-near-floor-limits.md) contradict a support of bounded cardinality and fit tending to zero. For $`k\to\infty`$, let the relative phase be a fraction $`s_k\in[0,1)`$ of a lattice step, and take a convergent subsequence. If $`s_k\to0`$ or $`1`$, merge the two grids into the first with displacement $`o(1/k)`$. If $`s_k\to1/2`$, merge them into a single regular $`2k`$-gon with the same accuracy. These are excluded by the [arbitrary-weight grid obstruction](density-free-weighted-phase-inverse.md#2-arbitrary-populations-at-circular-centers-with-exclusive-bands). The grid has at least two occupied sites because the set has diameter one.

In the remaining case the three signed difference cosets $`H,H+t,-t+H`$ are spaced by $`\gg1/k`$ from one another and from their respective successive sites ($`H`$ is the group of order $`k`$, $`t`$ the second relative phase). After identifying opposite signed offsets, distinct unsigned offsets remain separated by $`\gg1/k`$: representatives in the positive half-circle are a subset of these three cosets. For squared chords away from shrinking endpoint margins the gap remains larger than the $`o(1/k)`$ fit error, by letting the margins shrink sufficiently slowly. Thus each retained bulk nominal band is exclusive, including from offsets just outside its margins. The endpoint angular windows carry $`o(1)`$ point mass uniformly by weak uniform convergence on the circle. Rescaling by $`R`$ only changes constants. The same [density-free geometric obstruction](density-free-weighted-phase-inverse.md#2-arbitrary-populations-at-circular-centers-with-exclusive-bands) rules out this case too. This proves the uniform gap by contradiction, without assuming which of the two grids is occupied.

## 2. Exact pinned rows and the endpoint estimate

For a pin $`p`$, test its true distance row, including zero, by
```math
 d\longmapsto\cos\big(2k\arcsin(\min(d/(2R),1))\big).
```
All tests have absolute value at most one. The exact lists from different pins omit at most $`\Delta-n+1`$ labels from the same list, so their tested means differ by $`O(\delta)`$, uniformly over $`k`$. For a receiver $`q`$, let $`\beta\in[0,\pi]`$ be its true unsigned polar angle separation from $`p`$, and write $`v=\pi-\beta`$. The actual distance differs from the chord $`2R\sin(\beta/2)`$ by at most $`2h`$. Let $`\beta'`$ be its clipped inverse angle in the test above. Uniformly, $`|\beta'-\beta|\le C_0\sqrt h`$; and if $`v\ge C_1\sqrt h`$ for a large absolute $`C_1`$, then $`|\beta'-\beta|\le C_2h/v`$. Indeed the inverse chord function is uniformly half-Hölder at its top endpoint; away from an $`O(h)`$ neighborhood of that endpoint in distance units its derivative is $`O(1/v)`$ on the whole comparison segment. Near the zero endpoint its derivative is bounded.

The [arc discrepancy estimate](global-phase-from-local-gaps.md) gives $`\Pr_q(v\le a)\le C(a+\delta)`$ at every pin. For $`h>0`$, the part $`v\le C_1\sqrt h`$ therefore contributes $`O((\sqrt h+\delta)\min(1,k\sqrt h))=O(kh+\delta)`$ to the mean difference between the cosine tests. If $`kh`$ is larger than $`C_1\sqrt h`$, the portion $`C_1\sqrt h<v\le kh`$ also contributes at most $`O(kh+\delta)`$. Above $`a=\max(C_1\sqrt h,kh)`$, use dyadic windows and the bound $`O(kh/v)`$ for the test difference. The sum is $`O(kh\log(2/(kh))+\delta)`$, because each window contributes $`O(kh)+O(kh\delta/(2^j a))`$. We restrict $`kh`$ to a small fixed range and use $`h\to0`$, so a fixed upper angle cutoff in this sum is harmless. At $`h=0`$ the tests coincide with the angle cosines pointwise.

Consequently, with $`E=\delta+kh\log(2/(kh))`$, the quantities $`\mathop{\mathrm{Re}}(M_k e^{-\mathrm{i}k\theta_p})`$ differ across pins by at most $`C_3E`$. Their average over pins is exactly $`|M_k|^2`$. Thus each pin obeys
```math
 \left|\mathop{\mathrm{Re}}(M_k e^{-\mathrm{i}k\theta_p})-|M_k|^2\right|
 \le C_3 E.
```

## 3. A large coefficient would produce the forbidden fit

If $`|M_k|`$ is nonzero, divide the last inequality by $`|M_k|`$. Every phase $`k\theta_p-\arg M_k`$ has cosine within $`C_3 E/|M_k|`$ of the common value $`|M_k|`$. By the uniform half-Hölder inverse cosine estimate, it is within $`O(\sqrt{E/|M_k|})`$ of one of the two angles with that cosine. This constants-only conclusion holds even if the two angles almost coincide.

Their preimages in the original angle are two exact regular $`k`$-gons of radius $`R`$ with a common center. The plane fit error is at most
```math
 h+\frac{C_4}{k}\sqrt{E/|M_k|}.
```
If $`kh`$ is below a sufficiently small absolute threshold and $`|M_k|`$ exceeds a sufficiently large absolute multiple of $`E`$, the fit violates Section 1. Taking $`\delta_0`$ small (and $`n`$ large) ensures its near-floor and radius conditions, by the circle limit. This proves the theorem.

**Joint phase consequence.** For a fixed number of varying frequencies $`K_j`$ with $`|K_j|h\to0`$ and any fixed integer vector $`(a_0,\ldots,a_r)`$, the corresponding Fourier test on $`(\theta,K_1\theta,\ldots,K_r\theta)`$ tends to zero along indices where the combined integer $`a_0+\sum_j a_jK_j`$ is nonzero, and equals one whenever that integer is zero. In particular every convergent lifted angular law is Haar on a subgroup defined by exact frequency relations (eventual along the chosen subsequence): a Fourier coefficient that converges cannot alternate infinitely between the zero-frequency and nonzero-frequency cases. This excludes nonuniform two-coset phase limits at all frequencies genuinely below the reciprocal radial-error scale. It does not bound the sum of errors over a growing collection of modes, and does not prove a positive lower bound on $`\delta`$ or on the full distance ratio.
