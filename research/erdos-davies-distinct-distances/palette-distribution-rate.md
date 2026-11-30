# Quantitative distribution of the near-minimal distance palette

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This constrains the **number of distinct labels** per interval, not just the distance distribution counted with multiplicity.

Let A be an isosceles-free n-point planar set of diameter one and centroid zero, with Δ distinct positive distances. Set s = Δ−(n−1), δ = (s+1)/n and R² = mean of the squared radii. Include zero in the palette Λ. Let F be the CDF of the uniform probability on Λ, and let G_R be the CDF of the chord length between two independent uniform points on the radius-R circle. In particular, G_R(x) = (2/π)arcsin(x/(2R)) for 0 ≤ x ≤ 2R, extended by zero and one. Write b = (δ log(2/δ))^(2/3).

**Theorem.** For sufficiently small δ there is an absolute constant C such that, for every real x,
~~~
G_R(x − Cδ) − Cb  ≤  F(x)  ≤  G_R(x + Cδ) + Cb.
~~~
Thus on any fixed compact subinterval of (0,1), the uniform error is O(b) (with a constant depending on the subinterval). The Wasserstein-1 distance between the two distance laws is O(b), with no bulk restriction. The endpoint at the diameter is deliberately not assigned a uniform O(b) CDF error: a radial perturbation of size O(δ) shifts an O(√δ) fraction of the reference chords there.

## 1. Use the grid exclusion on individual harmonics

Let θ_p be the argument of p, M_k = mean_p exp(ikθ_p), and D be the angular discrepancy from uniform in arc counts. The [angular discrepancy theorem](angular-discrepancy-bound.md) gives D = O(√(δ log(2/δ))). The [row-sum calculation](self-pin-angular-moments.md) gives max_p ||p|−R| = O(δ), with R → 1/2 as δ → 0. In particular the angles are defined for δ sufficiently small.

For integer k≥1 apply the bounded test
~~~
x ↦ T_k(clip(1 − x/(2R²), −1, 1))
~~~
to squared distances in a pinned row. Every row has n distinct entries including zero, so the row averages at any two pins differ by O(δ). Write v for the angular separation between p,q measured from the nearer of 0 and π (so 0≤v≤π/2). The unclipped argument differs from cos(θ_p−θ_q) by O(δ). For v≥C₀√δ, with C₀ a sufficiently large absolute constant, the whole segment of arguments stays at least a constant times v² from the nearer endpoint of [−1,1]. Since T'_k(cos θ) = k sin(kθ)/sin θ, the error in the test value from cos(k(θ_p−θ_q)) is then bounded by C₁δk/v, and also always by 2.

For k up to L = floor((δ log(2/δ))^(−2/3)), set a = max(C₀√δ, δk). For each p the mass of q with v≤u is O(u+D) uniformly (two short arcs). The region v≤a therefore contributes O(a+D) to the error. Summing the error C₁δk/v dyadically above a gives O(δk(log(2/a)+D/a)). As a≥δk, combining the two estimates and comparing exact row means gives
~~~
osc_p Re(exp(ikθ_p) conjugate(M_k))
    ≤ C₂ (D + √δ + δk log(2/δ)) =: E_k .
~~~
Unlike a uniform bound via |T'_k|≤k², this estimate still tends to zero when k is comparable to L.

There is an absolute constant C₃ with |M_k|≤C₃ E_k uniformly for 1≤k≤L when δ is small. Otherwise take a sequence with δ→0 and frequencies for which E_k/|M_k|→0. Such frequencies tend to infinity, by the fixed-mode bounds |M_k|=O_k(δ). Write M_k=|M_k| exp(iφ); the mean of the sinusoid in the last display is |M_k|². Division by |M_k| therefore puts every cos(kθ_p−φ) within E_k/|M_k| of |M_k|. The inverse cosine is uniformly 1/2-Hölder, so all angles lie within o(1/k) of two translates of the angular mesh of order k. Their common radial fit is also o(1/k), since δk≤δL→0. With (s+1)k/n→0, Sections 1–2 of the [grid exclusion proof](angular-discrepancy-bound.md) now apply: on a subsequence the phases merge, approach the half-step (also a single grid), or stay separated from both; each gives a contradiction. This exclusion does not require the frequency to have been selected by a discrepancy inequality.

## 2. Squaring the moments controls the pairs

For p,q drawn independently from A, let B denote the circular law of θ_p−θ_q. The kth Fourier coefficient of B is exactly |M_k|². The [Erdős–Turán inequality](https://www.renyi.hu/~p_erdos/1948-03.pdf) gives arc discrepancy at most a constant times
~~~
1/L + sum_(k=1)^L |M_k|²/k
   ≤ O(1/L + (D²+δ) log(2L) + δ² log²(2/δ) L²)
   = O(b).
~~~
For the last step use the bound on D from Section 1, since δ log²(2/δ) = o(b), and the chosen L. The event that the chord of radial projections has length at most x is a single centered circular arc for 0≤x<2R; its uniform mass is G_R(x). It follows that the CDF of these projected lengths differs from G_R by at most O(b) everywhere, including x = 0 (use a limit of shrinking arcs). Actual distances differ from the projected chord lengths by at most O(δ) deterministically by the radial fit. Thus their CDF lies between the two shifted bounds in the theorem.

## 3. Remove edge multiplicities

Each exact label has oriented multiplicity at most n, including the self label zero. Hence the empirical law of actual distances over n² ordered pairs is dominated pointwise by (1+s/n) times the uniform probability on Λ, which has size n+s. The TV distance between those two laws is at most s/n, by summing the excess above the palette law. This costs O(δ), absorbed into O(b), in every CDF comparison.

For the Wasserstein statement, integrate the absolute CDF difference over a fixed bounded interval containing both supports. The additive errors cost O(b); the integrals of G_R(x+Cδ)−G_R(x) and G_R(x)−G_R(x−Cδ) over the full line each equal Cδ for any probability CDF. This includes the endpoints, and avoids using a bounded density there.

**Consequence and gap.** Bulk palette gaps now have maximum size O(b), and any bulk interval of width ≫b contains the predicted order of n times its width in exact lengths. The theorem gives no upper bound smaller than O(nb) on the load in an arbitrarily narrow bulk bin. In particular it is compatible with [crowding at the annulus thickness scale](palette-angle-bunching.md), so it does not exclude a near-minimal palette or settle the general conjecture.

The [supporting checker](verify_palette_distribution_rate.py) checks the exact circular correlation and palette-TV identities and the CDF shifts for discrete couplings. It does not test the asymptotic theorem by random planar examples, which do not have near-minimal palettes.
