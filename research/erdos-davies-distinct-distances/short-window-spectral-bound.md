# Low-band Fourier energy from exact short-distance rows

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). It concerns the near-floor regime, not the full conjecture.

Keep the centroid-zero, diameter-one normalization. Write δ=(Δ−n+2)/n, let R be the root mean squared radius, and let μ be the empirical angular law. Put M_j = ∫ exp(ijx) dμ(x) and let g be the largest gap in its support, in radians. Below, λ is uniform angular probability. The [radial fit](self-pin-angular-moments.md) gives max_p ||p|−R| = O(δ), with R bounded away from zero for small δ.

**Theorem.** Let K be a positive integer with Kg and Kδ sufficiently small (absolute thresholds). Define the even degree-2(K−1) polynomial
~~~
J_K(t) = [sin(Kt/2)/(K sin(t/2))]^4,   J_K(0) = 1.
~~~
Then uniformly over all centers, occupied or not,
~~~
| (J_K * μ)(x) − ∫ J_K dλ | ≤ Cδ,
sum_(1 ≤ j ≤ floor(K/4)) |M_j|² ≤ C(Kδ)².
~~~
In particular, for b=(δ log(2/δ))^(2/3), take K of order 1/b with a sufficiently small absolute prefactor, by the [maximum gap bound](angular-gap-transfer.md). The full smoothed angular profile at this scale has relative error O(δ/b), tending to zero. The Fourier energy in a whole initial band of length of order 1/b tends to zero, not merely each mode separately.

## 1. A short-window test in the actual distance rows

Use T(d)=J_K(2 arcsin(min(d/(2R),1))) on each row, including the self-distance. Its values are in [0,1], so the exact row means at different pins differ by at most (Δ−n+1)/n ≤ δ: both rows omit this many labels from the common palette. Write F=J_K*μ and H=||F||∞. We compare an actual row mean at p to F(θ_p), proving the uniform bound
~~~
error ≤ C δ K H + C δ/K².                     (1)
~~~

Use the folded angle t in [0,π]. The true distance differs from the reference chord 2R sin(t/2) by O(δ), by the radial fit. For t≤π/2 and small δ the inverse chord derivative is bounded on the relevant comparison segment (with lower endpoint zero allowed). The observed folded angle differs by O(δ). Differentiating the formula for J_K gives
~~~
|J_K'(u)| ≤ C K (1+K u)^(-4),    0≤u≤3π/4.
~~~
For u≤1/K one can use Bernstein's inequality and ||J_K||∞=1. Above 1/K, differentiate numerator and denominator and use sin(u/2) ≥ c u. Since Kδ is small, the bound along the comparison segment costs only a constant factor relative to its value with u=t.

For t≥π/2 the inverse chord derivative is not bounded. Instead J_K'(π)=0 by evenness and periodicity, and direct differentiation gives |J_K''(u)|≤C/K² on [π/3,π]. Thus the derivative in the chord-length coordinate below 2R is bounded by C/K²: its denominator is R cos(u/2), comparable to π−u on this region. Extend constantly above 2R. This gives test error at most Cδ/K² in this half of the circle, without a square-root endpoint loss.

To average the first half, note J_K(u)≥c>0 for |u|≤1/K, so every arc of radius 1/K has μ-mass at most H/c. Split angular distance into shells of width 1/K; each shell is covered by a bounded number of such arcs. Then the average of (1+Kt)^(-4) is ≤ CH by summing (1+j)^(-4). This proves (1).

## 2. Sampling on the occupied angles and absorbing the geometric error

Write Ω=max F−min F on the full circle. The classical Bernstein inequality for trigonometric polynomials applied to F−(max F+min F)/2 gives ||F'||∞≤(K−1)Ω. A maximum and a minimum each lie within g/2 of an occupied angle. Consequently
~~~
Ω ≤ osc_occupied F + Kg Ω.
~~~
For sufficiently small Kg the last term absorbs. Section 1 shows that Ω≤Cδ + C δ K H. But H≤∫J_K dλ+Ω and ∫J_K dλ≤C/K, by the same decay bound as for the derivative (without the factor K). Therefore Ω≤C'δ+C'δK Ω. By choosing the threshold for Kδ small enough, the Ω term absorbs again. This gives the first assertion.

## 3. Parseval gives a whole-band bound

The coefficients of the normalized squared sine ratio are exactly a_j=(K−|j|)_+/K², by expanding the squared modulus of K consecutive exponentials. Thus the coefficients of J_K are (a*a)_j. For |j|≤K/4, sum that convolution over |ℓ|≤K/4: both a_ℓ and a_(j−ℓ) are at least 1/(2K) there. There are at least cK terms, so the coefficient is at least c'/K. By Parseval,
~~~
sum_(j ≠ 0) |(a*a)_j|² |M_j|²
    = ∫ |F−∫J_K dλ|² dλ ≤ C²δ².
~~~
Discard the terms outside the initial band and divide by the lower bound on the coefficient squared.

**Gap.** This argument depends on angular sample coverage: it does not recover frequencies far beyond 1/g. In fact an exactly uniform regular m-gon has all angular modes zero for 1≤|j|<m but M_m=1, and has precisely constant smoothed profile for 2(K−1)<m. The polygon is not isosceles-free; it only exhibits the information loss of this measurement in isolation. The earlier two-phase exclusion uses the actual finite geometry when a high harmonic is large. Neither result so far rules out all localized configurations between the scale b and the much thinner clusters, or proves Δ/n→∞.

The [checker](verify_short_window_spectral_bound.py) verifies the coefficient, normalization and bandwidth assertions with exact rational arithmetic. The quantitative geometry and absorption estimates are in the written proof.
