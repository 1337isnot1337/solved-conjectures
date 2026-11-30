# The first-order radial profile is antipodally odd

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is a global angular constraint, distinct from the previous [local radial bound](antipodal-radial-compression.md).

Normalize an isosceles-free set to diameter one and centroid zero. Put δ = (Δ−n+2)/n, write a point as r_p exp(iθ_p), and let R be the root mean square radius. Assume δ→0 along a sequence. Define the signed measure
~~~
ν_n = (1/n) sum_p [(r_p−R)/δ] point_mass(θ_p).
~~~

**Theorem.** Every weak subsequential limit ν of these signed measures has bounded density with respect to uniform arclength and satisfies ν(E+π) = −ν(E) for all Borel sets E. In particular the first-order averaged radial displacement has no even Fourier modes. The claim concerns the signed radial average, not the pointwise displacement of individually paired antipodes.

## 1. A uniform polynomial bound on angular modes

Write μ for the empirical angular law and m_j for its jth Fourier coefficient, taking exp(−ijθ) in the transform. The [radial row-sum estimate](self-pin-angular-moments.md) gives |r_p−R|≤Cδ for all p, with R→1/2, and μ tends weakly to uniform arclength λ. Thus the ν_n have bounded total variation. Any weak limit is dominated in variation by Cλ, using the uniform bound on the radial weights, and the zeroth coefficient tends to zero: exactly,
~~~
2R mean_p(r_p−R) = −mean_p(r_p−R)^2.
~~~

We also have, uniformly in j≠0,
~~~
|m_j| ≤ C₁ δ j².
~~~
Indeed the bounded clipped Chebyshev test in [the angular inverse proof](angular-discrepancy-inverse.md) gives oscillation O(δj²) of Re(exp(ijθ_p) m_j), just using |T'_j|≤j² and the O(δ) nodal perturbation. If the displayed bound failed, some sequence would have δj²/|m_j|→0. Bounded j are excluded by the fixed-mode bounds. Since δj→0, the small oscillation compared with |m_j| yields a two-phase grid of mesh order j with fit o(1/j), by the inverse cosine argument there. This contradicts [the grid exclusion](angular-discrepancy-bound.md) used in the palette distribution proof. It applies independently of how the j were chosen. Negative j follow by conjugation.

## 2. Linearize a smooth near-diameter test

Fix a small ε>0 before letting n grow. Choose a fixed smooth nondecreasing step f, equal to zero on (−∞,−2] and one on [−1,∞), with strictly positive derivative on some subinterval of (−2,−1). Set
~~~
T(x) = ε² f((x−4R²)/ε²),
d₀²(β) = 2R²(1−cos β),
K(β) = T(d₀²(β)),
L(β) = [d₀²(β)/R] T'(d₀²(β)).
~~~
The kernels are even functions of β. Their dependence on R stays smooth and uniformly bounded for each fixed ε and R near 1/2. Write their Fourier coefficients K_j,L_j. Both kernels are supported within O(ε) of π, with sup norms O(ε²) and O(1) respectively. Positivity and strict transition imply L_0 is between positive absolute multiples of ε, by the quadratic deficit 4R²−d₀²(β) near π. Consequently
~~~
|K_j| ≤ Cε³,
L_j/L_0 = (−1)^j + O_j(ε).
~~~
These bounds are uniform for R near 1/2.

Put z_p=(r_p−R)/δ. The squared-distance formula gives, uniformly in p,q,
~~~
|p−q|² = d₀²(θ_p−θ_q) + δ [d₀²(θ_p−θ_q)/R] (z_p+z_q) + O(δ²).
~~~
The normalized row statistic A_p = mean_q T(|p−q|²) therefore equals
~~~
(K*μ)(θ_p) + δ [ z_p (L*μ)(θ_p) + (L*ν_n)(θ_p) ] + O_ε(δ²).
~~~
Convolution is on the circle. This includes q=p. The statistic differs by at most s ε²/n between any two actual pins, where s=Δ−(n−1), since each actual row contains n distinct labels including zero and omits s labels from the same palette.

## 3. Extract a Fourier mode from the centered rows

For fixed nonzero integer k multiply the row statistic by exp(−ikθ_p)−m_k and average over p. The resulting centered mean has magnitude O(δε²) by the preceding row comparison. The zeroth term K_0 cancels. The angular-kernel contribution is exactly
~~~
sum_(j≠0) K_j m_j (m_(k−j) − m_k m_(−j))
    = K_k m_k + O_(ε,k)(δ²).
~~~
For j=k use m_0=1. For j≠0,k use the global bound O(δj²) on nonzero modes, and the rapid Fourier decay of the smooth K for fixed ε. The centering correction uses |m_k|=O_k(δ) and |m_(−j)|≤1. All constants in the error can be chosen uniform as R→1/2 at fixed ε.

The radial term, after division by δ, equals
~~~
(L_0 + L_k) ν̂_n(k) + o_(ε,k)(1).
~~~
For the term z_p(L*μ)(θ_p), the kernel convolution tends uniformly to L_0 as μ tends to λ. For the term (L*ν_n)(θ_p), replace its integration against exp(−ikθ)dμ by integration against exp(−ikθ)dλ. This costs o(1) because the functions L*ν_n are uniformly bounded and equicontinuous for fixed ε, and μ tends weakly to λ. The latter integral is L_k ν̂_n(k) by Fubini. The two centering corrections vanish because m_k→0. These arguments allow R to vary because of the uniform derivative bounds or convergence of kernels at fixed ε.

We obtain
~~~
|(L_0+L_k) ν̂_n(k)| ≤ O(ε²) + O_k(ε³) + o_(ε,k)(1).
~~~
The angular term uses |K_k|≤Cε³ and |m_k|≤Cδ k². For even k and sufficiently small ε, L_0+L_k is bounded below by a positive multiple of ε. First let n grow along the weak subsequence, then let ε decrease to zero. This proves ν̂(k)=0 for every nonzero even k. The zero coefficient vanishes by the exact radius identity. The Fourier coefficients of ν plus its π shift thus all vanish, which gives the claimed antisymmetry by uniqueness of Fourier coefficients for finite measures.

**Remaining gap.** This does not bound the odd modes, show strong convergence of the radial profile, or say that pointwise radii of nearly opposite pins add to 2R+o(δ). The limitation is intrinsic to this leading term: the localized radial coefficient is proportional to 1+(−1)^k and hence degenerates at odd k. A fixed amount of macroscopic odd radial variation and rapid radial oscillations are not ruled out.

The [checker](verify_antipodal_profile.py) tests the finite centered convolution formula and the exact quadratic remainder. It does not test the asymptotic limit numerically.
