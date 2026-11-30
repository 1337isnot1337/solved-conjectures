# First-order radial profiles are deterministic, including along popular diameter colors

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This strengthens [weak antipodal oddness](antipodal-radial-profile.md); it is not a resolution.

Use diameter-one, centroid-zero normalization. Put δ = (Δ−n+2)/n with δ→0, let R be the root mean square radius, and put z_p = (|p|−R)/δ. The z_p stay uniformly bounded. Along any subsequence on which the signed angular measures ν_n = mean_p z_p point_mass(θ_p) converge weakly to f times normalized arclength λ, the joint empirical law of (θ_p,z_p) converges weakly to (θ,f(θ)) for θ distributed as λ. Here f is bounded and f(θ+π)=−f(θ) almost everywhere. In particular, mean_p z_p² tends to the integral of f²: fluctuations within a limiting angular fiber cannot survive.

**Matching consequence.** Suppose each member of the sequence has a matching of at least cn segments, with c>0 fixed, and the angular separations of its endpoints approach π in probability under the uniform edge law. Then the mean over those edges of (z_p+z_q)² tends to zero. This applies to any sequence of lengths d_n→1 occurring on at least cn undirected edges. In fact, for any fixed a>0, lengths at least 2R+aδ have o(n) occurrences uniformly among the labels; there are at most (1+o(1))(Δ−n+1) such labels.

## 1. A sharper bound after dividing by δ

Write m_j for the angular Fourier coefficients, and D for the angular discrepancy. For 1≤j≤c₀/√δ, the [clipped Chebyshev estimate](angular-discrepancy-inverse.md#1-estimate-high-modes-by-averaging-the-derivative) bounds the oscillation of Re(exp(ijθ_p)m_j) by a constant times δ(j log(2j)+D j²). As in [the palette proof](palette-distribution-rate.md#1-use-the-grid-exclusion-on-individual-harmonics), the same expression bounds |m_j| up to an absolute constant. Otherwise choose a sequence on which its ratio to |m_j| tends to zero. The selected j tend to infinity by the fixed-mode bounds and satisfy δj→0. The oscillation and the centered sinusoid identity then give fit o(1/j) to the union of two j-gons, including the O(δ) radial error. The earlier [grid exclusion](angular-discrepancy-bound.md) contradicts this, using (Δ−n+2)j/n→0. Thus for every fixed j≠0,
~~~
limsup |m_j|/δ ≤ C |j| log(2|j|),
~~~
with a constant independent of j, because D→0. Also [the global polynomial bound](antipodal-radial-profile.md#1-a-uniform-polynomial-bound-on-angular-modes) gives |m_j|/δ≤Cj² at every j≠0 and all sufficiently small δ. We need this second bound for dominated convergence.

## 2. The angular nuisance is small in mean square

Use the smooth near-diameter kernels K,L at fixed window ε from [the preceding radial profile proof](antipodal-radial-profile.md#2-linearize-a-smooth-near-diameter-test). Keep ε fixed while n grows. For the next estimates let K and L without an n-dependence denote their limits at R=1/2. For each fixed integer N>0,
~~~
|K_j| ≤ C_N ε³ (1+ε|j|)^(−N).
~~~
Indeed K(π+ε t)/ε² has uniformly bounded support and derivatives to any fixed order, as follows from the smooth chord expression after scaling. Integrating by parts after that scaling gives the estimate. In particular it holds also for the kernels at the current R, uniformly near 1/2.

Take any subsequence on which ν_n tends to fλ and, on further extraction as needed, m_j/δ tends to a_j for each j≠0. The global polynomial bound and the rapid decay at fixed ε show that
~~~
[(K*μ)(θ) − K_0]/δ  →  U_ε(θ) = sum_(j≠0) K_j a_j exp(ijθ)
~~~
uniformly in θ, where on the left the kernels are at the current R. Parseval and the first bound of Section 1 give
~~~
||U_ε||²_(L²(λ))
    ≤ C ε^6 sum_(j≥1) j² log²(2j) (1+εj)^(−2N)
    = O(ε³ log²(2/ε))
~~~
for fixed N≥3. This bound holds for every extracted angular coefficient sequence. Since μ tends to λ and U_ε has zero λ-mean, the centered angular term also converges uniformly to U_ε if we subtract its μ-mean instead of K_0.

## 3. The centered row identity forces every radial mark onto the profile

Recall the row statistic and expansion from the weak profile proof:
~~~
A_p = (K*μ)(θ_p)
       + δ [ z_p (L*μ)(θ_p) + (L*ν_n)(θ_p) ] + O_ε(δ²).
~~~
Its oscillation is O(δε²). At fixed ε, L*μ converges uniformly to the positive constant L_0, and L*ν_n to L*(fλ), by weak convergence and uniform continuity of the kernels. This also holds for the current R replacing 1/2, since the kernels converge at fixed ε. The μ-mean of the radial bracket tends to zero, as mean_p z_p→0 and the λ-mean of L*(fλ) is L_0 ∫f dλ=0.

Subtract the mean over p and divide by δ in the expansion. Along the extraction of Section 2, uniformly at pins it gives
~~~
| U_ε(θ_p) + L_0 z_p + (L*(fλ))(θ_p) | ≤ C ε² + o_ε(1).
~~~
Since L_0 is comparable to ε, this implies
~~~
limsup || z_p + (L*(fλ))(θ_p)/L_0 ||_(L² over pins)
     ≤ C √ε log(2/ε).
~~~
Here the L² norm of the continuous U_ε over pins converges to its norm in λ. The normalized positive kernel L/L_0 is supported in an O(ε) arc around π. Thus L*(fλ)/L_0 converges to f(θ−π) = −f(θ) in L²(λ), by continuity of translations in L² and the oddness proved previously.

To interpret this at the discrete phases without choosing arbitrary values of f on a λ-null set, take any subsequential weak limit of the joint empirical laws and call it P. Such limits exist by boundedness. Further extract angular coefficients as in Section 2 without changing P. The norm bound passes to P for every fixed ε, since the smoothed profile is continuous and the radial mark lies in a fixed compact interval. The θ-marginal of P is λ. Sending ε to zero gives the integral under P of |z−f(θ)|² equal to zero, proving the asserted graph law and convergence of the second moment.

## 4. Apply the graph law to a matching, without independence of its edges

For every fixed continuous g on the circle, along the same subsequence the mean over all points of |z_p−g(θ_p)|² tends to the integral of |f−g|². Choose continuous g arbitrarily close to f in L²(λ) and replace it by (g(θ)−g(θ+π))/2 to make it exactly antipodally odd, without increasing its L² error. The sum of the two endpoint approximation errors over the matching is bounded by the sum over all points, since the endpoints do not repeat. After dividing by an edge count at least cn, its limsup is at most a constant times the squared approximation error. Along almost all edges the endpoint angles approach antipodality, so g(θ_p)+g(θ_q) tends to zero in mean square by uniform continuity and boundedness. Let the approximation error go to zero. Every original subsequence has a further subsequence with a weak ν limit, so this consequence holds on the full sequence even if the profiles vary.

The isosceles-free condition makes every single length class a matching. Since all radii tend uniformly to 1/2, edges whose lengths tend to 1 have angular separations tending uniformly to π. If d≥2R+aδ, the triangle inequality forces z_p+z_q≥a everywhere on its class, which contradicts the matching consequence if its size is at least cn along a subsequence. This proves uniform o(n) multiplicity over these labels by choosing a violating label on each member of any violating subsequence. Each such label consumes (1−o(1))n of the total oriented multiplicity deficit n(Δ−n+1); summation proves the label-count bound.

**Remaining gap.** An odd nonzero profile is still possible in the argument, and the extremal diameter can lie in a rare length class. The result does not exclude small or general linear palettes.

The [checker](verify_strong_antipodal_profile.py) tests the finite endpoint-error bound and marked-fiber variance bookkeeping. It is not used in the proof of the limit.
