# Diameter tails constrain the curvature of every completion

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182).

Normalize diameter to one and centroid to zero. Set δ=(Δ−n+2)/n and h₀=δ^(3/2). Let N_p(h) count distances at least 1−h from p, and P(h) count such labels in the global palette. For small absolute h and δ,
~~~
N_p(h) ≤ P(h) ≤ Cn(sqrt(h)+δ),                   h ≥ 0,
N_p(h) ≥ c n sqrt(h),                           h ≥ C₀ h₀,
~~~
uniformly in the pin. Thus the two-sided square-root order extends below the earlier first-order tail scale δ, without asserting its leading coefficient.

Furthermore, let L be *any* diameter-one convex completion of the convex hull. Write ρ(t) for its radius of curvature in outward-normal angle. There are absolute c>0 and A<∞ for which
~~~
c |I| ≤ ∫_I ρ(t) dt ≤ (1−c)|I|      for every interval |I| ≥ A δ^(3/4).
~~~
In particular no corner of L can have a normal cone of angle greater than O(δ^(3/4)). This is a coarse regularity result, not a pointwise lower bound on ρ.

## 1. Completion coordinates and angular sampling

By the [completion estimate](constant-width-completion.md), all input points lie within O(h₀) radially of the boundary of L and L lies between centered disks of radii 1/2±O(δ). Angular discrepancy is O(δ) by the [gap theorem](global-phase-from-local-gaps.md). Write u(t)=(cos t,sin t), and let X(t) denote the supporting point of L with outward normal u(t). Standard constant-width support coordinates (see [Ryan Hynd, The Blaschke–Lebesgue theorem revisited](https://bpb-us-w2.wpmucdn.com/web.sas.upenn.edu/dist/6/47/files/2024/12/1-s2.0-S0723086924000847-main.pdf)) give, with H the support function,
~~~
H(t)+H(t+π)=1,    X=H u+H' u',    X'=ρ u' a.e.,
ρ=H+H'' ∈ [0,1] a.e.,    ρ(t)+ρ(t+π)=1,    X(t)−X(t+π)=u(t).
~~~
For the nonsmooth extension: the distribution H+H'' is a nonnegative measure for any convex support function. Its sum with its antipodal translate is Lebesgue measure by the width identity. It therefore has a density ρ between zero and one. Hence H is C^(1,1), the support parametrization is valid, and X is 1-Lipschitz. The outward normal may vary over a corner while X is constant.

By differentiating a continuous lift of the polar argument of X,
~~~
(arg X)' = det(X,X')/|X|² = ρ H/|X|².
~~~
The last factor multiplying ρ is bounded above and below by positive absolute constants, by the concentric disk bounds. Thus the arc X(I) for a normal interval I sweeps a polar angle comparable to ∫_Iρ (as long as I spans at most one circle). Its radial projections from the sample number at least c n∫_Iρ−C nδ and at most C n(∫_Iρ+δ); the closed angular interval can be used when endpoints coincide with samples.

## 2. Grid of supporting caps gives the global upper bound

For an ordered actual pair p,q with |p−q|≥1−h choose u=(p−q)/|p−q|. The two support depths of p,q in the directions u,−u are nonnegative and sum to at most h, since L has width one. Put x=X(t) and y=X(t+π) for this u. The whole L is in the unit disk centered at y, and x=y+u. For any z in the cap of depth h below x,
~~~
|z−x|² = |z−y|²−1+2(1−u·(z−y)) ≤ 2h.
~~~
Thus p and q lie within sqrt(2h) of x and y respectively. Discretize t with a normal mesh of spacing r comparable to max(sqrt(h),δ). By the Lipschitz bound on X, the same pair lies in opposed O(r)-radius pockets about corresponding mesh support points. For r sufficiently small each pocket subtends angle O(r) about zero; it contains O(n(r+δ))=O(nr) input points by the arc discrepancy. There are O(1/r) normal mesh sites. Counting pairs using those sites gives O(n²r) ordered pairs. Every row misses at most nδ global labels, so P(h) ≤ mean_p N_p(h)+nδ, giving the upper estimate including h=0.

## 3. Balanced normal windows give the lower bound

Fix h≥C₀ h₀, with C₀ sufficiently large, and set w=c₀ sqrt(h) for a sufficiently small absolute c₀. There is an interval I of length w with ∫_Iρ=w/2: the integral is continuous in the starting angle, and the antipodal translate changes its value from a to w−a. On I+π the integral is also w/2. Both arcs have Ω(nw) radially projected samples by Section 1, since w/δ tends to infinity uniformly in the stated range. For any t,s∈I,
~~~
u(t)·(X(t)−X(s+π)) ≥ 1 − w².
~~~
Indeed u(t)·(X(s+π)−X(t+π)) is bounded in magnitude by w², by integrating X'=ρu' along the interval and using |u(t)·u'(v+π)|≤w. Actual input points with projections on the two arcs have distance at least this projection minus O(h₀), hence at least 1−h by the choices of constants. One pin in the first arc supplies Ω(nw) distinct labels. Every row sees all but at most nδ of them, proving the lower estimate.

## 4. A large nearly collapsed normal interval would overload one pin

Let I have length w≤sqrt(δ), put ℓ=∫_Iρ, and let t₀ be its midpoint. If ℓ≤w/2, the opposite arc has polar angle at least c w. For any t∈I,
~~~
u(t)·(X(t₀)−X(t+π)) ≥ 1 − wℓ,
~~~
by integrating X' along I, this time on the first arc, testing against u(t). Replace X(t₀) by an actual pin p on a bracketing input ray within O(δ) of its polar angle. The radial gap estimate in the [completion proof](constant-width-completion.md#3-bound-the-ball-intersection-gap-along-every-ray) bounds the difference in radii by O(h₀). The angle from u(t₀) to X(t₀) is O(sqrt(δ)), because H(t₀)/|X(t₀)|≥1−O(δ). As w≤sqrt(δ), moving by O(δ) in polar angle alters the tested projection on u(t) by only O(δ sqrt(δ))=O(h₀). Every pin whose projection lies on the opposite arc similarly costs O(h₀), now just by its pointwise radial error. Hence p sees at least c n w−C nδ edges at distance at least 1−(wℓ+C h₀). Apply Section 2 to that row:
~~~
c w ≤ C'(sqrt(w ℓ+C h₀)+δ).
~~~
This implies ℓ≥c' w if w≥A sqrt(h₀), for sufficiently large A. If ℓ>w/2 this lower bound needs no proof; apply the result to I+π for the upper bound on ℓ. The range [A sqrt(h₀),sqrt(δ)] is nonempty and has ratio tending to infinity. For larger w divide I into equal subintervals of lengths within that range, which is possible for small δ when w>sqrt(δ). Sum the estimates. A corner holds X fixed throughout its normal cone and so has ρ=0 on the interior of that cone. The interval bound gives the claimed limitation.

**Remaining gap.** Coarse nondegeneracy of curvature does not preclude a noncircular completion or curvature oscillations below the stated scale. The tail estimates count order of magnitude, not exact repetition patterns. They do not settle even the near-floor regime.

The [checker](verify_rounded_completion_diameter_tails.py) verifies the finite cap and row-budget bounds on rational examples and the balanced-window crossing argument on cyclic discrete inputs.
