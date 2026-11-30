# The even first-order angular defect is a finite measure

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182).

Use centroid-zero and diameter-one normalization, δ=(Δ−n+2)/n→0, and root mean squared radius R→1/2. Let μ be the angular law and λ uniform arclength. Along an arbitrary subsequence extract limits a_j of the Fourier coefficients of (μ−λ)/δ for every fixed integer j. This is possible by the [global polynomial bound](antipodal-radial-profile.md#1-a-uniform-polynomial-bound-on-angular-modes); the a_j define a distribution a on the circle. Also extract the scaled signed radial measure ν→fλ, with f bounded and antipodally odd. Then:
1. The even-frequency part a_e of a is a real finite signed measure of uniformly bounded total variation. This is a statement about first-order weak distributional limits, not a bound on total variation of the discrete empirical laws.
2. If j is odd then a_j = 2|j| f̂(j) + O(1), uniformly over j. At nonzero even j, a_j=O(1). In particular every such limit satisfies sum_(j≠0) |a_j|²/j² ≤ C. The Fourier limits here are taken at each fixed j before drawing conclusions across modes.

## 1. A linearized operator bounded by exact row slack

Let K_R(β)=T(2R²(1−cos β)) for any smooth real squared-distance test T on a fixed neighborhood of [0,1]. Define L_R(β)=[2R(1−cos β)]T'(2R²(1−cos β)). The [linearized row identity](antipodal-radial-profile.md#2-linearize-a-smooth-near-diameter-test) gives the centered first-order row limit
~~~
S_T(θ) = (K*a)(θ) + L_0 f(θ) + (L*(fλ))(θ),
~~~
where K,L are at R=1/2 and L_0 is the average of L. Here the limit is interpreted against continuous angular test functions. Indeed the centered angular convolution divided by δ converges uniformly: the Fourier tails of K_R decay rapidly at fixed T, and the coefficients of the angular defect are bounded by Cj². The radial term is obtained from the weak signed profile and the uniform convergence of L_R*μ and L_R*ν. Its mean tends to zero since f has mean zero. The zeroth angular mode is canceled by centering. These facts also apply to a sequence of smooth tests depending on R as long as they have uniformly bounded derivatives at every order and converge smoothly.

For actual pinned rows, the finite oscillation of the mean of T is at most (s/n) osc T, where s=Δ−n+1 and the oscillation may be taken on the actual squared-distance range [0,1]. They miss s labels each. Consequently
~~~
||S_T||_(L∞(λ)) ≤ osc_[0,1] T.
~~~
For precision, after subtracting the empirical mean the scaled statistic is pointwise bounded by the right side. Pairing it with an arbitrary continuous test g is thus bounded by osc T times the empirical mean of |g|. Pass to the weak directional limit and use μ→λ to obtain the asserted essential bound.

## 2. Recover the even angular distribution

The two radial terms in S_T are odd under shifting θ by π and vanish when averaging S_T over that shift. Thus
~~~
||K*a_e||∞ ≤ osc_[0,1] T.
~~~
For every real even trigonometric polynomial K with ||K||∞≤1, the convolution K*a_e is continuous and bounded by 2. Indeed K is a polynomial of cos β, so it is obtainable from T via the affine squared-distance argument at R=1/2, with osc_[0,1] T=osc K. The same bound holds for smooth even K by uniform convergence of the convolution along their Fourier truncations, using the rapid decay and the polynomial bound on a_j.

For an arbitrary real smooth g, the reflection-about-θ symmetrization of a_e, call it B_θ, pairs against g as a_e paired against (g(β)+g(2θ−β))/2. This last function is even relative to θ, so the convolution bound proves ||B_θ||_TV≤2 for every θ by bounded extension from smooth tests and the Riesz representation theorem. Average B_θ over θ uniformly. The reflected distribution averages to its constant Fourier term, which is zero. Thus for any smooth g,
~~~
|a_e(g)| = 2 |integral B_θ(g) dλ(θ)| ≤ 4 ||g||∞.
~~~
This proves that a_e itself is a finite signed measure with total variation at most 4.

## 3. Chebyshev tests determine the leading odd modes

Use T(x)=T_k(1−x/(2R²)), with the kth Chebyshev polynomial, for fixed k≥1. Its oscillation on [0,1] tends to at most 2 as R→1/2. Here K(β)=cos(kβ) and
~~~
L(β) = −(k/R)(1−cos β) U_(k−1)(cos β)
~~~
with U the Chebyshev polynomial of the second kind. The Fourier coefficients of U_(k−1)(cos β) are 1 for the exponents −(k−1),−(k−3),…,k−1 and zero elsewhere, from the geometric sum for sin(kβ)/sin β. Thus L_k=k/(2R), whereas L_0=−k/R if k is odd and +k/R if k is even. Pairing the bounded S_T with exp(−ikθ) gives
~~~
|a_k/2 + (L_0+L_k) f̂(k)| ≤ 2
~~~
at R=1/2. Odd k give a_k = 2k f̂(k)+O(1), and for even k the radial coefficient f̂(k) vanishes. Negative k follow by conjugation. The weighted square-summability follows from Parseval for bounded f and the summable sequence 1/j².

**Gap.** The finite-measure statement applies to the antipodally symmetrized first-order defect in a weak limit. It does not improve the finite-set angular discrepancy to O(δ), since high frequencies can move with n and the odd part can involve a first derivative of the profile. It does not bound the number of exact distances beyond the previously established scope.

The [supporting check](verify_first_order_angular_defect.py) verifies the exact harmonic coefficient bookkeeping and finite cyclic reflection-averaging identity.
