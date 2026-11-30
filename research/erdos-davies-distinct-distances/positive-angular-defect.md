# Positive missing-label measures constrain angular excess but allow odd radial variation

Partial result and obstruction for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Use the notation and near-floor normalization of [the first-order angular defect theorem](first-order-angular-defect.md): δ=(Δ−n+2)/n→0, fixed Fourier limits a for the first-order angular defect, bounded antipodally odd radial profile f, and a_e the even-frequency part of a. Write λ for normalized arclength.

**Proposition.** As signed measures, a_e ≤ 2λ. In particular the positive part of a_e has density bounded above by 2 and there can be no positive singular component. The argument does not exclude negative singular components. Moreover, even retaining the nonnegative missing-label laws, the first-order row-test constraints alone cannot force f to vanish: a nonzero smooth odd profile satisfies all of those limiting constraints in a continuous model.

## 1. Preserve the sign of the missing-label measure

For each pin p define d_p to be the sum of point masses of its missing squared-distance labels, divided by nδ. Its mass is s/(s+1)≤1, where s=Δ−n+1, and every d_p is nonnegative on [0,1]. Extract a weak limit d̄ of the pin averages of d_p along the subsequence defining a and f. The centered row average of a smooth test T, divided by δ, is exactly (mean_q d_q)(T)−d_p(T). In particular for T≥0, it is bounded above by (mean_q d_q)(T). As in the earlier [operator limit](first-order-angular-defect.md#1-a-linearized-operator-bounded-by-exact-row-slack), pass against nonnegative continuous angular weights to get
~~~
(K*a)(θ) + L_0 f(θ) + (L*(fλ))(θ) ≤ d̄(T)
~~~
almost everywhere. At R=1/2 the folded-angle parametrization is x=(1−cos β)/2, so K(β)=T(x). Average this inequality at θ and θ+π. Both radial terms vanish by antipodal oddness. The resulting convolution K*a_e is continuous and therefore the inequality holds at every θ.

Pull d̄ back to a nonnegative measure b on the circle by replacing x with the two angles ±arccos(1−2x) with equal probability. It has mass at most one and is even under reflection. For every even real trigonometric polynomial K≥0 the associated polynomial T is nonnegative on [0,1], so
~~~
(K*a_e)(θ) ≤ b(K)   for every θ.
~~~
It holds for every continuous even nonnegative K by uniform approximation with the positive Fejér means (and a_e is already a finite measure).

For each θ let B_θ be the average of a_e and its reflection across θ, the map β↦2θ−β. For a continuous g≥0, symmetrizing it across θ gives an even nonnegative test about θ. The inequality above, using reflection symmetry of b, therefore says B_θ(g)≤(rotate_θ b)(g). Average with respect to uniform θ. The averaged reflection of a_e is zero because a_e has total mass zero. The averaged rotation of b is b(1)λ. It follows that a_e/2≤b(1)λ≤λ, proving the proposition.

## 2. An explicit nonzero profile passes the complete first-order row-test system

Use the continuous test model a=0 and f(θ)=c cos(3θ) with c a small nonzero real constant. This also obeys the first-order centroid constraint, since its first harmonic vanishes. Let φ∈[0,π] be the folded nominal chord angle. The reference law of φ in a pinned row is dφ/π. Under infinitesimal radial profile f, the average first-order shift of the two signed branches at fixed pin θ is
~~~
J(θ,φ) = tan(φ/2)/(2R) [2f(θ)+f(θ+φ)+f(θ−φ)]
        = (c/R) cos(3θ) sin φ (2cos φ−1)^2,
~~~
at R=1/2. The first identity follows by dividing the linearized squared-distance change by the derivative 2R² sin φ and averaging the branches. The second uses 1+cos(3φ)=(1+cos φ)(2cos φ−1)^2. This extends smoothly with zero endpoints and derivative O(|c|), uniformly in θ.

For every smooth squared-distance test T its first-order row variation is therefore the integral of K'(φ) J(θ,φ) dφ/π, where K(φ)=T((1−cos φ)/2); this identity is also the radial bracket of the linearized row operator. Integrating by parts gives a signed row density −∂_φ J relative to dφ/π. These densities have integral zero for every θ and average to zero over θ. Choose |c| small enough that |∂_φ J|≤1/2. Then the nonnegative probability measures
~~~
d_θ = (1+∂_φ J(θ,φ)) dφ/π
~~~
have pin average dφ/π, and that average minus d_θ is exactly the signed first-order row variation. Map them to [0,1] by the model squared chord if working with T instead of K. Thus they satisfy the positive missing-row identity for every smooth test at once, not only separate oscillation inequalities.

This is an explicit solution of the continuous first-order constraint system, not a construction of finite planar sets with repeated exact labels. It shows why positivity by itself cannot eliminate the odd radial modes. Further work needs genuinely finite-label information, finer scales, or a nonlinear constraint.
