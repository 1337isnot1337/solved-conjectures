# Parallel parabolic sides: remove the axis restriction

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** This closes the parallel-axis gap in [parabolic-sides.md](parabolic-sides.md), not the unrestricted conjecture. No reservation.

**Theorem.** For an n-point planar set covered by J arbitrary parabolas, some pin sees at least

    n−1−O(J^(9/7)n^(5/7) + J^(3/2)n^(1/2))

distinct distances. The constant is absolute. Parallel, perpendicular and coincident axes are allowed; identical parabolas may be merged. For a general polygon it is enough that a subset of size m have such a cover and that the displayed bound with m in place of n reach floor(n/2). The rest of the polygon is then unconstrained. In particular a fixed cover of any constant fraction greater than one-half suffices for large n.

## 1. Parallel-base irreducibility

Only distinct bases with parallel axes need a new proof. Use shared orthonormal coordinates and write the two parabolas as

    Q_i(u) = (h_i+u,k_i+a_i u²),   a_i≠0.

Express the pin parabola as P(t)=A t²+B t+C, with A,B nonzero and perpendicular. Retain the primitive quadratic F in t from [the preceding note](parabolic-sides.md); its content argument only requires the bases to be distinct. The leading-coefficient proof with u=U/s, v=1/s, t=T/s works unaltered if the vertical component A_y is nonzero. If A_y=0, use u=U/s², v=1/s², t=T/s³ and multiply by s⁸. The reduction is

    a_1² U⁴−a_2² − 2 A_x(U−1) T².

The term linear in T has order at least s, and the coefficient of T² is a unit in C(U)[[s]]. The numerator has four distinct roots before cancellation and the denominator at most one, so the ratio is nonsquare. Reduction and primitivity again give irreducibility. In this substitution the coefficient field C(u,v) embeds in C(U)((s)); equality of fields is not necessary, since irreducibility over the larger field implies irreducibility over the embedded one.

## 2. Compare the critical values in common coordinates

Write P(t)=(x(t),y(t)), where

    x(t)=α t²+β t+O(1),   y(t)=η t²+ζ t+O(1).

For Q=(h+u,k+a u²) abbreviate X=x−h,Y=y−k and C(u)=(u−X)²+(a u²−Y)². The same cubic critical equation holds:

    2a²u³+(1−2aY)u−X=0.

It suffices to find a moving simple critical branch for one base whose value is not a critical value for the other. All four lifts of that value on the other quartic are then simple, and at least one moves, since the quartic's quadratic coefficient varies. This is exactly the moving-pole criterion of the preceding note.

### Case A: η≠0

The critical branches are one bounded branch with value asymptotic to |A|²t⁴, and two moving branches of the form u=ct+O(1), c=±sqrt(η/a). Their values have leading t⁴ coefficient α², strictly smaller than |A|². This comparison refers to real coefficients of t⁴ even when the complex critical branches themselves are nonreal.

* If α≠0, the two coefficients at t³ are 2α(β−c). Their unordered pair determines c² and hence a. The two coefficients within each pair are distinct, so different values of a give a branch with an unmatched critical value.
* If α=0, then β≠0 because A and B are nonzero and perpendicular. The critical equation gives a u²−Y=O(1) on either moving branch. The coefficient at t² of the critical value is (β−c)²; the mean of the two such coefficients is β²+c² and again determines a. The two coefficients are distinct since βc≠0. Different a therefore suffice here too.

If a is the same for both bases, compare corresponding branches with the same c. Choose one with α≠0, or, when α=0, with β−c≠0. For fixed a the branches vary analytically with h,k near infinity. Along a linear interpolation of (h,k), the critical value V satisfies the exact identities (the u derivative vanishes):

    ∂_h V = −2(X−u),   ∂_k V = 2(a u²−Y) = (X−u)/(a u).

When α≠0 the first derivative has leading term −2α t² and the second α t/(a c). When α=0 their leading terms are −2(β−c)t and (β−c)/(a c). These leading terms are nonzero and independent of h,k. The expansions are uniform over the interpolation segment by the simple-root implicit function theorem with parameter 1/t. If the horizontal shifts differ, integrating their contribution gives a higher-order nonzero difference than the vertical shift can cancel. If the horizontal shifts coincide, the vertical shift gives a nonzero difference. The opposite branch is already separated by its t³ (or t²) coefficient, so the selected value is unmatched.

### Case B: η=0

Now α and ζ are nonzero and β=0. All three critical branches have u=ct^(2/3)+O(t^(1/3)), where 2a²c³=α and the three possible c are distinct and nonzero. This follows by rescaling the cubic over the local parameter t^(-1/3). Their critical values minus x(t)²+y(t)² have expansion

    −(3/2) α c t^(8/3) − 2a ζ c² t^(7/3) + O(t²).

To check this, the order-eight coefficient in t^(1/3) arises from a²u⁴−2Xu; at the leading critical root its derivative in c is zero, so the order-seven term from the subleading correction to u vanishes. The displayed order-seven term is precisely −2aY u². Vertex offsets only change orders at most t² here.

If a_1²≠a_2² the unordered leading coefficients differ, and if a_1=−a_2 the next coefficients distinguish the branches with the same c. If a_1=a_2, the derivative identities of Case A give leading terms −2αt² and αt^(4/3)/(a c). Integration again distinguishes different offsets, with different orders preventing cancellation. Distinct c are already separated at order t^(8/3). All these branches are moving and simple.

In both cases the argument uses separating leading terms, not numerical tolerances. As a sanity check on the sign and the perpendicular asymptotic: if x=t², y=t, a=1, h=k=0 and c is the real positive cube root of 1/2, solving the cubic numerically gives (V−x²−y²)/t^(8/3) tending to −3c/2, and subtracting the leading term gives coefficient −2c² at t^(7/3).

## 3. Transfer and limitations

Apply the nonadditivity test and [Solymosi–Zahl Theorem 1.4](https://arxiv.org/pdf/2211.13294#page=2) as in the earlier note. The new proof fills precisely the remaining grid triples; summing gives the same bounds without restrictions on axes. For fixed J, all but O_c,J(n^(5/7)) pins see at least (1−c)n−1 distinct distances, by Markov. The half threshold in the full conjecture could therefore fail only when a counterexample lacks sufficiently large samples on low-complexity carriers of this sort. A cover by general conics, or a reduction forcing such a cover for arbitrary counterexamples, is not proved. Relevant prior literature on total rather than pinned distances: [Pach–de Zeeuw](https://arxiv.org/abs/1308.0177). No claim of novelty over unpublished or unindexed work.
