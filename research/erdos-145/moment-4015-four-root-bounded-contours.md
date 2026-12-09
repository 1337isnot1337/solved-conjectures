# Bounded contours for the finite Catalan expansion

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This supplies a zero-free stage test for **all** four-root configurations in the genuine degree-six constant-cofactor band $`.16101\le h\le.16258`$ of the 4.015 draft. It does not by itself address the nearly tied poles inside the disk or settle the higher moment.

Let $`U=B+2Df`$, $`W=A+Bf+Df^2`$, $`v=1-h`$, $`\mu=.000005`$, and let $`M`$ bound the normalized $`B,D`$ coefficients. As in the [four-root setup](moment-4015-four-root-two-slow.md), write $`E`$ for the sum of the four clipped root exponents. At separated observations of a stage of width $`X^{-z}`$, $`|W|\ll M X^{-v-E}`$. Through degree seven the Taylor polynomial can be interpolated on eight of the nine separated observations. Since degree eight and higher derivatives are $`O(M)`$, on a fixed-multiple circle of exponent $`r<z`$ this gives
```math
 |W|/M\ll X^{-v-E+7(z-r+\mu)}+X^{-z-7r+7\mu}+X^{-8r}.
```
The second term is the amplified observation-scale Taylor remainder. The last term is the actual circle-scale remainder and **does not** lose $`7\mu`$. In particular the last two terms are $`O(X^{-8r})`$ if $`z-r\ge7\mu`$.

## Why boundedness on a contour is enough

The Catalan expansion need only converge at observations: there $`|DW/U^2|\ll X^{E-v}`$ after the usual child exclusions if needed. After choosing the number of determinant columns, take a large fixed truncation to make the observational remainder negligible. The finitely many rational functions
```math
 T_{j,n}=Q_j D^{n-1}W^n/U^{2n-1}
```
are then projected separately. On a circle with $`M|W|/|U|^2=O(1)`$, each is $`O(|Q_j|\,|U|/M)`$, with constants allowed to depend on its fixed order. No convergence of the full Catalan series, and no smallness of $`M|W|/|U|^2`$, is needed on this circle. The analytic coefficients have their usual Cauchy radius loss. In an annulus projection the same bound permits a principal flag with exactly zero exponent gain, not a flag with a negative gain multiplied by an unbounded truncation order.

## Zero-free disk without the seventh-jet root-sum cap

Set $`T=2z-p_*-.0001`$, with $`p_*=403h/300+10^{-6}`$. If the nearest clipped root exponent satisfies $`s\le T`$, take a sufficiently small constant multiple of the radius $`X^{-T}`$; there are no poles inside, and $`|U|\asymp M X^{-E}`$. Here $`E\le4T`$ automatically, with no assumption on outer separation and no seventh-jet lower bound. The [exact scalar check](check_4015_four_root_bounded_zero_free.js) shows at the four base vertices
```math
 z-T>7\mu,\qquad v-4T-7(z-T+\mu)>0,\qquad 4T\lt v.
```
The data margin is at least .0065642. Therefore $`|W|/M\ll X^{-8T}\ll X^{-2E}`$ on the contour. The determinant has only analytic columns, with leading saving $`2z-p_*-T=.0001`$. Its bounded-order coefficient estimates use the preceding finite-expansion argument, including when $`E=4T`$ where the genuine smallness test may fail.

This removes the entire zero-free region from the remaining tied-root calculation. A separate pole-side experiment is to enclose all four roots on a radius with $`r<a`$: on this circle $`|U|\asymp M X^{-4r}`$, and the same boundedness conclusion holds when $`v+E>7(z+\mu)+r`$. In particular this can be compatible with the eighth-jet upper bound even though the older strict tail inequality for four retained poles cannot hold at order seven. The interior principal flags and their determinant budget still require separate verification.

## Nearly tied outer pair with small seventh-jet excess

For $`w\ge.04,\ 0\le w-a\le.0001`$ put $`d=s+u+w-I`$, $`I=7(z+\mu)-v`$. In the pole region $`s\ge T`$, the [exact small-excess checker](check_4015_four_root_tied_low_excess.js) accepts 1,308 boxes when $`d\le.0001`$. This does not assert the separated-root jet estimate for tied roots; it explicitly conditions on the measured excess. The ceiling $`a<.13`$ follows from $`3a\le I+.0001`$, verified at all four base vertices. The existing partial circles and one/two-pole rank modes suffice on this restricted domain. Intersect this replay with the existing eighth-jet cap, as implemented.

The complementary high-excess pole region cannot be closed solely by allowing a zero-gain flag for the entire four-pole cluster. There is an exact exponent-space obstruction at $`h=.16101,\ z=h-\mu,\ s=u=w=a=.11`$. This tuple satisfies $`s>T`$, $`E<8(z+\mu)-v`$, and $`d>.0001`$. It has no strictly separated proper prefix of roots. With one joint flag, all monic factors assigned to that flag, and zero exponent gain, the simplex vertex where all columns use the flag has leading saving $`2z-p_*-.11<0`$, independently of the large-circle radius. The witness does not assert that there is a component or a stage with these exponents. It identifies where a new determinant improvement, a discriminant argument, or an additional geometric constraint is needed.
