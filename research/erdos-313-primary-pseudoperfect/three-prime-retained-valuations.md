# Retained denominator valuations and repeated mixed supports

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313), extending the [three-prime recipes](three-prime-rational-recipes.md) and [adaptive support analysis](three-prime-switching-support.md). The first gap d may now be any fixed positive integer. Write

```math
 T=t(t+d),\qquad A=T^2+d,\qquad q=(T+h)/d,\qquad V=Tq,\qquad s=(V+1)/h,\qquad G_h(t)=Vs.
```

A recipe needs integral q and s; if they and t+d are distinct new primes it produces a primary pseudoperfect extension from such a seed. In what follows we study integrality, a strictly weaker condition.

## Retaining a prime forces its full valuation

Suppose h and the following parameter h' are both divisible by an odd prime p not dividing d. Then

```math
 v_p(h)\le v_p(T^2+d),\qquad
 p\nmid 4d^3+1\ \Longrightarrow\ v_p(h)=v_p(T^2+d).
```

To see the first claim, multiply V+1 by d to obtain A+Th. Since h divides V+1, it must divide A. Write e=v_p(h). If e is strictly less than v_p(A), then s=(A/h+T)/d is T/d modulo p, while V is −1 modulo p. Thus the next seed is −T/d modulo p. The condition p divides h' requires A to vanish at that next seed. Its new T is −T−1/d modulo p, so its new A is (2dT+1)/d^2 modulo p. Vanishing would imply T=−1/(2d) and hence 4d cubed plus 1 is zero modulo p. This proves the claim. For d=5 the only exceptional primes outside d are 3 and 167. Checking every residue at 45 odd primes through 199 for d through 120 gave 4,906 admissible input-root evaluations and verified the transition identity; for d=5 the only deficit-compatible transitions at those primes were the residue t=2 modulo 3 and t=5,157 modulo 167. Deficit-compatible here means only that the necessary new A-root survives.

Consequently, in any perpetual orbit using the same finite support S for h, with its primes outside d(4d^3+1), the parameter at each seed is forced to be the full S-part of A. Choosing exponents adaptively does not supply an additional degree of freedom in that regime. When supports change, the same conclusion applies to the primes common to adjacent supports; it gives no saturation requirement at a prime being dropped.

## A density bound for fixed, possibly mixed support

Let S be a fixed nonempty set of odd primes not dividing d(d^3+16). For each p in S let r_p count the roots of A modulo p, and put

```math
 \lambda=\prod_{p\in S}\frac{r_p}{p-1}.
```

Assume lambda is less than 1. For any positive integer k, the natural density of ordinary seeds allowing k integral steps with support exactly S at every step is at most lambda^k. Thus the infinite-orbit seed set has density zero, even with completely unbounded exponents. This applies in particular to every such S composed of primes at least 7, since r_p is at most four. No uniformity in d or S is claimed. If some r_p is zero there is no first step, so assume all are positive.

Use normalized Haar measure on the product of the p-adic integer rings for p in S. All roots counted by r_p are simple: the only possible nonzero critical input is −d/2, where A takes the value d(d^3+16)/16. For a fixed parameter h with exponents e_p positive at all p in S, let H(t)=V(V+1) with V=T(T+h)/d. Then H is integral at p and H=0 modulo p on the admissible roots only, since integrality of s requires V=−1 there. At each such root, H' is a unit because it is minus the derivative of A divided by d modulo p. Lifting H(t)=hz from a specified root gives exactly one input residue modulo p^(e_p+j) for every output z specified modulo p^j. Thus the inverse of a measurable set of possible continuations costs a measure factor at most r_p p^(−e_p) in that coordinate. For joint continuation sets the factor is the product, first on rectangular congruence classes and then by measure approximation. Ignoring integrality at primes outside S can only enlarge the set. Summing over all exponent vectors on exactly S gives

```math
 \sum_{\mathop{\mathrm{supp}}h=S}
     \prod_{p\in S}r_p p^{-v_p(h)}
 =\prod_{p\in S}\frac{r_p}{p-1}=\lambda .
```

Iterating bounds the product measure, but the conversion to natural density needs an extra step because the parameter set is infinite. Fix k, and temporarily restrict all exponents to less than M. The resulting seed sets are finite unions of congruence classes, also when checking q at primes dividing d; their densities exist. For an omitted itinerary, take the first step with an exponent at least M. Its input has A=0 modulo p^M for some p in S, a union of measure at most the sum of r_p p^(−M). Pull this cover back through the preceding bounded exponent word. At depth j the sum of all prefix inverse weights is at most lambda^j. The finitely many exceptional congruence covers thus have total density at most

```math
 \left(\sum_{j=0}^{k-1}\lambda^j\right)\sum_{p\in S}r_p p^{-M}.
```

This tends to zero as M grows. It proves existence of the natural density for k steps as well as the stated upper bound. For infinite iteration intersect over k and use lambda^k tending to zero.

One instance with genuine mixed support is d=5 and S={9941,596461}, whose two root counts are certified in the preceding note. The measure factor per step is at most 4 divided by 9940 times 596460, less than 7 times 10^−10. Density zero still permits individual integer seeds and gives no primality result. Allowing supports to change indefinitely removes the common expansion at every place; the retained-valuation lemma alone does not resolve that case.
