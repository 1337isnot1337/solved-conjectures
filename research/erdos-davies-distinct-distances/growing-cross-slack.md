# Subexponentially growing cross slack still forces a superlinear palette

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This quantifies the [cross-slack curve obstruction](bounded-cross-slack-curve.md) using the degree dependence and modern progression-free bounds.

Set F(n)=(log n)^(1/6)/log log n for large n. Fix c>0. There are positive constants a,b such that the following holds for sufficiently large n. Suppose disjoint P,Q, each of size at least cn, belong to an isosceles-free planar n-point set A. A common squared-distance list of size at most |Q|+K covers the distance row of each pin in P except for at most B entries, and B<|Q|. If
~~~text
2(B+1)(K+2B+1) ≤ exp(a F(n)),
~~~
then A has at least n exp(b F(n)) distinct distances. This uses Raghavan's [2026 progression-free bound, Theorem 1.4](https://arxiv.org/html/2603.27045v3). If one uses the earlier [Bloom–Sisask bound](https://arxiv.org/abs/2309.02353) instead, the same conclusion holds with F(n)=(log n)^(1/9).

In particular the additive slack of an exact cross list cannot stay below exp(a' F(n)) in any bounded-palette family with both sides linear. Even when both K and B grow, the obstruction applies with B and K up to exp(a' F(n)) for a sufficiently small absolute a'. It does not reach a positive power of n.

## 1. Real progression-free sets and circles

For a 3-term-progression-free set S of m reals, write L=|S−S|/m. Its finitely generated additive subgroup is free abelian. An integer linear functional on that subgroup can avoid zero on the finite set of nonzero elements of 2S−2S: avoid those finitely many proper hyperplanes. Its restriction preserves and reflects all two-term sum equalities, hence all 3-term progressions and difference coincidences. We may therefore assume S is an integer set. The Plünnecke–Ruzsa inequality gives |2S−2S|≤L^4 m (use the summand −S in the initial bound |S+(−S)|≤Lm). [Ruzsa's modeling lemma](https://ecroot.math.gatech.edu/8803/ruzsa_lemma.pdf) supplies a subset of size at least m/2 that is Freiman 2-isomorphic to a subset of a cyclic group of prime order N with N=O(L^4m), by choosing the prime just above the modeling threshold using Bertrand's postulate.

Represent the image by integers in [0,N−1]. Any nontrivial real 3-term progression in these representatives would also be a modular 3-term progression and lift to one in S, so the representatives are progression-free. Raghavan's bound gives
~~~text
m/2 ≤ N exp(−c_0 F(N)).
~~~
Since N≥m/2 and F is eventually increasing, and F(m/2) is asymptotic to F(m), the upper bound on N now yields L≥exp(c_1 F(m)) for some absolute c_1>0 and all sufficiently large m. The same calculation works with the Bloom–Sisask choice of F. This is the modeling route to the circle bound; it does not assume planar projection preserves the no-isosceles property.

In an isosceles-free set of m points on a circle, a half-open semicircle contains at least m/2 of them. Its angular representatives are progression-free because an angular midpoint would be equidistant from the outer two points. On this interval the chord map is strictly increasing in the absolute angle difference. The progression-free difference bound therefore gives at least m exp(c_2 F(m)) distinct distances on the circle for a smaller absolute c_2, absorbing the constant losses.

## 2. Polynomial degree accounting

The proof in [the cross-slack note](bounded-cross-slack-curve.md) constructs a polynomial of degree d=2(B+1)(K+2B+1) containing all P. Its leading homogeneous part is a nonzero multiple of a power of x²+y². In particular it has no real line component, since its restriction to an affine line retains a nonzero leading coefficient. A circle component contributes a quadratic factor, by Bézout. There are at most d/2 such circles.

If at least |P|/2 are on the union of the circle components, some circle has at least |P|/d≥cn/d points. If d≤exp(a F(n)), then log(cn/d)=(1−o(1))log n uniformly in this range, and F(cn/d)=(1−o(1))F(n). The circle bound gives at least (cn/d) exp((c_2−o(1))F(n)) distances. With a<c_2/4 this exceeds n exp(b F(n)) for a suitable b>0.

Otherwise at least |P|/2 points are on the zero set after all circle factors are removed. This remaining curve has no line or circle component and has degree at most d. Use [Pach–de Zeeuw, Theorem 1.1 and the explicit degree remark](https://arxiv.org/pdf/1308.0177#page=13): their proof gives an absolute constant times d^(-7) times the point count to the 4/3 power (the remark gives exponent 20/3). Here the result is at least n^(4/3−o(1)), which is larger than n exp(b F(n)). This proves the stated quantitative obstruction.

## 3. Consequence near the global linear floor

For the global palette use the one-sided [self-pin version](palette-curves.md), which has degree 2(Δ−n+2) and the same leading homogeneous form. The degree argument above, with all n pins, then shows that for some a''>0, every sufficiently large isosceles-free n-point set satisfies
~~~text
Δ(A) ≥ (n−1) + exp(a'' F(n)).
~~~
Indeed if the slack were at most this exponential for a'' small enough, the degree argument would imply Δ(A)≥n exp(b F(n)), contradicting the assumed slack. This is still an additive surplus, not a lower bound of order ω(n) without an additional palette hypothesis.

**Remaining gap.** The strongest unconditional conclusion here remains very near the linear floor. General linear excess generates curves of degree Θ(n) already with no row outliers. The Pach–de Zeeuw step alone could handle some polynomial degrees, but circle components are the current bottleneck. No assertion is made that the exact general conjecture is resolved.
