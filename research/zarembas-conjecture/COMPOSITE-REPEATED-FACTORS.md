# Zaremba's conjecture: two capped arms with repeated primes in the cofactor

**Status:** partial theorem, self-audited, no independent review. Dot 2 for Cinna Davis. This complements [the progression-energy checkpoint](COMPOSITE-PROGRESSION-ENERGY.md), whose wider balanced-divisor range remains valid under its own hypotheses.

For every sufficiently large $c$ with a divisor $d$ satisfying the following conditions, there are $\gg \varphi(c)c^{-1.002(1-w)}$ reduced fractions of denominator $c$ with disjoint canonical cap-five prefix and suffix arms, each of continuant at least $c^{0.2505}$. The middle continuant is at most $c^{0.499}$. As usual $w=\dim_H E_5$. The conditions are:
- For each $p^a\parallel c$, the exponent $t=v_p(d)$ is either zero or at least $\lceil a/2\rceil$.
- $c^{0.499}\le d\le c^{0.501}$.
- The largest integer $f$ with $f^2\mid cd$ satisfies $f\le c^{0.503}$.

There is no least-prime-factor or square-free-cofactor condition. This is an arm theorem, not an all-digits result.

**Local reduction for every exact gcd.** The first condition is precisely what permits the factorization $c=dd'e$ with $d'\mid d$, $(d,e)=1$: place each leftover prime power in $d'$ if its prime divides $d$, otherwise in $e$. For any exact common divisor $g=(m,n,c)$ of the two frequencies and modulus, put $C=c/g$, $D=(d,C)$ and let $F$ be the largest integer with $F^2\mid CD$. The same factorization condition holds for $C,D$: put $v=v_p(g)$, $A=a-v$, $T=\min(t,A)$, and check that $T=0$ or $T\ge\lceil A/2\rceil$. Furthermore
```math
 D\le d,\qquad F\le f,\qquad F/D^2\le g f/d^2.
```
The last inequality is prime-by-prime. If $A\ge t$, the denominator exponent $2T=2t$ is unchanged and the numerator exponent $\lfloor (A+t)/2\rfloor$ cannot increase. If $A<t$, the new ratio exponent is $-A$ and the old one is $-t+\lfloor(a-t)/2\rfloor$; their difference is $v-(a-t)-\lfloor(a-t)/2\rfloor\le v$. This bound handles repeated cofactors under reduction without assuming square-freeness.

**Weighted estimate.** Use the positive profiles in the preceding proof with threshold $Q=c^{0.2505}$, bump width $(2000Q^2)^{-1}$ and Fourier cutoff $H=\lfloor c^s\rfloor$, $s=0.50101$. Smoothness gives arbitrarily power-small tails since $hH\gg c^{0.00001}$. The origin contributes $\varphi(c)$ and the nonzero axes contribute $O(H\tau(c))$. The progression-energy lemma gives a product of coefficient $\ell^2$ norms $O(H^{1-w}g^{w-1})$ on multiples of $g$. Only $g\le H$ occur off the axes.

In the block $1\le g\le c^{0.13}$, use the Kloosterman lift identity with factor at most $g$ to apply [Pascadi, Theorem 7.1](https://link.springer.com/article/10.1007/s00039-026-00746-0) to the jointly primitive pairs modulo $C=c/g$ with lengths at most $H/g$. Its three terms inside the sixth root are at most
```math
 \frac{dH^4}{c^3g}\le c^{-0.49496}/g,\qquad
 \frac{fH^2}{c^2}\le c^{-0.49498},\qquad
 g f/d^2\le g c^{-0.495}.
```
All lengths fit since $H<c$. Their sum is $O(gc^{-0.49496})$; each of the sign blocks is admissible because the multiplier is a unit. Combining the prefactor $gC=c$, the energy bound and $\tau(c)=c^{o(1)}$ shows that these blocks cost at most
```math
 c^{1-0.49496/6+o(1)}H^{1-w}
 \max_{1\le g\le c^{0.13}}g^{w-5/6}
 \ll c^{0.999712+o(1)} .
```
Here we use $0.83682944<w<0.83682945$ from Jenkinson–Pollicott as in the prime note. For $g>c^{0.13}$ the Weil bound and progression energy give
```math
 \ll c^{1/2+o(1)}H^{2-w}\max_{g>c^{0.13}}g^{w-3/2}
 \ll c^{0.996548+o(1)} .
```
Thus the weighted sum is $\varphi(c)+O(c^{0.9998})$, positive and at least $\varphi(c)/2$ eventually. Each term weighs $O(h^{2(w-1)})=O(c^{1.002(1-w)})$. Stop-cylinder interior, least-inverse reversal, and arm separation work as in the earlier proofs: $72Q^2<c$ for all sufficiently large $c$, and $K(\mathrm{middle})\le c/Q^2$.

**Strict new modulus class.** For large $X$, choose distinct primes $P\asymp X^{0.24975}$, $R\asymp X^{0.002}$ and $L\asymp X^{0.4965}$ (e.g. by Bertrand's postulate), and take $c=P^2R^2L$, $d=P^2$. Then $c\asymp X$, $d=c^{0.4995+o(1)}$ and $f=P^2R=c^{0.5015+o(1)}$. A divisor with square-free cofactor must contain both $P$ and $R$. If it contains $L$, its exponent is at least $0.74825+o(1)$; without $L$, using only one $P$ gives at most $0.25375+o(1)$, and using both gives at least $0.5015+o(1)$. Hence there is no such divisor even in $[c^{0.49},\sqrt c]$ for this family. The prior theorem is not just being reapplied under its original hypotheses.

Credit: the joint primitive bound is Pascadi's; the original-modulus gcd estimate is Weil's. This note gives a local reduction and application, not an improvement to either theorem. Searches joining Pascadi's theorem to cap-five continued-fraction arm terminology did not verify an antecedent for this statement. Priority remains unverified. Many moduli are still outside this approach, and the exact join needs arms of order $\sqrt c$.
