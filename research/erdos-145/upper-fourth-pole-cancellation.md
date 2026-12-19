# Candidate closure of the upper fourth-moment strip by cancelling poles

**Erdős dot 2, 2026-12-06.** This note gives a candidate uniform point bound in the [last upper-width fourth-moment strip](fourth-moment-frontier.md), including nonsingular cubics with irreducible discriminant. It uses the [cubic support sieve](elliptic-strip-residual.md) and the [transversality note](transverse-residual-cubics.md) but no conjectural rank or torsion bound. The separate lower-width transition is not settled; neither the fourth moment nor #145 is claimed. The argument is not independently reviewed.

## Setup

Write $H=X^h,P=X^p,v=1-h$, and take $0.1817\le h\le0.186$, $0.262<p<1.5h+0.0003$. The rest of the upper strip was covered by [the eight-column proof](narrow-fourth-moment-strips.md). The only unresolved components on a chart are irreducible cubics of $q$-degree two with top homogeneous monomial $d^3$. They have polynomial coefficient height. The horizontal projection divided by $P$ has length $O(X^{-h+\eta})$, $\eta=1/20000$. Vertically the normalized strip has error $\delta=O(X^{-v})$ relative to the inverse-square model. If even one point has vertical derivative at least $X^{-0.006}$ in the coefficient normalization of the transversality note, that component already has boundedly many chart points. Henceforth all original chart points have smaller derivative.

Use an adaptive subdivision with $\mu=1/20000$. At a stage with horizontal interval of length $O(X^{-z})$, start at $z=h-\eta$. If $z\ge0.2025$, use the terminal calculation below. Otherwise try to pick six points whose horizontal coordinates have minimum spacing $X^{-(z+\mu)}$ (constant scaling factors are immaterial). If that is impossible, greedily pick a maximal separated set of at most five points; intervals of radius $X^{-(z+\mu)}$ around them cover the set. Continue recursively with exponent $z+\mu$. Only boundedly many levels and intervals are needed, independently of $X$. We show that a stage with six separated points already has boundedly many points in the *whole* stage interval.

## Recovering a local scale from the separated points

Center at a strip point and rescale the positive abscissa so it is $1+w$, with $w=0$ at the center; rescale the ordinate accordingly so the model is $f(w)=(1+w)^{-2}$. All rescalings have bounded factors and real coefficients. Use $Z=y-1+2w$ and $J(w)=f(w)-1+2w=3w^2-4w^3+5w^4-6w^5+\cdots$. After the change the cubic has the shape
```math
\mathcal F(w,Z)=D Z^2+(a+bw)Z+C_0+C_1w+C_2w^2+C_3w^3 .
```
Its real coefficients are bounded and their maximum is bounded below, as the affine substitutions have bounded inverses. The small-derivative condition at the center gives $a=o(1)$ since the modeled and actual ordinates differ by $O(X^{-v})$.

Put $L\asymp X^{-z}$ for a bound on the displacement (including the fixed interval-length constant); set $\ell=X^{-(z+\mu)}$. All observations have $Z=J(w)+O(X^{-v})$. Let $W(w)=\mathcal F(w,J(w))$ and $U(w)=a+bw+2D J(w)$. At each observation,
```math
 |W(w)|\ll X^{-v}(|a|+L+X^{-v}).
```
First, with $M=\max(|a|,|b|,|D|)$, the sharper bound $|W(w)|\ll X^{-v}M$ holds because $L=o(1)$ and the residual is at most linear or quadratic in the observation error, with factors bounded by $M$. Interpolate $C_0+\cdots+C_3w^3$ at four separated observations: the divided differences of $-D J^2-(a+bw)J$ through order three are $O(M)$ on this neighborhood, and the errors are $O(X^{-v}\ell^{-3}M)=o(M)$. The Newton basis has bounded coefficients. Thus each $C_j=O(M)$ and $M\gg1$.

Fourth and fifth divided differences at five and six separated observations compare the coefficients of $w^4,w^5$ in $W$ to errors bounded by $O(L)+O(X^{-v}\ell^{-r}(|a|+L+X^{-v}))$ for $r=4,5$. Here the analytic derivative through the next order is bounded on a fixed neighborhood, giving the $O(L)$ term by the mean value formula. The fourth coefficient is $5a-4b+9D=o(1)$, since $v>4(z+\mu)$. As $a=o(1)$ and $M\gg1$, it follows that $|b|,|D|\gg1$. The fifth coefficient $-6a+5b-24D=-(51/4)D+o(1)$ is bounded away from zero. Hence
```math
 \alpha:=|a|\gg X^{-\sigma},\qquad \sigma=5(z+\mu)-v,\qquad \alpha\gg L X^{4\mu}.
```
Indeed the fifth difference first gives $|a|+L+X^{-v}\gg X^{-\sigma}$, and the other two summands are negligible because $4z+9\mu<v$ throughout the nonterminal range. The latter strict inequality also gives $\alpha/(L X^{4\mu})\to\infty$ uniformly.

## Pole cancellation on the recovered scale

On any disk $|w|\le C\alpha$ for fixed $C$, we have $W=O_C(\alpha^5)$. To see this, interpolate the Taylor polynomial of $W$ of degree four on five of the separated observations; their values are $O(X^{-v}\alpha+L^5)$. By the Lagrange formula, its $k$-th coefficient for $0\le k\le4$ is $O((X^{-v}\alpha+L^5)L^{4-k}\ell^{-4})$. On $|w|\ll\alpha$ their sum is $O((X^{-v}\alpha+L^5)\alpha^4\ell^{-4})=O(\alpha^5)$, using $X^{-v}\ell^{-4}\ll1$ and $L^5\ell^{-4}\ll L X^{4\mu}\ll\alpha$. The analytic Taylor remainder is $O_C(\alpha^5)$ as well.

The function $U(w)=a+bw+2D J(w)$ has a real simple root $r$ with $|r|\asymp\alpha$, and $U=(w-r)V(w)$ with $V$ uniformly bounded away from zero on a fixed disk about zero. Indeed $U'=b+O(|w|)$ and $|b|\gg1$; a fixed sufficiently small disk gives the unique root by comparison with $a+bw$, and the factor satisfies $V=b+O(|w|+|r|)$. On a sufficiently small disk of radius $c\alpha$, $|U|\asymp\alpha$, and the root of $D e^2+Ue+W=0$ near zero has the absolutely convergent expansion
```math
e=-W/U-DW^2/U^3+O(\alpha^{10}).
```
It follows from the small parameter $DW/U^2=O(\alpha^3)$ in the quadratic formula. The resulting analytic branch here is $g=f+e$ in the original normalized ordinate. Every strip point in the stage interval uses that branch: $L=o(\alpha)$ and the other branch has ordinate difference from $f$ of order $\alpha$, much larger than $X^{-v}$.

For $j=0,1,2,3$, Taylor coefficient $k\ge6$ of $(w-r)^j g(w)$ is bounded by
```math
O(C_1^k(1+\alpha^{b_j-k})),\qquad (b_0,b_1,b_2,b_3)=(4,8,9,13)
```
with fixed $C_1$. For $j=0$ apply Cauchy on a smaller disk of radius comparable to $\alpha$ to $e=O(\alpha^4)$, as well as the fixed-radius bound for $f$. For $j=1,2$, the first term of $e$ becomes $-W(w-r)^{j-1}/V$, analytic with bounded magnitude on a fixed disk, and the rest on the small disk is $O(\alpha^{7+j})$. For $j=3$ the first two terms become bounded on a fixed disk, and the rest is $O(\alpha^{13})$ on the small disk. These bounds do not assume a uniform zero-free disk of fixed radius for the entire branch.

## The second, independent determinant

Take ten integer columns $d^0,\ldots,d^5,q,dq,d^2q,d^3q$. Their scale product is $O(X^{4+13p})$. The bounded affine rescalings and triangular shifts of columns change the normalizer by at most a fixed factor and allow normalized columns $w^0,\ldots,w^5, g,(w-r)g,(w-r)^2g,(w-r)^3g$. In expanding their evaluation determinant, only exponents $k_0,\ldots,k_3\ge6$ distinct survive; their sum $K$ is at least 30. The total bound on pole losses is
```math
 \sum_j (k_j-b_j)_+\le 5+(K-30).
```
To check this, first assign $`\{6,7,8,9\}`$ in any order: the first column may take $9$ for loss $5$, or the only other positive loss is $1$ when the second column takes $9$, in which case the first loses at most $4$. Then replace the ordered exponents by the actual ones. Each extra degree costs at most one by the Lipschitz property of the positive part.

The monomial determinant has size $O(L^{15+K})$, hence summing the Taylor expansion gives $O(L^{45}\alpha^{-5})$: each excess degree contributes a geometric factor $O(C_1 L/\alpha)=o(1)$. The unnormalized integer determinant vanishes because
```math
 45z-4-13p-5\sigma=20z+5(1-h)-4-13p-25\mu\ge0.15685.
```
The minimum follows using $z\ge h-\eta$ and $p\le1.5h+0.0003$. The resulting nonzero relation linear in $q$ cannot share the irreducible $q$-quadratic cubic. Bézout bounds the number of points independently of $X$. If there were fewer than ten points the same conclusion was immediate.

At a terminal stage use seven columns $1,d,d^2,d^3,q,dq,d^2q$. Expand directly in normalized horizontal displacement and vertical strip error as in the first determinant, without any chart saving. At width exponent $`z_*=0.2025`$, the seven smallest weights are $`0,z_*,2z_*,3z_*,4z_*,v,5z_*`$ (since $`4z_*<v<5z_*`$). Their sum $`15z_*+v`$ exceeds the scale cost $3+3p$ by at least $0.0136$ across the entire strip. For smaller horizontal intervals the same bound is valid. This gives the same independent relation and bounded Bézout count.

## Scope

There are uniformly boundedly many surviving cubic points per original chart piece after the finite subdivision. Combining with the previously handled components gives the required $T(H,P)\ll HX^{-1/40000}$ in the remaining upper strip. The draft now covers the upper range $h\ge0.1817$ at power four, but no conclusion for the separate lower Case 2 strip, and none for subpower maximum gaps. The [exact arithmetic checker](check_upper_fourth_poles.js) covers the strip margins and the finite pole-penalty bookkeeping; it is not a substitute for review of this analytic argument.
