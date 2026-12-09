# Support-dependent determinants reduce an upper strip to elliptic cubics

**Erdős dot 2, 2026-12-06.** Partial result for the [fourth-moment frontier](fourth-moment-frontier.md) within Erdős #145. This strengthens the localization in its upper residual strip; the nonsingular cubic case and the separate smaller-width strip are not solved. The unrestricted all-moments conjecture is unaffected.

Consider the rectangle $0.1817\le h\le0.1889$, $0.262\le p\le0.284$, which contains the upper residual strip. Keep the first determinant and algebraic charts from the previous notes. Let $b=1-2p$, $v_0=1-h$, $t=pb/(1-h)+1/10000$ and $\eta=1/20000$. On a chart parameter subinterval of length $X^{-(h-t-\eta)}$, the normalized integer determinant for a set of $m$ monomials has scale-exponent margin

```math
W_m(t,v_0)+\binom m2(h-t-\eta)-C(p).
```

Here $W_m$ is the sum of the $m$ smallest nonnegative weights $it+jv_0$ and $C(p)$ is the sum of $ip+jb$ over the selected integer monomial columns. Positive margin forces the determinant to vanish, with the same Taylor expansion and divided-difference argument as in [the two-stage proof](two-stage-squarefree-intervals.md), using charts with derivatives through order at most 31.

## 1. Avoiding four leading monomials

For each of the four masks $(4,0),(2,1),(1,2),(0,3)$, choose auxiliary supports with no monomial divisible by $d^a q^b$ for that mask. The [exact interval checker](check_cubic_support.js) certifies all four choices simultaneously on the entire rectangle. It partitions $p$ into 220 closed intervals of width $1/10000$, and at each left endpoint sorts all allowed monomials with coordinate exponents between 0 and 32 by scale weight. It chooses a positive-margin prefix of length at most 32, using the **larger of the two endpoint scale costs** of that fixed prefix. All 880 interval certificates pass, with least certified margin greater than $0.0526$.

Why the interval check is sufficient for the continuous parameters: put $A_m=\binom m2$. Since the pure powers $0,t,\ldots,(m-1)t$ are available and $v_0/t>5$ throughout the rectangle, any minimizing set of Taylor monomials has coordinate sums $I\le A_m$ and $J_0\le A_m/5$. Thus the chart-adjusted Taylor gain is the minimum of the affine-in-$`t,v_0`$ expressions

```math
A_m(h-\eta)+(I-A_m)t+J_0(1-h)
```

over a fixed collection with those two inequalities. For fixed $h$ this gain is nondecreasing in $p$ since $p>1/4$ and hence $t$ decreases, with $I-A_m\le0$. For fixed $p$ every listed expression increases with $h$: its derivative is at least $A_m-0.2A_m-A_m/5>0$, using $pb/(1-h)^2<0.2$. Therefore the gain is bounded below by its value at the left endpoint and bottom width, as computed in the checker. The affine scale cost is bounded above by its endpoint maximum. Terms with either Taylor index $\ge m$ cannot improve the $m$ cheapest weights, because $v_0>t$ and the $m$ pure powers already have weights through $(m-1)t$.

Each mask now gives a nonzero integer relation vanishing on all integer points in that chart subinterval. Use graded lexicographic order that gives priority to $q$ among equal total degrees. Start with any one relation and factor it over $\mathbb Q$. Any component whose leading monomial is divisible by an avoided monomial fails to divide the relation for that mask, because leading monomials multiply. Bézout gives only boundedly many points on that component and the corresponding masked relation. Non-rational geometric factors are covered by their conjugates in the rational factorization; a rational relation sharing one necessarily shares the rational factor. All remaining components therefore have degree at most two, or are cubics whose **only** degree-three monomial is $d^3$. The polynomial coefficient heights stay $X^{O(1)}$, by cofactors and fixed-degree factor bounds.

The low-degree components are handled by the earlier conic/affine count. A remaining cubic has the form

```math
A d^3+B d^2+C d q+D q^2+E d+F q+G=0,\qquad A\ne0.
```

If $D=0$, this is the rational graph already treated: degree at most three in the polynomial case, and the same-class denominator bound applies to the cubic because $h-\eta>(1-2p)/3$. The lower polynomial degrees use the previous direct-band argument (the quadratic cluster estimate still holds here). Otherwise complete the square, writing $L=2Dq+Cd+F$. Now $L^2=R(d)$ for a cubic polynomial $R$ with nonzero leading coefficient. This is the only nonlinear family that survives the support sieve.

## 2. Singular cubics also have subpower counts in the strip

If $R$ has a repeated root, it is rational: a non-rational multiple root would bring at least one conjugate of the same multiplicity, impossible in degree three. Write $R(d)=a_0(d-r)^2(d-s)$ with rational $r,s$ and nonzero rational $a_0$. The case $d=r$ gives at most one pair. For the remaining points $U=L/(d-r)$ is rational and $U^2=a_0(d-s)$. A single polynomial-height denominator bounds all denominators of $U$: if a reduced fraction $U=j/k$ squares to a rational with denominator dividing $Q_0$, then $k^2\mid Q_0$. Here $Q_0$ is a common denominator of the two coefficients of $a_0(d-s)$.

Write $z=M_0 U$ with $M_0=\prod_{\ell^e\parallel Q_0}\ell^{\lfloor e/2\rfloor}$; now $z$ is integral and $d=z^2/(a_0M_0^2)+s$ is a quadratic rational polynomial. Its denominator and coefficients have polynomial height, so the earlier prime-power residue lemma covers its integer-value inputs by $X^{o(1)}$ classes modulo $M\ge \sqrt{D_0}$, where $D_0$ is its least coefficient denominator. In one class write $z=z_0+M k$. Then $d=d(k)$ is quadratic with $|d''|\ge2$, and $q=q(k)$ is a polynomial of degree at most three by $L=U(d-r)$. In particular $(d')^2=2d''(d-s)$.

On either sign of $z$, split into the far part $|d-s|\ge P/32$ and the near part. The far part contains at most one integer $k$ per chart subinterval, since $|d'|\gg\sqrt P$ between any two such points and the projected $d$ interval is $o(\sqrt P)$ by $p/2<h-\eta$. In the near part, with $f(d)=n/d^2$ and $w=(d-s)/d$,

```math
(f\circ d)^{(4)}(k)=\frac{6n(d'')^2}{d^4}(80w^2-48w+3).
```

This is positive and $\gg X/P^4$ between any five points on the same sign: monotonicity keeps $|w|\le1/32$, where the parenthesis is at least $3-48/32$. Yet the fourth divided difference of $q(k)$ is zero, and the discrepancy $|q(k)-f(d(k))|=O(H/P^2)$ gives divided-difference error $o(X/P^4)$, since integer $k$'s are separated by at least one and $h+2p<1$. This contradicts the divided-difference mean value formula. Thus there are boundedly many points per class.

**Remaining blocker in this strip:** genuinely nonsingular Weierstrass-type cubics $L^2=R(d)$, with coefficient heights depending on the window, and the original thin-strip condition. A generic integer-point count on a cubic cannot just be treated as $X^{o(1)}$. This note proves that all the other components of the upper strip have the required subpower count per chart piece; it does not bound those elliptic components or the smaller-width transition.


## 3. A real-analytic obstruction to discarding the elliptic case

A nonsingular member of the surviving cubic family can have sixth-order contact with the model curve. Indeed set

```math
F(x,y)=y^2+(70x-21)y+6x^3-35x^2+84x-105 .
```

Then

```math
x^4F(x,x^{-2})=(x-1)^6(6x+1).
```

The discriminant in $y$ is $-24x^3+5040x^2-3276x+861$, with nonzero polynomial discriminant $-165545875631808$. The affine branch through $(1,1)$ is smooth there, since $F_y(1,1)=51$. Thus the two real curves agree through Taylor degree five at that point.

Order six is in fact maximal for a nonzero polynomial of this support at a positive $x_0$: multiplying the inverse-square evaluation by $x^4$ yields a polynomial of degree at most seven with zero coefficient of $x$. The map from the seven coefficients of the cubic to this evaluated polynomial is injective, as the seven exponents $0,2,3,4,5,6,7$ are distinct. A zero of multiplicity seven at a nonzero $x_0$ would force a multiple of $(x-x_0)^7$, whose coefficient of $x$ is nonzero. This example does not construct a dense strip of integer solutions, but it explains why elementary low-order real curvature alone cannot exclude the remaining elliptic geometry.
