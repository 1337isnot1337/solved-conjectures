# Quadratic factors in the triple determinant

**Status:** Unconditional improvement of the finite-range count for Erdős #208. The maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

The [higher-degree triple determinant](higher-degree-triple-determinant.md) loses half its saving on factors quadratic in the cofactor $v$. A second determinant in the lift coordinate raises the relative-density threshold to $8109/20000$ and lowers the upper counting exponent floor to $11891/20000$.

Use the notation of the triple argument. Fix $p,q$, put $M=p^2q^2$ and let $B_0$ be a unit modulo $M$. The third prime is $r=r_0+x$, with $x$ in an interval of length $X^\lambda<\min(p,q)$. The cofactor $v$ has size $O(X^\nu)$, with $\nu<\kappa$ and $M\asymp X^\kappa$. We count points on a primitive irreducible factor

```math
G(x,v)=A(x)v^2+B(x)v+C(x)=0,\qquad r^2v\equiv B_0\pmod M .
```

Degrees are bounded and the coefficients have size $X^{O(1)}$. In particular each $r$ has at most one admissible $v$ for large $X$.

## Extracting square classes from the discriminant

Put $\Delta=B^2-4AC$. At every integral point $\Delta(x)=(2A(x)v+B(x))^2$. Factor

```math
\Delta(x)=c\,R(x)^2\prod_{i=1}^j f_i(x)
```

over the integers, with $c\ne0$, and distinct primitive irreducible factors $f_i$. The zero values of the factors and of $A$ account for only a bounded number of $x$. For every other point the signed squarefree part $d_i$ of $f_i(x)$ is supported on the primes dividing

```math
c\prod_{k\ne i}\mathop{\mathrm{Res}}(f_i,f_k).
```

Indeed, a prime of odd valuation in $f_i(x)$ must divide $c$ or a second factor. A prime dividing two evaluations divides their nonzero resultant by the integer Bézout identity. The displayed integer has size $X^{O(1)}$ because the degrees are bounded, and the factors have polynomially bounded heights, for instance by the univariate root bound. Thus for each $i$ there are $X^{o(1)}$ choices of $d_i$, and $f_i(x)=d_i t_i^2$ for an integer $t_i$.

A quadratic $f_i=ax^2+bx+c_0$ gives

```math
(2ax+b)^2-4ad_i t_i^2=b^2-4ac_0\ne0 .
```

Two distinct linear factors $a_i x+b_i=d_i t_i^2$ give

```math
a_2d_1t_1^2-a_1d_2t_2^2=a_2b_1-a_1b_2\ne0 .
```

After multiplication by $a_2d_1$ the latter has the same form $U^2-dV^2=N$. All coefficients and variables have size $X^{O(1)}$, and $d,N$ are nonzero integers. For positive square $d$, factor the difference of squares. Otherwise $`U+\sqrt d\,V`$ is an algebraic integer of norm $N$ in a quadratic field. There are at most $\prod_{p^e\parallel |N|}(e+1)^2$ ideals of that norm, by unique factorization of ideals and the at most two prime ideals over each rational prime. Two generators of one ideal differ by a unit. In an imaginary quadratic field there are at most six units. In a real quadratic field the logarithms of the absolute values of distinct positive-size units are separated by an absolute positive constant: the least absolute value greater than one is at least the golden ratio, by the integer trace and norm $\pm1$. Both embeddings of $`U+\sqrt d\,V`$ have absolute values between $X^{-O(1)}$ and $X^{O(1)}$ since their product is the nonzero integer $N$. Hence each ideal admits $O(\log X)$ eligible generators. The total is $X^{o(1)}$. Recover $x$ from $U$ in the first equation and from $t_1^2$ in the second.

It follows that a quadratic irreducible factor or two distinct linear factors in the squarefree part of $\Delta$ suffice for an $X^{o(1)}$ point count in the original prime interval.

## One linear factor

Suppose $ax+b$ is a primitive linear factor of the squarefree part. For each of the $X^{o(1)}$ possible signed squarefree parts $d$, write $ax+b=d t^2$. The congruence $d t^2\equiv b\pmod{|a|}$ has no solutions unless $\gcd(a,d)=1$, since $\gcd(a,b)=1$. For $|a|>1$ the roots are units and there are at most $2^{\omega(|a|)+1}$ residue classes, by the elementary root counts modulo prime powers. For $|a|=1$ there is one class. Write $t=t_0+a u$ on each. Then

```math
x(u)=\frac{dt_0^2-b}{a}+2dt_0u+da u^2
```

is integral and quadratic. The restriction on $x$ puts $u$ in at most two intervals of length $O(1+X^{\lambda/2})$, by completing the square. An integer translation of $u$ centers each interval. The parameters $t_0,u$ and the coefficients after substitution and translation remain of size $X^{O(1)}$.

Factor $G(x(u),v)$, which has degree at most two in $v$. For an absolutely irreducible quadratic factor use [Heath-Brown's box estimate](higher-degree-triple-determinant.md#counting-points-on-the-factors) with $u$-width $O(1+X^{\lambda/2})$ and $v$-height $O(X^\nu)$. Its weight $T$ is at least the square of the $v$-height, giving $X^{\lambda/4+o(1)}$ points. A geometrically reducible factor irreducible over $\mathbb Q$ has only a bounded number of rational points by Bézout on conjugate components. A factor depending only on $u$ also gives a bounded number of points. For a $v$-linear factor $D(u)v+E(u)$ with nonconstant $D$, the nonzero resultant controls the divisor values $D(u)$ as in the original argument, giving $X^{o(1)}$ points.

For constant nonzero $D$, reduce $r(u)^2 E(u)+B_0 D$ modulo $p$. If $r(u)$ is constant modulo $p$, the original $r$-interval of length less than $p$ then contains at most one eligible $r$. Otherwise the polynomial is nonzero modulo $p$. For $p\nmid D$ its product term is either zero or nonconstant. For $p\mid D$ primitivity makes $E$ nonzero modulo $p$. Its roots therefore give a bounded number of $u$ in each short interval. This proves $X^{\lambda/4+o(1)}$ for any squarefree discriminant with a linear factor.

If the squarefree polynomial part is just that linear factor, the sign and constant of $d$ can be fixed from $c$ in the discriminant factorization. In that case $\Delta(x(u))$ is a square in $\mathbb Q(u)$, so the specialized cofactor polynomial splits over $\mathbb Q(u)$. Its primitive factors in $\mathbb Q[u,v]$ have $v$-degree at most one and the earlier argument gives $X^{o(1)}$ points.

## Using the smaller lift coordinate

Let $z=(r^2v-B_0)/M$ with $0\le B_0<M$ and put $\mu=1-\kappa>0$. Then $|z|\ll X^\mu$. Substitute $v=(B_0+Mz)/r^2$ in $G$, clear denominators, and remove the common powers of $r$. The resulting primitive polynomial in $x,z$ is irreducible since the substitution gives an isomorphism over the ring in which $r$ is invertible. It is quadratic in $z$. Its discriminant differs from $\Delta$ by a square in $\mathbb Q(x)$, as follows from the discriminant formula under affine substitution in the quadratic variable.

Write its coefficients as $`A_*(x),B_*(x),C_*(x)`$ in decreasing $z$-degree. In the Heath-Brown estimate,

```math
\frac{\log T}{\log X}\ \ge
\ \max\{2\mu+\lambda\deg A_*,\ \mu+\lambda\deg B_*,\ \lambda\deg C_*\}+o(1),
```

omitting zero coefficients. Thus any monomial whose weight strictly exceeds $2\mu$ saves a fixed power beyond $X^{\lambda/2}$.

At the limiting worst prime box of the previous count, $`\kappa=2a_*`$, $`\gamma=a_*/2`$ and the optimal width exponent is $`\lambda_*=5a_*-2`$. For $`\mu_*=1-2a_*`$ one has

```math
7\lambda_*\lt\mu_*\lt 8\lambda_*,
\qquad
15\lambda_*\lt 2\mu_*\lt16\lambda_*.
```

Consequently the weighted bound by itself leaves shapes with constant leading coefficient $`A_*`$, $`\deg B_*\le7`$, $`\deg C_*\le15`$, and every nonconstant irreducible factor of the squarefree discriminant has degree at least three. A constant nonsquare discriminant gives no points, and a constant square discriminant splits the cofactor polynomial.

The second determinant below handles a slightly larger family and gives a uniform improvement over the prime box.

## A second determinant for the low-degree shapes

The smaller lift coordinate improves the original count even for a quadratic whose discriminant has no factor of degree one or two. We use the weight estimate above when $`\deg A_*\ge2`$, $`\deg B_*\ge10`$, or $`\deg C_*\ge18`$. In the remaining case the coefficient degrees are at most $1,9,17$, respectively.

Use $r$ in place of $x$ as the polynomial coordinate in this paragraph, and write $Y=B_0+Mz$. Multiplying $G(r-r_0,Y/r^2)$ by $r^4$ gives $A(r-r_0)Y^2+r^2 B(r-r_0)Y+r^4 C(r-r_0)$. Let $s$ be the maximal common power of $r$ in its coefficients and divide by $r^s$, leaving $\widetilde A(r)Y^2+\widetilde B(r)Y+\widetilde C(r)$. The common power is unchanged if one uses the $z$-coefficients, because $Y=B_0+Mz$ is invertible over $\mathbb Q$. By irreducibility of $G$ one has $s\le4$. If $s\ge3$, the original $A(r-r_0)$ and $B(r-r_0)$ were both divisible by $r$ as polynomials, so $C(-r_0)\ne0$. At a counted point the first two terms after division vanish modulo $r^2$ because $Y=r^2v$. Thus $r^2\mid r^{4-s}C(r-r_0)$, which forces $r\mid C(-r_0)$. This leaves $X^{o(1)}$ primes in the initial interval.

Suppose $s\le2$. The polynomial equation in the lift becomes

```math
M^2\widetilde A z^2+M P_1 z+P_0=0,\qquad
P_1=2B_0\widetilde A+\widetilde B,\qquad
P_0=B_0^2\widetilde A+B_0\widetilde B+\widetilde C.
```

The degree bounds imply $\deg\widetilde A\le1$, $\deg P_1\le9$ and $\deg P_0\le17$. If the initial interval contains more than 17 eligible points, the evaluations $P_0(r)\equiv0\pmod M$ force every coefficient of $P_0$ to be divisible by $M$. In fact the Vandermonde matrix on 18 of the primes is invertible modulo $M$, since the interval is shorter than $p$ and $q$ and the primes are distinct. Call the integer polynomial $Q_1=P_0/M$. We then have the exact relation

```math
P_1 z+Q_1=-M\widetilde A z^2 .
```

The polynomial $P_1$ is nonzero modulo $p$ and modulo $q$. For example, if $P_1\equiv0\pmod p$, then $P_0\equiv0\pmod p$ gives $\widetilde C\equiv B_0^2\widetilde A\pmod p$. Here $\widetilde C=r^{4-s}C(r-r_0)$ is divisible by $r^2$ and $\deg\widetilde A\le1$, so $\widetilde A,\widetilde C$ vanish modulo $p$, and then so does $\widetilde B$. This contradicts primitivity of the original factor. The proof modulo $q$ is identical. Discard the bounded number of roots of $P_1$ modulo either prime in the initial interval. At the other points $P_1(r)$ is a unit modulo $M$.

In a smaller interval $r=r_1+u$ of length $X^{\lambda_2}$, form the evaluation matrix of the 68 monomials $u^i$ for $0\le i\le37$ and $zu^i$ for $0\le i\le29$. Its full minors have size $O(X^{1138\lambda_2+30\mu})$. Each full minor is divisible by $M^{33}$, as follows.

For each of $p,q$ separately, change column basis to include the 21 columns $u^t(P_1 z+Q_1)$ with $0\le t\le20$. These lie in the stated span, since $20+17=37$ and $20+9=29$. Their coefficient vectors are independent modulo the prime, because $P_1$ is a nonzero polynomial over that field. Complete them to a basis modulo the prime using original monomials. The integer column operation has determinant a unit at that prime. Extract $M$ from each of the 21 columns, leaving $-\widetilde A z^2 u^t$ there. Now multiply each row by $P_1(r)^2$, a unit at the prime. Reduce modulo its square, using $P_1 z\equiv -Q_1\pmod M$. The three types of columns are evaluations of

```math
P_1^2 u^i,\qquad -P_1Q_1 u^i,\qquad -\widetilde A Q_1^2 u^t .
```

Each has degree at most 55, since $18+37=9+17+29=1+34+20=55$. Thus the matrix factors modulo the prime square through 56 columns. Lifting that factorization to the integers and expanding the determinant gives at least 12 further factors of the prime square. This proves divisibility by $p^{2(21+12)}$ and $q^{2(21+12)}$, hence by $M^{33}$.

If $1138\lambda_2+30\mu<33\kappa$ with a fixed margin, every full minor vanishes. This produces a nonzero auxiliary polynomial of $z$-degree at most one, including when there are fewer than 68 rows. It is coprime to the geometrically irreducible quadratic on the initial interval. Bézout gives a bounded number of points in each smaller interval. The saving in the prime count for this case is thus $\lambda_2$ when $\lambda_2<\lambda$.

## Improved unconditional exponent

Set $a_0=8109/20000=0.40545$. In the triple reduction take $2/5<a\le a_0$ and write $b=1-a$. In the first determinant use the degree ratio $t=49/9$, giving limiting coefficients

```math
I=\frac{37}{18},\qquad J=\frac{43}{18},\qquad K=\frac{1627}{162}.
```

For $\sigma=\log(DE)/\log X$ and $\gamma=\log R/\log X$ in the prime box, use $\kappa=2\sigma$, $\nu=1-2\gamma$, $\mu=1-2\sigma$, and take

```math
\lambda=\frac{\kappa I-\nu J}{K}-\frac{1}{100000},
\qquad \lambda_2=\frac{2}{125}.
```

The initial degree parameter can be chosen sufficiently large and fixed to make its finite width capacity exceed this $\lambda$ uniformly. The widths satisfy $0<\lambda_2<\lambda<1/40<\min(\log p,\log q)/\log X$ for large $X$. Also $1138\lambda_2+30\mu<33\kappa$ with a fixed margin, using the lower limit $\sigma\ge2b/3-o(1)$.

The savings from the trivial box exponent $\sigma+\gamma$ are at least the minimum of

```math
\frac{2\lambda}{3},\qquad
\lambda-\frac{\lambda\mu}{2\mu+2\lambda},\qquad
\lambda-\frac{\lambda\mu}{\mu+10\lambda},\qquad
\lambda-\frac{\mu}{18},\qquad
\lambda_2.
```

The first term handles cofactor degree at least three via the original integral-point bound. The next three terms apply when the lift has a coefficient of degree above $1,9,17$, respectively. The last term is the second determinant. The linear and zero-degree cases, as well as the discarded primes in an initial interval, use at most $X^{o(1)}$ points per initial interval.

For each of the five terms the remaining exponent is increasing in $\sigma$ and $\gamma$. To verify this, the derivatives of $\lambda$ in those coordinates are $2I/K<0.42$ and $2J/K<0.48$. The derivative of each saving with respect to $\lambda$ is at most one. Since $\mu=1-2\sigma$, the only extra increase in a saving as $\sigma$ grows is at most $0.02$, $1/5$, or $1/9$ for the three terms involving $\mu$, respectively. For the first of these bounds use $\lambda<0.025$ and $\mu>0.18$. The maximal remaining exponent is therefore at $\sigma=a,\gamma=a/2$. At $a=a_0$ each saving exceeds $5a_0/2-1=0.013625$. In the displayed order they exceed $0.01635$, $0.013677$, $0.013857$, $0.014031$, and $0.01599$. For smaller $a$ the required saving decreases faster than any of the five savings, by the same derivative bounds along $(a,a/2)$. This proves a fixed positive margin below $1-a$ in the triple count, and the $o(1)$ in the dyadic box endpoints and point-count exponents can be taken smaller than that margin.

It follows from the [bounded-shift reduction](../erdos-open-problem-screening/208-triple-reduction.md) and the previous pair case that, for fixed $c>0$ and $H\sim c\log X/\log\log X$,

```math
B(X,H)\le X^{\max\{1-(6/\pi^2)c,\,11891/20000\}+o(1)}.
```

The same triple replacement in the [relative-density proof](finite-range-density.md) extends the run and exact-gap laws to $(6/\pi^2)c<a_0$. The remaining positive counting exponent still permits isolated long gaps.

Run [the exact diagnostic](check_quadratic_triple_factors.py) with Python 3 to verify sample minor divisibilities and the rational exponent inequalities.
