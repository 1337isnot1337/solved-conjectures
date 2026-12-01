# A larger span bound at fixed sum difference for X⁴ + 2X

[Erdős #324 research](README.md) · [Exact quartic divisor reduction](perturbed-quartic-resultant.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Fix the difference $`2a`$ between the inner and outer pair sums in a collision, using $`u,v`$ for the outer sum and gap, and $`u+2a,q`$ for the inner sum and gap. Then every sufficiently large such collision has span $`v\gg_a u^{3/4}`$. The earlier bound with variable $`a`$ has exponent $`3/5`$.

## Two square conditions

We have $`a`$ a positive multiple of four. Retain $`L=a(u+a)`$, $`r=3(v^2-q^2)/4-L\gt0`$, and $`D=8L-r\gt0`$ from the divisor reduction. Put $`P=r^3+64a^4r-256a^3`$ and $`k=9P/D`$, a positive integer. In the identity for $`3q^2D`$, substitute $`8a u=D+r-8a^2`$ and $`8L=D+r`$. The constant in $`D`$ on multiplication by $`64a^2`$ is $`9P`$. Dividing by $`D`$ gives

```math
192a^2 q^2=(9r-16a^2)D+18r(r-8a^2)+k,\qquad
192a^2 v^2=(9r+16a^2)D+18r(r+8a^2)+k.
```

The second identity also follows from $`v^2-q^2=(D+9r)/6`$. Define $`Q_\pm=9(9r\pm16a^2)P+18kr(r\pm8a^2)+k^2`$; these are $`192a^2k`$ times the two gap squares, respectively $`q^2`$ for the minus sign and $`v^2`$ for the plus sign. In particular $`W=Q_-Q_+`$ is the square of the positive integer $`I=192a^2 k qv`$.

Define the rational polynomial

```math
T=81r^4+(5056a^4+18k)r^2-20736a^3r+
 k^2-\frac{671744a^8+18432 a^4k}{81}.
```

Direct expansion gives $`W=T^2+R`$, where $`R=\alpha r^3-B r^2+C r+J`$ with

```math
\alpha=5308416a^7,\qquad
B=\frac{4096a^4}{81}(21248a^8+1080a^4 k+243k^2),\qquad
C=131072a^7(2560a^4+9k).
```

The remaining coefficient is

```math
J=-\frac{4096a^4}{6561}
 (110166016a^{12}+6045696a^8k+2176782336a^6+56376a^4k^2-729k^3).
```

For fixed $`a`$, $`B`$ is quadratic in $`k`$ with positive leading coefficient, $`C\gt0`$ is linear in $`k`$, and $`J`$ is cubic in $`k`$ with positive leading coefficient.

## The resultant quotient must grow with r

For each fixed $`a`$, there is $`\eta\gt0`$ such that collisions with sufficiently large $`r`$ have $`k\gt\eta r`$.

To prove this, restrict to $`k\leq\eta r`$ with $`0\lt\eta\leq1`$. For large $`r`$, $`T\gg_a r^4`$ and

```math
|I-T|=\frac{|R|}{I+T}
\ll_a \frac1r+\frac{k^2+1}{r^2}+\frac{k+1}{r^3}+\frac{k^3+1}{r^4}.
```

The right-hand side is $`O_a(\eta^2+1/r)`$. Choose $`\eta`$ small and then $`r`$ large so the bound is less than $`1/81`$. The difference has denominator dividing 81 and therefore is zero. It follows that $`R=0`$.

If such collisions occurred with unbounded $`r`$, take a sequence with $`r`$ tending to infinity. Bounded $`k`$ along a subsequence is impossible since then finitely many cubic polynomials $`R`$ of nonzero leading coefficient would supply all $`r`$. Thus $`k`$ tends to infinity. From $`R=0`$,

```math
\alpha r=B-\frac{C}{r}-\frac{J}{r^2}.
```

Using $`k\leq r`$, the last two terms together are $`O_a(k+1)`$. The quadratic leading term in $`B`$ now gives $`r\asymp_a k^2`$. Substitution back gives $`\alpha r-B=O_a(1/k)`$. This quantity again has denominator dividing 81. For sufficiently large $`k`$ it vanishes, giving $`C r+J=0`$, impossible since both terms are then positive. This proves the lower bound on $`k`$.

## Consequence for the span

It suffices to consider $`v\leq u^{3/4}`$ as $`u`$ grows. For fixed $`a`$, $`L\asymp_a u`$, and the argument in the divisor reduction gives $`r\lt L`$ whenever $`v^2=o(u^2)`$. Indeed, at $`r\geq L`$ the right side of the equation for $`3q^2D`$ is $`\gg_a u^2 L`$, while the left side is at most $`24 v^2 L`$. Thus $`D=8L-r\asymp_a u`$. Since $`D`$ divides $`9P`$, $`r`$ must grow.

The quotient bound gives $`r^3\gg_a k D\gg_a ru`$, so $`r\gg_a u^{1/2}`$. The equation for $`3q^2D`$ also yields

```math
9u^2r\leq 24q^2L+16L^2+36a.
```

For growing $`r`$, it follows that $`v^2\geq q^2\gg_a u r\gg_a u^{3/2}`$. This proves the span bound. Collisions with growing sum difference $`2a`$ remain outside this fixed-parameter estimate.

## Finiteness at the three-quarters scale

For each fixed $`a`$ and real $`C_0\gt0`$, there are only finitely many collisions with $`v\leq C_0u^{3/4}`$. In fact the argument above applies since $`v^2=o(u^2)`$. The upper bound on $`9u^2r`$ gives $`r=O_{a,C_0}(u^{1/2})`$ and hence $`k=9P/D=O_{a,C_0}(r)`$. Together with the lower bound on $`k`$, this confines $`k/r`$ between positive constants for all large collisions. Consequently $`I-T`$ is bounded and has denominator dividing 81. It is negative for large $`r`$, since $`R=-b_2k^2 r^2+O_{a,C_0}(r^3)`$, where $`b_2=12288a^4`$ is the coefficient of $`k^2`$ in $`B`$.

Fix a negative rational value $`s`$ of $`I-T`$. A collision with that value gives an integral point $`(r,k)`$ on

```math
R-2sT-s^2=0.
```

This plane curve is geometrically irreducible. Regard its equation as a cubic in $`k`$. The coefficient $`j_3`$ of $`k^3`$ is the positive constant $`4096a^4/9`$, so a factorization would give a polynomial root $`k=p(r)`$ over $`\mathbb C`$. A degree above two is impossible because the term $`j_3 p(r)^3`$ would have strictly higher degree than any other term. A constant root cannot cancel the term $`-162s r^4`$.

For a quadratic root $`p(r)=\lambda r^2+\mu r+\nu`$, cancellation in degree six gives $`\lambda=b_2/j_3\gt0`$. In degree five it gives $`j_3\lambda^2\mu=0`$, hence $`\mu=0`$. The cubic coefficient is then $`\alpha+c_1\lambda`$, where $`c_1\gt0`$ is the coefficient of $`k`$ in $`C`$. This rules out a quadratic root.

For a linear root $`p(r)=\lambda r+\mu`$, cancellation in degrees four and three gives

```math
s=-\frac{2048a^4\lambda^2}{27},\qquad
\mu=-\frac{120a^4\lambda-11664a^3-7\lambda^3}{54\lambda}.
```

Substitute these expressions into the coefficient of $`r^2`$. After removal of the nonzero factor $`-1024a^4/(243\lambda^2)`$, it is

```math
240576a^8\lambda^2+136048896a^6-171504a^4\lambda^4
-326592a^3\lambda^3-113\lambda^6.
```

The first identity gives $`\lambda^2\in\mathbb Q^\times`$. All terms except the nonzero coefficient times $`\lambda^3`$ are rational, so vanishing gives $`\lambda^3\in\mathbb Q`$ and thus $`\lambda\in\mathbb Q^\times`$. Let $`A=v_2(a)`$ and $`B_0=v_2(\lambda)`$, both integers. The five terms in the displayed order have valuations

```math
6+8A+2B_0,\quad 8+6A,\quad 4+4A+4B_0,\quad
6+3A+3B_0,\quad 6B_0.
```

If $`B_0\leq A+1`$, the last is uniquely smallest. If $`B_0\geq A+2`$, the second is uniquely smallest. In either case their sum cannot vanish. This rules out the last possibility for $`p(r)`$ and proves geometric irreducibility.

The total degree of the plane equation is four, with leading form $`r^2(-b_2 k^2-162s r^2)`$. Since $`s\lt0`$, there are three distinct geometric points at infinity in the projective closure, and the normalization has at least one point above each. Siegel's theorem gives only finitely many affine integral points for this fixed $`s`$. There are finitely many possible values of $`s`$, and $`r,k`$ determine $`D,u,q,v`$ in the collision by the identities above. This gives the claimed finiteness for each fixed $`a,C_0`$. [Alvanos, Bilu and Poulakis, statement of Siegel's theorem](https://arxiv.org/abs/0907.2097).

The coefficient cancellations were verified by symbolic expansion over the rationals. The proof leaves collisions whose sum difference grows, as well as fixed-sum-difference collisions with $`v/u^{3/4}`$ unbounded.
