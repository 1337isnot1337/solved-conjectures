# Which rational formulas can hold on triples of denominators?

Erdős worker 15, December 1, 2026. Partial theorem under the original hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243). Suppose the reciprocal sum is rational and $a_{n+1}/a_n^2\to1$. In a counterexample **no fixed rational function of the previous two denominators can give the next denominator eventually**. There is also a classification for formulas that hold infinitely often, even at sparse indices.

Write $d_n=C_{n+1}-C_n$ for the signed jump of the product-cleared tail numerator. If $F\in\mathbb Q(X,Y)$ satisfies $a_{n+2}=F(a_n,a_{n+1})$ at infinitely many indices of a counterexample, there are nonzero rational constants $k,l$ such that

```math
 F(X,Y)=\frac{(Y^2-l)(X^2-k)}{(1+k)X^2-kX-kY}-Y+1+l.
```

For each such formula, at every sufficiently large index the equality is equivalent to **both** $d_{n+1}=kd_n$ and $d_{n+2}=ld_{n+1}$. These conclusions concern exact equality at the actual denominators. The arithmetic restriction on jumps is stronger than simply fitting the observed growth at infinity.

## An identity in a free initial denominator

Set $r=C_{n+1}/C_n$, $s=C_{n+2}/C_{n+1}$ and $t=C_{n+3}/C_{n+2}$. All three tend to one, differ from one eventually on a counterexample, and have logarithmic rational height $o(n)$. The exact tail updates give

```math
 Y(X)=X^2/r-X+s,\qquad Z(X)=Y(X)^2/s-Y(X)+t.
```

At $X=a_n$ these are $a_{n+1},a_{n+2}$. Take relatively prime polynomials $A,B\in\mathbb Q[X,Y]$ representing $F$. The polynomial $B(X,Y(X))Z(X)-A(X,Y(X))$ has bounded degree, and all its rational coefficients have height $o(n)$, as each uses a fixed number of arithmetic operations on $r,s,t$ and fixed constants. A nonzero such polynomial has no root of size greater than $\exp(o(n))$, by the elementary Cauchy root bound. Since $\log a_n\asymp2^n$, equality at any large tested index forces this polynomial to vanish identically. In particular it can be evaluated at $X=0$ although the actual denominator is large.

At zero the identity reads $B(0,s)t=A(0,s)$. Infinitely many distinct values of $s$ occur on the tested indices, and every fixed value occurs only finitely often, by the limit and eventual avoidance of one. Hence $B(0,Y)$ cannot be identically zero, since then $X$ would divide both $B$ and $A$. It has only finitely many zeros. On all sufficiently late tested indices $t=F(0,s)$. The [single-step rational classification](isolated-rational-relations.md) therefore gives $F(0,s)=1+l-l/s$ for a fixed rational $l\ne0$, as an identity in $s$. Here the classification applies directly to exact tail ratios by its shared-denominator lemma. This already excludes a rational recurrence on a full tail by the [rational-map theorem for tail ratios](rational-map-congruences.md).

## The family of parabolas

On each of the infinitely many tested parabolas $Y=X^2/r-X+s$, the rational function

```math
 \Psi(X,Y)=\frac{Y^2-l}{F(X,Y)+Y-1-l}
```

has constant value $s$. Indeed the denominator restricts to $(Y^2-l)/s$ by the polynomial identity, and $Y^2-l$ is nonconstant there. Only finitely many of the distinct tested parabolas can lie in the denominator of a chosen representation of $F$ or $\Psi$. Discard them. Write $\Psi=U/V$ in lowest terms. Its base points $U=V=0$ in the complex affine plane form a finite set because $U,V$ have no common curve component. Every intersection of two tested parabolas with different $s$ belongs to this set, as $U=sV$ holds identically on each parabola.

Use coordinates $(1/r,s)$ for the parameters. Two parabolas with different $r$ meet, since equating their ordinates gives a quadratic equation in $X$ with nonzero leading coefficient over $\mathbb C$. Fix one tested parabola. Infinitely many others have distinct $r$ and $s$ from it. One of the finitely many base points $(x_0,y_0)$ must belong to infinitely many of these parabolas. The corresponding parameters all lie on the line

```math
 s=y_0+x_0-x_0^2/r.
```

This line is defined over $\mathbb Q$ since it contains two distinct rational parameter points, and it contains $(1,1)$ by the limit. It is nonhorizontal since no fixed $s$ occurs infinitely often. Every other tested parameter remaining must lie on this same line. Indeed its parabola meets infinitely many members from the line having distinct $r,s$ from its own. A base point in infinitely many of those intersections gives another parameter line that agrees with the first at infinitely many points. They are the same line, so the other parameter lies on it too. We obtain $s=1+k-k/r$ for a single rational $k\ne0$.

Substituting $Y=X^2/r-X+s$ now gives

```math
 r=\frac{X^2-k}{Y+X-1-k},\qquad
 s=\frac{(1+k)X^2-kX-kY}{X^2-k}
```

on each tested parabola, as rational function identities. With $Z=(Y^2-l)/s-Y+1+l$ this gives the claimed formula for $F$. Two rational functions agreeing on infinitely many distinct irreducible parabolas are identical, since the numerator of their difference cannot have infinitely many distinct factors. The two equations for $s,t$ give the exact jump ratios $k,l$. Conversely those ratios imply the formula by substitution at $X=a_n$. Its denominator equals $s(a_n^2-k)$ and is nonzero for all sufficiently large $n$ in this direction.

For completeness, if a proposed $F_{k,l}$ holds infinitely often, the constants in the theorem are the stated $k,l$. Specializing at $X=0$ gives $1+l-l/Y$, which determines $l$. Then the rational function $(Y^2-l)/(F+Y-1-l)$ has the displayed expression for $s$. At a generic $X$ the coefficient of $Y$ is $-k/(X^2-k)$, which determines $k$. If a formula holds only finitely often, the converse already shows simultaneous jump ratios occur only finitely often. This proves the eventual equivalence for every pair.

## Polynomial prediction has an error of at least the previous-denominator scale

For every fixed polynomial $F\in\mathbb Q[X,Y]$, a counterexample satisfies

```math
 |a_{n+2}-F(a_n,a_{n+1})|\ \ge\ a_n^2\exp(-o(n)).
```

More precisely there is a nonnegative sequence $b_n=o(n)$ for which the bound holds with $\exp(-b_n)$. In particular even an approximation with error at most $a_n^{2-\varepsilon}$ infinitely often, for fixed $\varepsilon>0$, forces the Sylvester conclusion.

It suffices to show that $Z(X)-F(X,Y(X))$ has degree at least two eventually. Then its nonzero leading coefficient has absolute value at least $\exp(-o(n))$, and at $X=a_n$ it dominates the sum of the boundedly many lower terms whose coefficients have size at most $\exp(o(n))$.

Suppose the degree were below two at infinitely many indices. Give $X,Y$ weights $1,2$. The top weighted part of $F$ restricts at its leading degree to a nonzero polynomial in $1/r$, which can vanish only finitely often on these indices. Thus $F$ must have weighted degree four because $Z$ has degree four. Write its terms of weights four and three as $AX^4+BX^2Y+CY^2+DX^3+EXY$. Put $v=1/r$. Matching coefficients of $X^4,X^3$ gives

```math
 v^2/s=A+Bv+Cv^2,\qquad -2v/s=-B-2Cv+D+Ev.
```

Eliminating $s$ gives $-2A/v-B=D+Ev$. Infinitely many $v$ force $A=E=0$ and $D=-B$, so $1/s=C+Br$. The case $B=0$ contradicts the nonconstant $s$. The [single-step classification](isolated-rational-relations.md) requires $1/(C+Br)=1+k-k/r$ as rational functions with $k\ne0$. Its finite pole must be zero, so $C=0$, and the limit gives $B=1$. Thus $s=1/r$ at these indices and $Y=s(X^2+1)-X$. An exact expansion yields

```math
 Z-(X^2Y-X^3)=X^2/s-X+t.
```

The remaining terms of $F$ have form $I X^2+JY+KX+L$. To cancel the quadratic coefficient would require $1/s=I+Js$ for infinitely many distinct $s$, which is impossible. This proves the bound. The original hypotheses supply no fixed two-input rational formula or polynomial approximation of the necessary precision.
