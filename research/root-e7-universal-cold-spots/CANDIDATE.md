# A candidate universal cold-spot theorem for the primal E7 lattice

**Research draft, 12 December 2026 UTC.** This is a proposed argument for
one part of [Bachoc, Moustrou, Vallentin and Zimmermann, §1.6](https://arxiv.org/html/2502.08819v2#S1.SS6)
([journal version](https://doi.org/10.1017/fms.2026.10169)).
Their stability conclusion concerns sufficiently large parameters.
The proposed conclusion here covers every positive parameter for the
primal root lattice $E_7$. No independent review, complete priority
audit or formal verification has been performed. No claim is made for
the remaining families in that question.

## Statement and coordinates

Index seven coordinates by nonzero $v$ in $V=\mathbb F_2^3$ and put
$`C=\{(a\cdot v)_{v\ne0}:a\in V\}`$, interpreting bits as integers.
Write $L=(2\mathbb Z^7+C)/\sqrt2$ and $c=\mathbf1/\sqrt2$.
The proposed assertion is that for every $\alpha>0$ the minimizers of

```math
z\longmapsto\sum_{p\in L}e^{-\alpha\|z-p\|^2}
```

are exactly $c+L$.

Indeed, each nonzero codeword has weight four and distinct nonzero
words overlap in two coordinates. Thus $L$ is even and integral.
Its norm-squared two vectors are the 14 signed coordinate roots and
the $7\cdot16$ sign choices on the seven nonzero words, with the
indicated scaling. They generate $L$. They form a root system since
reflection in each preserves the lattice. Any two coordinates occur
together in a support, so the system is irreducible. By the simply
laced classification, rank seven and 126 roots identify $E_7$.
The covolume is $2^{7/2}/8=\sqrt2$ and $c$ pairs integrally with $L$
but lies outside it. Thus $c+L$ is the nontrivial dual coset, the
deep-hole class described in Appendix A.3.2 of the source.

## The seven one-dimensional factors

Set $x=\sqrt2 z$ and $f(s)=\sum_{k\in\mathbb Z}e^{-\alpha(s-2k)^2/2}$.
By Poisson summation and the [Jacobi triple product](https://dlmf.nist.gov/20.5),
with $q=e^{-\pi^2/(2\alpha)}=e^{-b}$, one has

```math
f(s)=K\prod_{j\ge0}(1+a_j u),\qquad
u=\cos(\pi s),\qquad
a_j=\frac{2q^{2j+1}}{1+q^{4j+2}}=\frac1{\cosh((2j+1)b)}.
```

Here $K>0$ is independent of $s$. Write $f(s)=g(u)e^{h(u)}$ and
$f(s-1)=g(u)e^{-h(u)}$. Then

```math
g(u)=K\prod_j(1-a_j^2u^2)^{1/2},\qquad
h(u)=\sum_j\tanh^{-1}(a_j u),\qquad H=h(1)>0.
```

All the logarithmic series and derivatives used below converge
uniformly on $[-1,1]$ for fixed $q$ by geometric decay and $a_0<1$.
Let $u_v=\cos(\pi x_v)$ and $h_v=h(u_v)$. The sum to minimize is

```math
\prod_v g(u_v)\sum_{a\in V}e^{y_a},\qquad
y_a=\sum_{v\ne0}(-1)^{a\cdot v}h_v.
```

## A sharp moment comparison

Put $7t^2=\sum_v h_v^2$ with $0\le t\le H$.
Character orthogonality gives mean zero and mean square $7t^2$
for the eight $y_a$. Cauchy gives $y_a\ge-7t$. Consequently

```math
\frac18\sum_a e^{y_a}\ge e^{F(t)},\qquad
F(t)=\log\frac{e^{-7t}+7e^t}{8}.
```

For $t>0$ interpolate the exponential by the quadratic matching its
value at $-7t$ and its value and derivative at $t$. The remainder
has the sign of $(y+7t)(y-t)^2$ by the Hermite remainder formula.
The quadratic has the same average here as on one copy of $-7t$
and seven of $t$, proving the bound. Equality requires precisely that
multiset. The case $t=0$ is immediate.

As a function of $t^2$, $F$ is concave, since

```math
\frac{F'(t)}{2t}=\frac7{2t(3+4\coth(4t))}
```

decreases for $t>0$ by $\sinh(8t)>8t$. Thus
$F(t)\ge t^2 F(H)/H^2$.

## Cost of moving away from the endpoints

Write $R=(\sum_j a_j^2)/(\sum_j a_j)$. For $0\le u\le1$,

```math
-\frac{d\log g}{dh}
=u\frac{\sum_j a_j^2/(1-a_j^2u^2)}{\sum_j a_j/(1-a_j^2u^2)}
\ge uR\ge h(u)R/H.
```

The first inequality reweights the mean of $a_j$ with original
weights $a_j$ by an increasing function of $a_j$, so the covariance
is nonnegative. The second uses convexity of $h$ on this interval
and $h(0)=0$. Integration and symmetry give

```math
\log\frac{g(u)}{g(1)}\ge\frac{R}{2H}(H^2-h(u)^2).
```

We claim $R>2F(H)/(7H)$. First $F(H)\lt H$. Also
$F'(s)\le7s/(1+3s)$ since $4\coth(4s)\ge1/s$.
This upper bound is at most the derivative of $7s^2/(2(1+s))$
by clearing denominators. Hence $2F(H)/(7H)\le H/(1+H)$.

For $q\ge1/3$, one has $\sum a_j\le 2q/(1-q^2)=1/\sinh b$.
On each interval of radius $b$ centered at $w=(2j+1)b$,

```math
\int_{w-b}^{w+b}\frac{ds}{\cosh^2 s}
=\frac{\sinh(2b)}{\cosh^2 w+\sinh^2 b}
\le a_j^2\sinh(2b).
```

Summing yields $R\ge1/(2\cosh b)=q/(1+q^2)\ge3/10>2/7$.

For $0\lt q\le1/3$, use only $a_0^2$ in the numerator of $R$
and the same upper bound on its denominator. Also
$H=2\sum_j\tanh^{-1}(q^{2j+1})\le2q/(1-q^2)^2$
by bounding each inverse hyperbolic tangent by its argument divided
by $1-q^2$. Thus

```math
R\ge\frac{2q(1-q^2)}{(1+q^2)^2}
>\frac{2q}{(1-q^2)^2+2q}\ge\frac{H}{1+H}.
```

The strict comparison reduces to $2-5q-2q^2+2q^3-q^5>0$,
which follows even on dropping $2q^3$ and setting $q=1/3$
in the negative terms. This proves the claim.

## Equality and scope

After division by $8g(1)^7$ the logarithm of the original sum is
at least

```math
\frac{7R}{2H}(H^2-t^2)+\frac{t^2}{H^2}F(H)\ge F(H),
```

strictly if $t\lt H$. At $x=\mathbf1$ the eight exponents are
$-7H,H,\ldots,H$, attaining the bound. Conversely equality forces
every $|h_v|=H$, hence all $x_v$ integral. The exponent $-7H$ at
some index $a$ then forces $(-1)^{x_v}=-(-1)^{a\cdot v}$ for every
coordinate. This is exactly the coset stated above.

The project’s [type A work](../root-a-universal-cold-spots/ALL-RANK-SCREEN.md)
and [Folkerts' manuscript](https://doi.org/10.5281/zenodo.24366350)
concern different statements. In particular Folkerts treats the
**dual** of $E_7$. The team's preliminary searches in DataCite,
Palomar, Hexagon, GitHub and formal-library sources located no
matching primal result. Coverage was incomplete, including rate
limits on GitHub and OpenAlex. The analysis researcher supplied the
simplex-code reduction, moment comparison and scalar bounds. The
algebra and screening researchers checked the primal versus dual
distinction and related work. The argument above was assembled from
those notes at handoff and awaits independent checking.
