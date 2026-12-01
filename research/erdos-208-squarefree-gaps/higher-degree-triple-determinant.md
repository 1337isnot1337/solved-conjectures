# Higher-degree determinants for triples of large square divisors

**Status:** Unconditional partial upper bound for Erdős #208. The maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Let $B(X,H)$ count positive starts up to $X$ of length-$`H`$ runs without squarefree integers, and set $\alpha=6/\pi^2$. Put

```math
a_*=\frac{25+4\sqrt{10}}{93}=0.4048291466\ldots .
```

For fixed $c>0$ and $H\sim c\log X/\log\log X$, the upper bound is

```math
B(X,H)\le X^{\max\{1-\alpha c,\,1-a_*\}+o(1)} .
```

The new exponent floor is $`1-a_*=0.5951708533\ldots`$, improving the [linear determinant bound](triple-determinant.md). The improvement also enlarges the range of the [relative arithmetic density](finite-range-density.md) to $`\alpha c<a_*`$. The proof retains multiple powers of the CRT modulus in each minor and counts integral points on the resulting factors.

## A determinant divisible by powers of the CRT modulus

Use the [bounded-shift triple reduction](../erdos-open-problem-screening/208-triple-reduction.md). Fix $`2/5<a<a_*`$ and put $b=1-a$. In the remaining triples the three distinct prime witnesses $p,q,r$ lie in $(X^{b/3},X^{a/2})$. For fixed $p,q$ and offsets $0<h<k$, put $M=p^2q^2$. The third prime and its cofactor satisfy $r^2v\equiv B_0\pmod M$, where the unit $B_0$ has residues $k$ modulo $p^2$ and $k-h$ modulo $q^2$.

In a dyadic box let $\sigma=\log(DE)/\log X$ and $\gamma=\log R/\log X$, with $D,E,R$ the scales of $p,q,r$. Then $M\ge X^\kappa$ and $v\ll X^\nu$, where $\kappa=2\sigma$ and $\nu=1-2\gamma$. The ranges are $2b/3-o(1)\le\sigma\le a$ and $b/3-o(1)\le\gamma\le a/2$. Partition the third prime into intervals of length $X^\lambda$ and write $r=r_0+x$ in one such interval.

Take integers $L\ge1$ and $D_0\ge 2L$. For each $0\le j\le L$, use the columns $x^i v^j$ for $0\le i<n_j$, where $n_j=D_0-2(L-j)+1$. Write

```math
P=\sum_{j=0}^L(L-j)n_j,\qquad Q=\sum_{j=0}^L j n_j,\qquad
S=\sum_{j=0}^L\binom{n_j}{2}.
```

A full-size minor has absolute value $O_{D_0,L}(X^{\lambda S+\nu Q})$. It is divisible by $M^P$. Indeed, replace the columns $x^i v^j$ by $r^i v^j$ for each $j$, a triangular integer basis change with determinant one. Multiply each row by $r^{2L}$, a unit modulo $M$. With $z=(r^2v-B_0)/M$, the columns are then $r^e(B_0+Mz)^j$ for $e=i+2(L-j)$. For each fixed $e$, the allowed $j$ form a final segment $j_0,\ldots,L$. Replace the columns of this segment by

```math
r^e(B_0+Mz)^{j_0}(Mz)^{j-j_0},\qquad j_0\le j\le L.
```

The binomial theorem gives another triangular integer change with determinant one. This extracts $M$ to the power of the number of pairs of columns with equal $e$. Every column in layer $j$ has exactly $L-j$ later partners, since the exponent range $[2(L-j),D_0]$ is contained in every later range. Hence the extracted power is $P$. The row multipliers are coprime to $M$, so the original minor has the same divisibility.

For any $\lambda>0$ with a fixed margin in $\lambda S+\nu Q<\kappa P$, every full-size minor vanishes for sufficiently large $X$. The points therefore satisfy a nonzero integer polynomial $F(x,v)=0$ of bounded degree. Its coefficients have size $X^{O_{D_0,L}(1)}$ by choosing a nonzero pivot minor of maximal rank and using the signed minors for a column relation. This also works if fewer rows than columns are available.

## Counting points on the factors

Use primitive irreducible factors over $\mathbb Q$. Each has bounded degree and coefficients $X^{O_{D_0,L}(1)}$. For the latter assertion, one can make the fixed substitution $x=u,\ v=u^{m}$ with $m>\deg_x F$. The coefficient map is injective for $F$ and all its factors. The univariate height bound follows from the root bound and the divisibility of leading coefficients. A factor irreducible over $\mathbb Q$ but reducible over $\overline{\mathbb Q}$ has only a bounded number of rational points. A rational point belongs to all conjugates of any geometric component through it, and distinct conjugates intersect in a degree-bounded set by Bézout.

If a factor depends only on $x$, it contributes only a bounded number of $r$. For a factor $A(x)v+C(x)$ with nonconstant $A$, coprimality gives $`A(x)\mid\mathop{\mathrm{Res}}(A,C)`$ at integral points with $A(x)\ne 0$. The resultant is a nonzero integer of size $X^{O(1)}$, and each divisor value of $A(x)$ has at most $\deg A$ preimages. Its signed divisors therefore give $X^{o(1)}$ possible $r$. The case $A(x)=0$ gives only a bounded number of $r$. In the constant-$`A`$ case, the points satisfy

```math
B_0 A+(r_0+x)^2 C(x)\equiv0\pmod p .
```

If $p\nmid A$, evaluating the polynomial at $-r_0$ proves it is nonzero modulo $p$. Otherwise primitivity implies that $C$ has a coefficient prime to $p$, so the product is nonzero modulo $p$. Hence there are a bounded number of roots in an interval of length $X^\lambda<p$. Each $r$ has at most one cofactor in range because $\nu<\kappa$ throughout the prime box.

For an absolutely irreducible factor $G$ of $v$-degree $j\ge2$, use [Heath-Brown's affine determinant theorem, Theorem 15](https://ora.ox.ac.uk/objects/uuid%3Ac5ab1264-e082-4664-8c45-ae6d7b6f81a1/files/m73013a42d9d1586d603c5a67baef1e0d). With $U\asymp X^\lambda$, $V\asymp X^\nu$, and $T$ the maximum of $U^i V^k$ over the monomials of $G$, the theorem and Bézout give

```math
\#\{(x,v): |x|\le U,\ |v|\le V,\ G(x,v)=0\}
 \ll_\epsilon X^\epsilon\exp\left(\frac{\log U\log V}{\log T}\right).
```

Here the fixed degree and polynomial height absorb $T^\epsilon$ and the logarithmic height factor by shrinking the theorem's epsilon. Since $T\ge V^j$, this is $O_\epsilon(X^{\lambda/j+\epsilon})$. Consequently all factors together contribute at most $X^{\lambda/2+o(1)}$ points per interval, allowing an arbitrarily small fixed exponent slack.

## Choice of degrees and exponent

Put $t=(10+2\sqrt{10})/3$ and take $D_0=\lfloor tL\rfloor$. As $L\to\infty$, the quantities $P,Q,S$ divided by $L^3$ converge to

```math
I=\frac{t}{2}-\frac{2}{3},\qquad
J=\frac{t}{2}-\frac{1}{3},\qquad
K=\frac{t^2-2t+4/3}{2},
```

by integrating $(1-u)(t-2+2u)$, $u(t-2+2u)$, and $(t-2+2u)^2/2$ over $0\le u\le1$, respectively. Take $L$ large and fixed, and $\lambda=(\kappa P-\nu Q)/S-\eta$ for a sufficiently small fixed $\eta>0$. Uniformly in the boxes, $0<\lambda<b/3-o(1)$. The bounds $5.4<t<5.5$, $\kappa\ge 4b/3-o(1)$, $\nu\le1-2b/3+o(1)$ and $0.4<a<0.41$ give a strictly positive lower margin and an upper margin using $\kappa I/K<0.174$. Also $P/S,Q/S<1$ since $I,J<K$.

There are $O(X^\sigma)$ choices for $p,q$ and $O(X^{\gamma-\lambda})$ third-prime intervals. The resulting exponent $\sigma+\gamma-\lambda/2$ is increasing in both $\sigma$ and $\gamma$ since its slopes are $1-P/S$ and $1-Q/S$. Its maximum is therefore at $(a,a/2)$. As $L$ increases and $\eta$ decreases, this maximum approaches

```math
\frac{3a}{2}-\frac{2a I-(1-a)J}{2K}.
```

This is less than $1-a$ exactly when

```math
a\lt\frac{2t^2-5t+10/3}{5t^2-13t+10}.
```

The derivative has numerator $-t^2+20t/3-20/3$ over the squared denominator, so the chosen $t$ maximizes the expression for $t\ge 2$. Its value is $`a_*`$. For every fixed $`a<a_*`$ there is a strict margin. Taking $L$ sufficiently large, then fixed, and choosing the slacks sufficiently small gives $T_{h,k}(X+H;X,a)\ll X^{1-a-\delta}$ for some $\delta>0$. The dyadic and shift sums cost only $X^{o(1)}$. Apply the triple reduction and take $a$ arbitrarily close to $`\min(a_*,\alpha c)`$. The [pair bound](../erdos-open-problem-screening/208-fixed-shift-count.md) handles $\alpha c\le2/5$.

The count still permits isolated runs. The loss in the integral-point estimate comes from factors of cofactor degree two, and the determinant width alone falls short of the width needed at $a=5/12$.

Run [the determinant diagnostic](check_triple_determinant.py) with Python 3 to test the two determinant constructions and the corner inequalities on finite data.
