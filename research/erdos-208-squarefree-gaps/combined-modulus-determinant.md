# Two coprime moduli in the local triple determinant

**Status:** Unconditional partial result for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The maximum-gap conjecture remains open.

Let $B(X,H)$ count starts up to $X$ of length-$`H`$ runs without squarefree integers. For fixed $c>0$ and $H\sim c\log X/\log\log X$,

```math
B(X,H)\le X^{\max\{1-(6/\pi^2)c,\ 5929/10000\}+o(1)}.
```

This raises the range of the [relative run and exact-gap counts](finite-range-density.md) to $(6/\pi^2)c<4071/10000$. The point count combines the original CRT modulus with a coprime local modulus on the cofactor curve. It applies when the cofactor polynomial has a repeated root modulo either prime of the CRT modulus.

## The combined determinant

In the notation of the [first triple determinant](higher-degree-triple-determinant.md), fix $M=p^2q^2\asymp X^\kappa$ and the residue $B_0$ with

```math
r^2v\equiv B_0\pmod M.
```

Write $r=r_0+x$, where $|x|\ll X^\lambda$, $r\asymp r_0\asymp X^\gamma$, and $|v|\ll X^\nu$. We have $\nu=1-2\gamma<\kappa$, so a given prime $r$ has at most one eligible cofactor. The first determinant gives a curve in $x,v$ on each interval. Its degree is bounded and its coefficients have height $X^{O(1)}$. Factor it over the rationals. A factor that is irreducible over the rationals but reducible over the algebraic closure contributes only a bounded number of rational points, by intersection of conjugate components.

Fix a geometrically irreducible primitive factor $G(x,v)$ of $v$-degree $d\ge2$. Choose an integer $D\ge2(d-1)$. Use the monomial columns $x^i v^j$ for $0\le j<d$ and $0\le i<n_j$, where $n_j=D-2(d-1-j)+1$. Put

```math
N=\sum_j n_j,\qquad S=\sum_j\binom{n_j}{2},
\qquad Q=\sum_j jn_j,\qquad P=\sum_j(d-1-j)n_j .
```

An $N$-row minor has size $O(X^{\lambda S+\nu Q})$. The [column argument for the first determinant](higher-degree-triple-determinant.md#a-determinant-divisible-by-powers-of-the-crt-modulus) shows that $M^P$ divides it. In brief, change $x$-powers to $r$-powers and multiply each row by $r^{2(d-1)}$. Collect columns with the same remaining power of $r$. Their powers of $r^2v$ are consecutive. Taking binomial differences about $B_0$ extracts one factor of $M$ per pair in each group. The original row multipliers are units modulo $M$.

Now take the $N$ points of the minor from a single nonsingular residue class of $G$ modulo a prime $\ell$ of size $X^\eta$, with $0<\eta<\gamma$ and $\ell\nmid M$. The [local implicit-function argument for the determinant method](https://ora.ox.ac.uk/objects/uuid%3Ac5ab1264-e082-4664-8c45-ae6d7b6f81a1/files/m73013a42d9d1586d603c5a67baef1e0d#page=14) gives a second divisibility, by $\ell^{\binom N2}$. Choose the coordinate whose complementary partial derivative is a unit. The other coordinate is a power series with integral $\ell$-adic coefficients in the chosen coordinate minus its fixed residue. Lift its constant term by Hensel's lemma and solve for each successive coefficient with the unit partial. The chosen parameter lies in $\ell\mathbb Z_\ell$. Expand the rows in its powers, truncating modulo a sufficiently high power of $\ell$. A nonzero determinant term uses distinct coefficient rows, so the sum of the parameter exponents is at least $\binom N2$.

The minor is consequently divisible by $M^P\ell^{\binom N2}$. If

```math
\lambda S+\nu Q<\kappa P+\eta\binom N2
```

with a fixed margin, every full minor vanishes for large $X$. The resulting nonzero auxiliary polynomial has $v$-degree less than $d$ and is coprime to $G$. Bézout gives boundedly many points per class. The argument also works if the class has fewer than $N$ points.

To cover all nonsingular integer points, take a sufficiently large fixed number of primes of size $X^\eta$, with constants uniform in the box. Bertrand's postulate supplies the primes by iterating over intervals with successively doubled endpoints. For any point, a nonzero partial derivative has size $X^{O(1)}$, so only a bounded number of these primes divide it. Thus some selected prime makes the reduction of each point nonsingular. There are $O(\ell)$ classes on the nonzero fixed-degree reduction of $G$. The singular points in characteristic zero contribute a bounded number, by intersecting with a nonzero partial derivative. This proves an $O(X^\eta)$ count in the initial interval.

## Exponent

Take $a_1=4071/10000$, $2/5<a\le a_1$ and $b=1-a$ in the [triple reduction](../erdos-open-problem-screening/208-triple-reduction.md). Set $\sigma=\log(DE)/\log X$, $\gamma=\log R/\log X$, $\kappa=2\sigma$ and $\nu=1-2\gamma$. Here the $D,E,R$ inside logarithms are the dyadic prime scales. As in the first determinant, choose the degree ratio $49/9$ and write

```math
I=\frac{37}{18},\quad J=\frac{43}{18},\quad K=\frac{1627}{162},
\qquad
\lambda=\frac{\kappa I-\nu J}{K}-10^{-5}.
```

A sufficiently large fixed degree parameter gives the first auxiliary polynomial at this width, uniformly over the prime boxes. Their limiting coordinate ranges are $2b/3\le\sigma\le a$ and $b/3\le\gamma\le a/2$, with an $o(1)$ slack at the lower endpoints from the dyadic scales.

For $d=2$ take $D=12$, so the two lengths are $11,13$ and $(S,Q,P,N)=(133,13,11,24)$. For $d=3$ take $D=17$, so the lengths are $14,16,18$ and $(S,Q,P,N)=(364,52,44,48)$. The two point-count exponents from the combined determinant are

```math
\eta_2=\frac{133\lambda+13\nu-11\kappa}{276}+10^{-5},
\qquad
\eta_3=\frac{364\lambda+52\nu-44\kappa}{1128}+10^{-5}.
```

Both are positive and below $\lambda<\gamma$ throughout the prime boxes, as can be seen at the corners since all the parameters are affine. In particular $\ell$ differs from $p,q$ for large $X$. For $d\ge4$ the [ordinary box bound](higher-degree-triple-determinant.md#counting-points-on-the-factors) gives $X^{\lambda/4+o(1)}$ points or fewer. The original arguments for cofactor degrees zero and one also apply.

The three box exponents $\sigma+\gamma-\lambda+\eta_2$, $\sigma+\gamma-\lambda+\eta_3$ and $\sigma+\gamma-3\lambda/4$ are affine and increasing in both $\sigma$ and $\gamma$. This follows by differentiating the displayed rational linear forms. It suffices to evaluate them at $\sigma=a,\gamma=a/2$. At $a=a_1$ the three savings $\lambda-\eta_2$, $\lambda-\eta_3$ and $3\lambda/4$ exceed $0.0177801$, $0.02175$ and $0.0192040$, respectively. All exceed the required $5a_1/2-1=0.01775$. For smaller $a$ the gap stays positive, since the maximal residual exponent is increasing along $(a,a/2)$ while $1-a$ is decreasing. The fixed positive margins absorb the dyadic endpoint slacks.

For $(6/\pi^2)c>2/5$, use $a$ below both $(6/\pi^2)c$ and $a_1$ in the triple reduction and let it approach the smaller of them. Use the original pair argument for smaller $c$. This proves the stated upper count. The new bound for triples discards the large-product assignments in the relative count. The estimate still permits isolated starts.

## The small-lift form of the quadratic calculation

The quadratic calculation also has a form in the lift $z=(r^2v-B_0)/M$. Take 26 columns $x^i,zx^i$ for $0\le i\le12$, with two fixed rows of monomial values and first $x$-derivatives at $P_0=(-r_0,-B_0/M)$, both scaled by $M$. Add 24 actual rows. The two fixed rows make the determinant divisible by $r^2$ at each actual prime $r$: modulo $r^2$, its row times $M$ equals the first fixed row plus $r$ times the second. Local divisibility still comes from only the 24 actual rows.

To see the identity with the shorter quadratic matrix, shift the $z$-block to $(z+B_0/M)x^i$. Its two fixed entries are zero. In the scalar block use $1,x$ and $r^2x^i$ for $0\le i\le10$, a triangular change with unit determinant. Expand in the two fixed rows, then remove $r^2$ from each actual row and $1/M$ from each of the 13 cofactor columns. Up to sign, the result is the 24-row determinant in $x,v$ multiplied by $M^{-11}\prod r^2$. Working in $x,v$ makes the coprime divisibilities explicit and gives a stronger cubic estimate.

Run [the exact diagnostic](check_combined_modulus_determinant.py) with Python 3 for the two simultaneous determinant divisibilities, the lift identity and the rational prime-box exponents.
