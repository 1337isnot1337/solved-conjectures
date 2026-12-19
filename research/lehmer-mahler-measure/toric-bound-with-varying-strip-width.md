# A discriminant-uniform estimate for the angular toric coefficient

Retain the even-degree, finite-split construction and its specified
unit/sign fiber. Along any hypothetical sequence of Salem numbers tending
to one, write $`d=[F:\mathbb Q]`$, $`D=D_F`$, $`D_E=D^2R_E`$ and

```math
\ell=\log d,\qquad u=\frac{1+d^{-1}\log D_E}{\ell},\qquad
H(u)=u(1+\max(0,\log(1/u))).
```

For all sufficiently large $`d`$ there is an absolute constant $`C`$ such that
the probability toric coefficient of the translated genus form satisfies

```math
 P_A(k)\ge D^{-1/2}(\pi/4)^d\exp(-C d H(u)).
```

In particular the loss beyond $`D^{-1/2}(\pi/4)^d`$ is at most exponential
in $`d`$ over the whole family. It is subexponential whenever
$`\log D=o(d\log d)`$, including trace fields of growing root discriminant
$`D^{1/d}=d^{o(1)}`$. At bounded root discriminant its logarithm has
absolute cost $`O(d\log\log d/\log d)`$. Here and below sufficiently large
degree permits bounding the Salem number by two. The proof uses the
[exact toric formula and strip estimates](norm-one-toric-lower-bound.md)
and the [trace-polynomial discriminant and prime bounds](relative-lvalue-damping.md).

## The Euler product with variable distance from one

Put $`Y=\sqrt d`$ and $`\delta=a/\ell`$, with
$`1\le a\le\ell/8`$. Let $`N_q`$ count primes of $`F`$ of norm $`q`$.
The trace-polynomial estimates LF2 and LF6 give
$`N_q\le q+C\sqrt{qd\ell}`$ and $`N_q\le d`$. On expanding the log Euler
product, each prime ideal of norm $`q`$ costs at most $`2q^{-1-\delta}`$.
Summing over all integers $`2\le q\le Y`$ bounds the contribution by
$`O(Y+\sqrt{d\ell Y})=O(d^{3/4}\sqrt\ell)`$, uniformly in $`a`$.

For powers $`q=p^f>Y`$ with $`f\ge2`$, the sum of $`p^{-f}`$ is
$`O(Y^{-1/2})`$. Indeed, primes $`p>\sqrt Y`$ contribute at most
$`2\sum_{n>\sqrt Y}n^{-2}`$. For each $`p\le\sqrt Y`$, the geometric
tail from its first admissible exponent is at most $`2/Y`$.
Multiplication by $`2d`$ covers their prime ideals. For $`f=1`$, partial
summation with Chebyshev's bound $`\pi(x)\ll x/\log x`$ gives

```math
\sum_{p>Y}p^{-1-\delta}\ll
\int_Y^\infty\frac{dt}{t^{1+\delta}\log t}
=\int_{a/2}^\infty\frac{e^{-v}}v\,dv\le\frac{2}{a}e^{-a/2}.
```

For completeness, the primes in $`(n,2n]`$ divide the central binomial
coefficient, which is at most $`4^n`$. Summing over dyadic intervals gives
$`\sum_{p\le x}\log p\ll x`$. Splitting at $`\sqrt{x}`$ then gives the
prime-count bound used above. Thus, with absolute constants,

```math
\log\zeta_F(1+\delta)\ll d^{3/4}\sqrt\ell+d e^{-a/2}/a.
```

The same estimate with twice the right side holds over $`E`$, by
$`\zeta_E(s)\le\zeta_F(s)^2`$ for real $`s>1`$.

## Choosing the width before taking the edge value

Use HL6 with its explicit uniform constant, before any fixed-width
small-order estimates. Cauchy's derivative estimate and the pole removal
for zeta cost $`O(1+\log(1/\delta))`$ in the logarithm. The resulting
common bound $`V`$ for the two angular Hecke functions, the first derivative
of the first one, and pole-removed zeta therefore satisfies

```math
\log V\ll d^{3/4}\sqrt\ell + d e^{-a/2}/a
 + \delta(\log D_E+d+\log(2+|r|))+1+\log(1/\delta).
```

This also bounds $`\log^+L_F(1,\eta_{E/F})`$ by the same strip argument
over $`F`$. Its conductor $`DR_E`$ is at most $`D_E`$ and all of its real
gamma shifts are bounded. The positive-product inequality HL8 then gives
$`L_E(1,\lambda)\ge3/(256V^7)`$. It applies for each chosen width because
its derivative step chooses $`\alpha=2^{-8}V^{-8}`$ with $`V\ge4/\delta`$.

Choose $`a=2(1+\max(0,\log(1/u)))`$. Since $`u\ge1/\ell`$, this is
admissible eventually. Then $`e^{-a/2}\le u`$ and
$`\delta(\log D_E+d)=2dH(u)`$. The frequency bound VF2 gives
$`|r|=O((\log(2d))^3)`$. All the other terms are $`O(dH(u))`$ since
$`dH(u)\ge d/\ell`$. We obtain both

```math
 L_E(1,\lambda)\ge\exp(-C d H(u)),\qquad
 L_F(1,\eta_{E/F})\le\exp(C d H(u)).
```

In the probability formula TP8, monotonicity bounds $`\zeta_F(2)`$ by
the Euler estimate at the chosen width. The frequency weight costs
$`O(1+|r|)`$ in the logarithm by HZ8 and VF6 along this sequence. The
literal local correction factors are at least one. Substitution proves the
claimed inequality. Finally LF2 gives $`\log D\le d\log d+O(d)`$, and the
relative discriminant satisfies $`\log R_E=o(d)`$ in this Salem regime.
These facts imply $`u=O(1)`$ and give the three stated ranges.

The estimate concerns $`P_A(k)`$. The [binary-orbit cutoff and
projected evaluation bound](polynomial-cutoff-on-the-binary-torus.md)
give a way to use it on the original product. That bound still needs
an estimate uniform in the field. The author and an independent
reviewer checked the varying-width argument against HL6–11, TP8 and LF2/6.
