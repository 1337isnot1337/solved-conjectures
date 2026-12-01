# Effective exhaustion of three algebraic tests for each input

Fix an odd $n>2$ and write $K=\lfloor\log_2 n\rfloor$. The [period-lift finiteness theorem](period-lifts.md) applies to the centered trinomial obtained from $dn=2^h-1$ with even $h$. Here we give an effective cutoff and include the two endpoint binomial tests. All bounds are unconditional.

## The centered trinomial

For $2^k<n$, $k\ge1$, $2r\mid h$ and $T=d2^{k-h/2}$, consider $X^{2r}-TX^r-1$. If it is reducible over the rationals, then

```math
h\le\exp\bigl(O((\log(2n))^5)\bigr)
```

with an absolute effective constant. For each fixed $k$ one even has $h\le C_k n^{C_k}$ with a computable $C_k$.

It suffices to consider $h>4k$. The denominator restriction gives an odd prime $\ell\mid\gcd(k,r)$ and $c\in\mathbb Z[1/2]$ with $nL_\ell(c)=2^k(2^{h/2}-2^{-h/2})$. Put

```math
y=2^k(2^{h/2}+2^{-h/2}),\qquad
f(X)=n^2 L_\ell(X)^2+4^{k+1}.
```

Then $y^2=f(c)$ and both coordinates are dyadic rationals. The polynomial has degree $m=2\ell$ and has no multiple roots. Indeed a multiple root would be a critical point with $L_\ell(X)=\pm 2^{k+1}i/n$, whereas the critical values of $L_\ell$ are among $\pm2i$ by the derivative calculation in the finiteness theorem. These are incompatible with $n>2^k$.

The logarithmic coefficient height of $f$ is at most $\log(2n^4)$. All coefficients are nonnegative, $L_\ell(1)<2^\ell$ for $\ell\ge3$, and $2^\ell\le2^k<n$. Apply Theorem 2.2 of Bérczes, Evertse and Győry over the rational field with $S$ consisting of the infinite place and 2. In their notation the field degree and discriminant are 1, the set of places has size 2, $Q_S=2$ and the multiplier is 1. Their formula (2.6), with an enlarged numerical constant, bounds the absolute logarithmic height of $y$ by

```math
(8m)^{10000m^4}\,2^{20m^3}\,(2n^4)^{50m^4}.
```

This height is at least $\log y\ge(h/2)\log2$. Taking $m\le2k\le2K$ proves the first bound, and keeping $k$ fixed proves the second one. [Bérczes, Evertse and Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168)

## The two endpoint binomials

There is an effective $H(n)$ such that whenever $h>H(n)$ and $dn=2^h-1$, for **every** allowed $k$ neither of the positive integers

```math
1+d2^k,\qquad 2^{h-k}-d
```

is a perfect power. Here $h$ can be odd or even. Thus the identities

```math
d(n-2^k)=2^h-(1+d2^k)=2^k(2^{h-k}-d)-1
```

can supply binomial polynomial factors at only effectively bounded lifts. For positive integer $b>1$, reducibility of $X^r-b$ for any $r$ requires $b$ to be a perfect power, by the positive-radical argument in the [classification](moving-exponent.md). The reciprocal polynomial gives the same necessity for $bX^r-1$.

Take $h>4K+4$, so both integers exceed 1. If either equals $w^j$ with integers $w,j\ge2$, then, for $`e\in\{0,1,2\}`$, one of the equations below holds:

```math
\begin{aligned}
n w^j &= 2^{k+e}x^3+n-2^k, & h&=3t+e, & x&=2^t,
\\ n w^j &= (n-2^k)2^e x^3+1, & h-k&=3t+e, & x&=2^t.
\end{aligned}
```

In the first case substitute $nd=2^h-1$ into $n(1+d2^k)$, and in the second into $n(2^{h-k}-d)$. Both cubics have nonzero constant term and three simple roots. Their coefficients and the multiplier $n$ are positive in absolute value when nonzero and bounded by $4n$.

Use the rational field and ordinary integers, so $S$ consists of the infinite place alone. Theorem 2.3 of Bérczes, Evertse and Győry bounds $j$ effectively, since $w\ge2$. Formula (2.7) gives $j\le 90^{120}(4n)^{33}$. For every $j$ in this range, their Theorem 2.1 if $j\ge3$, or Theorem 2.2 if $j=2$, bounds $\log x$ effectively. Now $h\le k+2+3\log x/\log2$. Taking the maximum for the finitely many $k,e,j$ and the two cubics gives the claimed cutoff. In particular these formulas give $H(n)\le\exp(O(n^{99}))$ with an absolute effective constant: the logarithm of the bound in (2.4) for the height of $x$ is $O(j^3+j^2\log(2n))$ at fixed degree 3. [Bérczes, Evertse and Győry, Theorems 2.1–2.3](https://arxiv.org/pdf/1301.7168)

These cutoffs justify exhaustive testing of these factorizations in principle for any specified $n$. They are too large for a practical general test, and give no proof that any of the finite possibilities supplies a proper divisor.
