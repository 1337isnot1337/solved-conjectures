# A polynomial upper bound for comparable unit-binomial gaps

[Overview](README.md) · [Lower bound](LOWER.md) · [Audit](AUDIT.md) · [Issue 2458](https://github.com/1337isnot1337/solved-conjectures/issues/2458)

**Theorem.** Consider a nonzero difference of two products of powers of $1+x^d$ and $1-x^d$, allowing nonzero constant and monomial prefactors. Let $p\ge1$ count the powered bases across both sides and let $R$ be the largest exponent gap $d$ divided by the smallest. The number of distinct real roots is

```math
 O\left(p^2 R\log(2R)\right).
```

All exponents are integers, with $d$ positive and the powers of the factors positive. The implied constant is absolute. In particular, for any fixed ratio cap greater than one, the [superlinear construction](LOWER.md) and this theorem put the extremal order between $p\log p$ and $p^2$. The construction uses ordinary factors with plus signs. The upper bound allows both signs and arbitrary multiplicities.

The proof handles nearly coincident exponents without any minimum spacing. Dependence on $R$ remains, so this is a partial result toward Koiran's real τ-conjecture.

## Logarithmic derivative

It suffices to treat $x>0$ because reflection preserves the class. Write $x=\exp(2z/D)$ with $D$ twice the largest gap. In the ratio of the two products use

```math
 1+x^d=\frac{1-x^{2d}}{1-x^d}.
```

On each side of $z=0$, the derivative of the logarithm of the absolute ratio therefore has the form

```math
 H(z)=c+\sum_{i=1}^n b_i u_i\coth(u_i z),
 \qquad 1/S\le u_1<\cdots\lt u_n\le 1,\quad S=2R,\quad n\le 2p.
```

Indeed, $1-x^e=-2e^{u z}\sinh(uz)$ for $u=e/D$, and equal parameters can be merged. If $H$ is identically zero the ratio is constant, so the original difference can vanish on the positive line only at one. A nonzero constant derivative is also immediate. Otherwise take $n\ge1$ with the zero weights removed.

## Uniform central count

For every $T\ge1$ there are $O(nT+n\log(2n))$ zeros with $0<|z|\le T$. We prove this bound with no dependence on $S$.

Set $s_i=u_i^2$ and let $\Lambda(f)=\sum_i b_i f(s_i)$. Rescale $H$ so that

```math
 \max\bigl(|c|,|\Lambda(1)|,|\Lambda(s)|,\ldots,|\Lambda(s^{n-1})|\bigr)=1.
```

This is possible by Vandermonde invertibility. Use the functions
$A(s,z)=\sinh(\sqrt s z)/(\sqrt s z)$ and $B(s,z)=\cosh(\sqrt s z)$, entire in both variables by their power series. The entire numerator is

```math
 N(z)=zH(z)\prod_i A(s_i,z)
 =cz\prod_i A(s_i,z)+\sum_i b_i B(s_i,z)\prod_{j\ne i} A(s_j,z).
```

We first bound $N$ from below somewhere on the unit circle. In $zH(z)$ the constant coefficient is $\Lambda(1)$ and the linear coefficient is $c$. The coefficient at degree $2j$ for $j\ge1$ is

```math
 2(-1)^{j-1}\pi^{-2j}\left(\sum_{l=1}^{\infty} l^{-2j}\right)\Lambda(s^j).
```

This follows by logarithmically differentiating Euler's product for $\sinh w/w$ inside $|w|<\pi$. Cauchy's coefficient estimate gives $\max_{|z|=1}|zH(z)|\ge\pi^{-2n}$. Each $A(s_i,z)$ has modulus at least $2-\sinh(1)>1/2$ there by its series. Hence some $z_0$ of modulus one satisfies $|N(z_0)|\ge(2\pi^2)^{-n}$.

For the upper bound one cannot assume the $b_i$ are bounded. Use the Newton interpolation basis $P_j(s)=\prod_{l<j}(s-s_l)$ for $1\le j\le n$. Then $|\Lambda(P_j)|\le 2^{j-1}$ by the moment normalization. Interpolating $B(s,z)/A(s,z)$ at the nodes and applying $\Lambda$, the coefficient of $\Lambda(P_j)$ after multiplication by all the $A$ factors is

```math
 U_j=
 \left(\prod_{l>j} A(s_l,z)\right)
 \sum_{i=1}^j
 \frac{B(s_i,z)\prod_{l\le j,\ l\ne i}A(s_l,z)}
 {\prod_{l\le j,\ l\ne i}(s_i-s_l)}.
```

The identity extends to all $z$ by analyticity. For fixed $z$, $U_j$ extends holomorphically across coincident nodes. Indeed multiplying by the Vandermonde in the first $j$ variables gives an entire alternating function. It vanishes on each diagonal, so we may divide by each linear difference in turn. After each division vanishing on the other diagonals persists by continuity from their points off the removed diagonal.

Apply the maximum modulus principle in the first $j$ variables successively on the circles $|s_l|=1+l/n$, leaving the other nodes fixed. On their product all the differences in the denominator have modulus at least $1/n$. Both $A$ and $B$ have modulus at most $\exp(\sqrt2 |z|)$ there and at the remaining real nodes. Thus

```math
 |U_j|\le j n^{j-1}\exp(\sqrt2 n|z|),\qquad
 |N(z)|\le (|z|+n^2(2n)^n)\exp(\sqrt2 n|z|).
```

Jensen's formula centered at $z_0$ with outer radius $2(T+1)$ bounds the number of zeros in the disk of radius $T+1$ by

```math
 \frac{\log \max_{|z-z_0|=2(T+1)}|N(z)|-\log |N(z_0)|}{\log 2}.
```
 This gives the asserted order and covers the real interval in question.

## Uniform tail count

For $z\ge T=Cn\log(2S)S$ with a sufficiently large absolute $C$, the functions $1,u_i\coth(u_i z)$ in increasing parameter order have all initial Wronskians nonzero. To see this, expand along the constant column for a prefix with $m$ other columns. For the rows of derivative orders $r=1,\ldots,m$ use

```math
 \frac{d^r}{dz^r}\bigl(u\coth(uz)\bigr)
 =2(-2)^r u^2 e^{-2uz}
 \left[u^{r-1}+E_r(u)\right],\quad
 E_r(u)=u^{r-1}\sum_{l\ge2} l^r e^{-2(l-1)uz}.
```

Remove the nonzero row and column factors. On every complex disk of radius $1/(2S)$ about the parameter interval we have $|u|\le 2$ and $\Re u\ge1/(2S)$. Using $l\le2^{l-1}$ shows that $|E_r|\le 2^{2n+1}e^{-z/S}$ there for the stated range of $z$.

Replace column $j$ by the divided difference at $u_1,\ldots,u_j$ of each row function. This invertible column transformation sends the monomial part to a matrix whose row $r$ gives the coefficients of the monomial of degree $r-1$ in the monic Newton basis. The inverse has row sums in absolute value at most $2^n$ since each Newton polynomial is a product of factors with roots in $[0,1]$. Each transformed error entry is bounded by

```math
 (2S)^n 2^{2n+1}e^{-z/S}
```

by the real divided difference mean-value theorem and Cauchy's derivative estimate on the parameter disks. Thus the inverse monomial matrix times the error has maximum absolute row sum below one for large enough $C$, proving invertibility. No spacing lower bound has entered.

Consequently every nonzero combination has at most $n$ distinct zeros on that tail. For completeness, divide by the first function, which has no zeros, and differentiate. Each initial Wronskian of the new list equals the corresponding initial Wronskian with one more column in the old list divided by the first function to the power of the old list's prefix length. This follows by the product rule and expansion along the resulting constant column. Induction and Rolle's theorem give the count, with constant quotients handled directly. Reflection of $z$ gives the same result on the other tail.

Combining both counts at this $T$ gives $O(n^2 S\log(2S))$. Each of the two logarithm intervals costs at most one further root by Rolle. Allow $x=1$ separately, apply the argument to the reflected polynomial and include the origin. This proves the theorem.
