# A counterexample for every non-Dini concave modulus

[Overview](README.md) · [Multiplier criterion](PROOF.md) · [Dini estimate](dini.md) · [Sources](audit.md)

We give a negative answer to [Pereira and Plosker, Conjecture 1](https://arxiv.org/pdf/1405.2845#page=7)
when a simple boundary zero means a zero with nonzero finite
derivative from the closed half-plane. The derivative here is
continuous on that entire half-plane. The examples are differences
of power sums of probability vectors.

More precisely, suppose $`\omega:[0,1]\to[0,1]`$ is continuous,
nondecreasing and concave with $`\omega(0)=0`$, $`\omega(1)=1`$,
and
```math
 \int_0^1\omega(h)\,\frac{dh}{h}=\infty .
```
We can arrange $`|Z'(s)-Z'(t)|\le C\omega(|s-t|)`$ for
$`\Re s,\Re t\ge1`$ and $`|s-t|\le1`$. In contrast, the
[positive result](dini.md) holds when the integral is finite.

## 1. Signed blocks

For $`k\ge2`$ write
```math
 L_k=4^k,\qquad
 \delta_k=2^{-\lceil\log_2(1/\omega(L_k^{-2}))\rceil}.
```
Then $`\omega(L_k^{-2})/2\lt\delta_k\le\omega(L_k^{-2})`$.
The sequence decreases weakly to zero and has divergent sum by
splitting the integral at powers of $`1/16`$. Concavity gives
$`\omega(t)\ge t`$, so the denominator of $\delta_k$ divides
$`2^{4k}`$. For a concrete example without a prescribed modulus
one can simply take $`\delta_k=2^{-\lceil\log_2 k\rceil}`$.
It also has the required monotonicity, limit, divergence and
denominator bound.

With $`|w|\le1`$, set
```math
 \begin{aligned}
 T_L(w)&=L^{-2}\left(\sum_{n=L}^{2L-1}w^n-\sum_{n=2L}^{3L-1}w^n\right)
 =\frac{w^L(1-w^L)^2}{L^2(1-w)},
 \\ C(w)&=1-w+\sum_{k\ge2}(-1)^k\delta_k T_{L_k}(w)
 =\sum_{n\ge0}c_n w^n .
 \end{aligned}
```
The quotient at 1 is read by continuity. The blocks are disjoint,
$`\sum|c_n|=2+2\sum\delta_k/L_k\lt\infty`$ and $`C(1)=0`$.
Also $`2^n c_n`$ is an integer, since in block $k$ the denominator
divides $`2^{8k}`$ and $`n\ge4^k\ge8k`$.

Let $`a_n=\sum_{j=0}^n c_j`$. Besides the unit at $`n=0`$ these
are disjoint triangles. In a block the successive values are
```math
 \frac{(-1)^k\delta_k}{L_k^2}
 (1,2,\ldots,L_k-1,L_k,L_k-1,\ldots,1,0).
```
Their sum is $`(-1)^k\delta_k`$. Since each positive triangle
precedes a negative one of no greater mass, every partial sum of
the $a_n$ is at least one. Thus
```math
 C(w)=(1-w)^2\sum_{N\ge0}w^N\sum_{n=0}^N a_n
 \ \ge\ 1-w>0\qquad(0\le w\lt1),
 \qquad \sum_n |a_n|=\infty.                               \tag{1}
```

## 2. The complex derivative up to the boundary

The polynomial $T_L$ has $`T'_L(1)=-1`$. Put $`x=L|1-w|`$.
On the closed disk,
```math
 |T'_L(w)+1|\le18x\quad(x\le1),\qquad
 |T'_L(w)|\le8/x+4/x^2\le12/x\quad(x\ge1).
```
The first bound follows from $`|T''_L|\le18L`$ by summing the
absolute coefficients of the second derivative. For the second,
the numerator $`w^L(1-w^L)^2`$ has absolute value at most 4 and
its derivative at most $`8L`$.

In any consecutive set of whole blocks $`k\ge K`$, split at
$`L_k|1-w|=1`$. In the small range the alternating constant terms
cost at most $`\delta_K`$, and the sum of the $x$ values is at
most $`4/3`$. In the large range the sum of the reciprocals is
at most $`4/3`$. The total derivative contribution has absolute
value at most $`41\delta_K`$. Each partly included end block costs
at most $`6\delta_K`$ by the absolute coefficients of its first
derivative. Hence the differentiated power series converges
uniformly on the closed disk, including in its ordinary degree
ordering. Integrating along line segments shows that its continuous
sum is the derivative from within the disk at every boundary point.
In particular
```math
 C'(1)=-1-\sum_{k\ge2}(-1)^k\delta_k\le-1.
```

For the prescribed modulus, take $`4^{-m-1}\lt h=|w-v|\le4^{-m}`$
with $`m\ge2`$. Blocks $`k>m`$ contribute at most
$`82\delta_{m+1}\le82\omega(h)`$ to the difference of derivatives.
For the other blocks it suffices to bound
```math
 \sum_{k=2}^m 4^{k-m}\delta_k
```
by a constant times $`\omega(4^{-m})`$, using the second derivative
estimate. When $`2k\le m`$, concavity gives
$`\delta_k\le4^{m-2k}\omega(4^{-m})`$. Thus the corresponding
summands are bounded by $`4^{-k}\omega(4^{-m})`$. When $`2k>m`$,
use $`\delta_k\le\omega(4^{-m})`$ and sum the geometric weights.
Finally $`\omega(4^{-m})\le4\omega(h)`$. Boundedness of the
derivative covers the remaining distances up to 1.

## 3. Probability vectors and the obstruction

Let $`M=\sum_{c_n>0}c_n=1+\sum_k\delta_k/L_k>1`$. For $`c_n>0`$,
put $`2^n c_n`$ copies of $`2^{-n}/M`$ into $y$. For $`c_n\lt0`$,
put $`-2^n c_n`$ such copies into $x$. Both vectors have total mass
one and infinitely many positive entries. Both entropies diverge,
since in each block each sign contributes at least $\delta_k$ to
$`\sum n|c_n|`$. Their difference of power sums is
```math
 Z(s)=\sum_i y_i^s-\sum_i x_i^s=M^{-s}C(2^{1-s}).
```
This is an absolutely convergent generalized Dirichlet series on
$`\Re s\ge1`$ with strictly positive exponents $`\log M+n\log 2`$
for nonzero $c_n$. Its derivative series, grouped by exponent as
in [Definition 2](https://arxiv.org/pdf/1405.2845#page=3), converges
uniformly there by Section 2 and absolute convergence of $C$.
There is no subtraction of two infinite entropies. The factors
$`M^{-s}`$ and $`2^{1-s}`$ and their derivatives are bounded and
Lipschitz there. Since $C$ is Lipschitz, the asserted derivative
modulus follows in the prescribed case.

We have $`Z(1)=0`$, $`Z(s)>0`$ for real $`s>1`$ by (1), and
```math
 \lim_{\substack{s\to1\\\Re s\ge1}}\frac{Z(s)}{s-1}
 =-\frac{\log 2}{M}C'(1)>0 .
```
But the function $U$ of the [criterion](PROOF.md) equals $`a_n/M`$
on $`[\log M+n\log2,\log M+(n+1)\log2)`$. Thus
```math
 \int_0^\infty |U(t)|\,dt
 =\frac{\log 2}{M}\sum_n|a_n|=\infty .
```
Section 2 of that proof excludes every positive multiplier, even a
nonzero arbitrary finite positive measure after shifting the argument
by one. Section 5 therefore excludes every finite or countable exact
catalyst. The [Dini estimate](dini.md) also shows that none of these
examples admits holomorphic continuation through 1.
