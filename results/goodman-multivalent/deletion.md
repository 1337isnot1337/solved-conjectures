# Deleting one factor of an inverse coefficient

[Goodman project](README.md) · [Ordered integrals](inverse.md) · [Applications](diagonal.md)

Let $`f=z+a_2 z^2+\cdots`$ be analytic and univalent in the unit disk.
Rotate it so that $`a_2=2A\ge0`$. Write $`H=-f^{-1}(-v)`$. For integers
$`k\ge1`$ and $`L\ge0`$ use the normalization

```math
 D_{k+L,k}=[v^{k+L}]H^k=B_L\xi_L,\qquad
 B_L=\frac{k}{k+L}\binom{2k+2L}{L}.
```

Thus $`\xi_L`$ here has index equal to the excess above $`k`$.
At the Koebe function $`K=z/(1-z)^2`$ all the $`\xi_L`$ are one.
They have modulus at most one by the [inverse estimate](inverse.md).

## The comparison

Put $`d(u)=1-\Re u`$. For $`L\ge1`$ set $`j=k+L-1`$ and
$`M=1+2(L-1)/(2j+1)`$. For every integer $`h\ge0`$ and $`|\zeta|\le1`$,

```math
 d(\zeta A^h\xi_L)\le
 \left(M+\frac1{\sqrt{h+1}}\right)d(\zeta A^{h+1}\xi_{L-1}).
\tag{1}
```

The use of a common direction $`\zeta`$ matters when comparing
successive terms of an alternating sum.

## 1. Which factor to delete

Use the radial slit representation and density argument of the
[inverse estimate](inverse.md). Then $`A=\int_0^1\lambda_s\,ds`$,
with $`|\lambda_s|=1`$. Expand the integral for $`\xi_L`$ in that
note. Its probability space consists of ordered compositions
$`r_1+\cdots+r_m=L`$ with strictly positive parts, and times
$`1>s_1>\cdots>s_m>0`$. Set $`b_i=k+\sum_{\ell\lt i}r_\ell`$.
The density with respect to Lebesgue measure on each such simplex is

```math
 \frac1{B_L}\prod_{i=1}^m 2b_i s_i^{r_i-1}.
\tag{2}
```

The mean of $`\prod_i\lambda_{s_i}^{r_i}`$ is $`\xi_L`$. There are
$`L`$ individual factors, with each of the $`r_i`$ in block $`i`$
having the same time. Choose factor number $`q`$, starting at one,
independently of the path and times, with probability

```math
 \frac{k+q-1/2}{Z},\qquad Z=L(k+L/2).
```

Let $`U`$ be the chosen factor, and $`V`$ the product remaining
after deletion. Remove the time of a block if the block becomes
empty. The key facts are that the chosen time is uniform, and that
the remaining path law is bounded above by $`M`$ times (2) at
length $`L-1`$.

### Uniformity

Integrating in order from the smallest time gives the path mass

```math
 \frac1{B_L}\prod_i \frac{2b_i}{k+L-b_i}.
```

A break after position $`a`$, for $`1\le a\lt L`$, multiplies
the weight by $`2(k+a)/(L-a)`$ independently of all other breaks.
Hence for $`P_q=\Pr(r_1\ge q)`$ we have $`P_1=1`$ and

```math
 P_{q+1}=P_q\frac{L-q}{2k+L+q}.
```

Twice $`(k+q-1/2)P_q`$ is the difference of
$`(2k+L+q-1)P_q`$ and $`(2k+L+q)P_{q+1}`$.
Summing shows that the probability of choosing in block one is
$`(2k+L)/(2Z)=1/L`$.

The first time $`s_1`$ has density $`L s_1^{L-1}`$ independently of
the composition, by scaling all later times by $`s_1`$ in (2).
Conditional on $`r_1`$ and $`s_1`$, the scaled tail has the same
law with parameters $`k+r_1,L-r_1`$. Conditional also on choosing
outside the first block, the selection rule on that tail is exactly
the corresponding rule with the new parameters. By induction the
chosen time in this case is uniform on $`(0,s_1)`$. For $`L>1`$
the mixture has density at $`s`$ equal to

```math
 s^{L-1}+(L-1)\int_s^1 t^{L-2}\,dt=1.
```

At length one the uniformity is immediate. In particular $`\mathbb E U=A`$.

### The law after deletion

Fix a remaining composition of $`L-1`$ with its times and use
$`r_i,b_i,m,s_i`$ now for this shorter path. Put
$`b_{m+1}=j`$, $`s_0=1`$, $`s_{m+1}=0`$ and
$`T_i=\prod_{\ell=i}^m(1+1/b_\ell)`$.
For length zero use the empty path of mass one.
Relative to (2) at length $`L-1`$ the density after deletion is

```math
 \frac{B_{L-1}}{ZB_L}F=\frac{F}{j(2j+1)},
```

where

```math
\begin{aligned}
 F={}&\sum_{i=1}^m (r_i+1)\left(b_i+\frac{r_i+1}2\right)s_i T_{i+1}
 \\ &+\sum_{i=1}^{m+1} 2 b_i(b_i+1/2)(s_{i-1}-s_i)T_i .
\end{aligned}
```

The first sum restores a deleted factor to a still present block.
Its selection weight is summed over all positions in the enlarged
block. The second sum inserts a new singleton, integrating its time
over the gap. Every later block has its $`b_\ell`$ increased by one,
accounting for the products $`T_i`$.

The constant term is $`k(2k+1)T_1`$. The coefficient of $`s_i`$ is

```math
 T_{i+1}\left((5r_i-1)b_i+\frac{5r_i^2+4r_i-1}2\right)>0.
```

Thus we may set every time equal to one to obtain an upper bound.
Evaluate this expression by starting with $`X=k(2k+1)`$ and,
as each block takes $`b`$ to $`b+r`$, updating

```math
 X\longmapsto (1+1/b)X+(5r-1)b+(5r^2+4r-1)/2 .
```

The bound $`X\le b(4b-2k+1)`$ persists. Indeed inserting that
upper bound on the right leaves a gap of
$`(r-1)(3b-2k+3r/2+1/2)\ge0`$ from the next bound.
Consequently $`F\le j(4j-2k+1)`$, which gives the claimed
density ratio $`M`$.

## 2. Comparing phases

It suffices by affinity to take $`|\zeta|=1`$. Put
$`x=1-A`$, $`u=d(\zeta\xi_{L-1})`$, and
$`v=\mathbb E d(\zeta V)\le M u`$ by the density comparison.
In the real Hilbert space of complex random variables with
inner product $`\Re\mathbb E(X\overline Y)`$, the unit vectors
$`\zeta V,\overline U`$ have projections $`1-v,1-x`$ on the
constant unit vector. By Cauchy–Schwarz on the orthogonal components,

```math
 d(\zeta\xi_L)=1-\Re\mathbb E(\zeta VU)
 \le\left(\sqrt{v(1-x/2)}+\sqrt{x(1-v/2)}\right)^2 .
```

Set $`c=1/\sqrt{h+1}`$ and $`C=M+c`$. Weighted Cauchy–Schwarz
bounds the last expression by

```math
 C\left(\frac vM(1-x/2)+\frac xc(1-v/2)\right)
 \le C(Au+x/c),
```

since $`c\le M`$ and $`A\ge0`$. Now $`h(C-1)\ge C(1/c-1)`$,
as the difference is $`(M-1)(h+1-1/c)`$.
Using $`1-A^h\ge h A^h x`$ gives

```math
 1-A^h+A^h C x/c\le C(1-A^{h+1}).
```

Adding $`C A^{h+1}u`$ proves (1) for slit maps and hence by
approximation for all the stated functions. No independence of
$`U`$ and $`V`$ has been assumed.

The [arithmetic check](check_deletion.py) integrates the time density
for small parameters and independently enumerates the simplex
vertices for the remaining density. The argument above establishes
the comparison at all lengths.
