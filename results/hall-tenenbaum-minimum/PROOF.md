# The mean minimum of shifted divisor functions

[Arithmetic comparison](SIEVE.md) · [Sources and review](REVIEW.md) · [Finite checks](check.py)

## The Hall–Tenenbaum conjecture

Write $`\tau(m)`$ for the number of positive divisors of $m$. For each fixed
integer $`k\ge1`$, as $`x\to\infty`$,

```math
\sum_{1\le n\le x}\min_{0\le j\lt k}\tau(n+j)
\asymp_k
x(\log x)^{k(2^{1/k}-1)}(\log\log x)^{-(k-1)/2}.
\tag{1}
```

[Hall and Tenenbaum, p. 376, Theorem 2](https://tenenb.perso.math.cnrs.fr/PPP/local-behaviour.pdf#page=2)
proved the lower bound and conjectured this order of magnitude. We prove both
bounds. The constants need not be the same, and $k$ is fixed.

The reason for the power of the second logarithm is that the relevant samples
are near a diagonal. After a change of probability measure, each of $k$
independent counts fluctuates on the scale $`\sqrt{\log\log x}`$. To contribute
substantially to the minimum, all the other counts have to be close to the first.
The cost in each of the $k-1$ remaining coordinates is the reciprocal of that
scale.

## A more general theorem

Fix distinct integer shifts $`h_1,\ldots,h_k`$ and $`0\lt\delta\le1`$.
Let $`f_i`$ be positive multiplicative functions with $`f_i(1)=1`$ and

```math
f_i(p)=b_i>1,\qquad
1\le f_i(p^\nu)\le B(\nu+1)^B\qquad(\nu\ge1)
```

for every prime $p$, where $`b_i`$ and $`B\ge1`$ are fixed. Put $`a_i=\log b_i`$.
Let $u$ solve

```math
 \sum_{i=1}^k \frac{\max\{0,\log(u/a_i)\}}{a_i}=1.
\tag{2}
```

The left side is continuous, is zero at $`\min_i a_i`$, and increases strictly
from there to infinity. Write

```math
 I=\{i:a_i\lt u\},\qquad s=|I|,\qquad
 \gamma=\sum_{i\in I}(u/a_i-1).
```

**Theorem.** Uniformly in $`x^\delta\le y\le x`$, as $`x\to\infty`$,

```math
 \sum_{x\lt n\le x+y}\min_{1\le i\le k} f_i(n+h_i)
 \asymp y(\log x)^\gamma(\log\log x)^{-(s-1)/2}.
\tag{3}
```

The constants may depend on the fixed data. This includes arbitrary fixed
positive powers $`\tau^{c_i}`$, by taking $`a_i=c_i\log 2`$. In particular
when all $`f_i=\tau`$, (2) gives $`u=2^{1/k}\log 2`$, so every index belongs to
$I$ and $`\gamma=k(2^{1/k}-1)`$.

For consecutive shifts $`0,\ldots,k-1`$ this proves (1) by dyadic summation.
The last half gives the lower bound. For the upper bound, on dyadic intervals
with lower endpoint at least $`\sqrt{x}`$ the two logarithmic factors are
comparable to their values at $x$, and the lengths sum to at most $x$.
The leftover range ends at most at $`2\sqrt{x}`$ and contributes
$`O(\sqrt{x}\log x)`$ by summing $`\tau(n)`$ over it.

## From divisibility to independent variables

Write $`L=\log\log x`$ and let $`P_1,\ldots,P_k`$ be independent Poisson
variables of mean $L$. The [comparison theorem](SIEVE.md) applies to
$`F(v_1,\ldots,v_k)=\min_i v_i`$, since this function is nondecreasing in
each argument and $`F(2v)=2F(v)`$. Thus the left side of (3) divided by $y$
is bounded above and below by positive constant multiples of

```math
 \mathbb E\exp\bigl(\min_i a_i P_i\bigr).
\tag{4}
```

The comparison is needed at the level of expectations. An approximation
holding outside a set of density zero would allow the exceptional set to
carry most of the mean.

## Evaluation of the expectation

Put $`z_i=\max\{1,u/a_i\}`$ and $`\theta_i=(\log z_i)/a_i`$. Then
$`\theta_i>0`$ exactly for $`i\in I`$, and (2) says
$`\sum_i\theta_i=1`$. Take independent Poisson variables $`Q_i`$ of means
$`z_iL`$ and write $`W_i=a_iQ_i`$. Dividing the two Poisson mass functions
at each integer gives the exact identity

```math
 \mathbb E\exp\bigl(\min_i a_iP_i\bigr)
 =e^{\gamma L}
 \mathbb E\exp\left(\min_i W_i-\sum_{i\in I}\theta_iW_i\right).
\tag{5}
```

All $`W_i`$ with $`i\in I`$ now have mean $uL$. We will use two immediate
consequences of Stirling's formula. A Poisson variable of mean $`cL`$ for
fixed $`c>0`$ has maximum point mass $`O_c(L^{-1/2})`$, and its mass at
each integer within $`A\sqrt L`$ of $`cL`$ is $`\gg_{c,A} L^{-1/2}`$ for
fixed $A$. Indeed the mode is within one of $`cL`$ and the logarithm of the
mass throughout this range is $`-\frac12\log L+O_{c,A}(1)`$.

**Upper bound.** Fix any $`i_0\in I`$. The weighted mean in (5) exceeds
the minimum over all coordinates by at least

```math
 \min_{i\in I}\theta_i
 \left(\max_{i\in I} W_i-\min_{i\in I} W_i\right)
 \ \ge\ c\sum_{i\in I\setminus\{i_0\}} |W_i-W_{i_0}|,
 \qquad c=\frac1s\min_{i\in I}\theta_i .
```

Condition on $`W_{i_0}=w`$. For every other $`i\in I`$ the expectation
of $`e^{-c|W_i-w|}`$ is bounded uniformly by

```math
 O(L^{-1/2})\sum_{m\ge0}e^{-c|a_i m-w|}\ll L^{-1/2},
```

by summing two geometric series. Independence gives the upper bound
$`O(L^{-(s-1)/2})`$ for the expectation on the right of (5).

**Lower bound.** Choose $`Q_{i_0}=m`$ so that
$`w=a_{i_0}m\in[uL-\sqrt L,uL]`$. There are $`\asymp\sqrt L`$ disjoint
choices. For each other $`i\in I`$ require $`Q_i=\lceil w/a_i\rceil`$.
All these counts, including $m$, are within $`O(\sqrt L)`$ of their means,
so each choice costs a probability of at least a constant times $`L^{-s/2}`$.
For every $`i\notin I`$ independently require $`L\le Q_i\le L+\sqrt L`$.
These requirements have probabilities bounded below by positive constants
by the same point-mass estimate. They give $`W_i\ge uL`$ even in the
boundary case $`a_i=u`$.

The minimum is now $w$, and the weighted mean is at most
$`w+\max_i a_i`$. Summing over $m$ gives a lower bound of order
$`L^{-(s-1)/2}`$ for the expectation in (5). Since
$`e^{\gamma L}=(\log x)^\gamma`$, the theorem follows.
