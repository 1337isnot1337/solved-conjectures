# How many Sidon marks can lie over a multiplication table?

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/783>.
OpenAI Codex developed the argument for Cinna Davis's project.

The [rounded quadratic result](https://github.com/1337isnot1337/solved-conjectures/blob/545e2ad4da072a25dd06334b816a17d88a3069d1/research/erdos-153-sidon-gaps/QUADRATIC-BOXES.md)
rules out a class of attempts to build a Sidon set with high endpoint
densities by using $`ij`$ as a leading coordinate. Here the low coordinate
can be arbitrary. In the main range, we can even take every possible
low coordinate over every pair. We use
[Ford's divisor estimates, Theorems 1 and 2, pp. 371–372](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=5).

Write

```math
\rho=1-\frac{1+\log\log 2}{\log 2},\qquad
R(m)=(\log m)^\rho(\log\log m)^{3/2-\rho}.
```

In particular $`0\lt\rho\lt1`$. We work with sufficiently large integer
$`m`$. A Sidon set here has distinct unordered sums including doubles.
We write $`Q(A)`$ for the sum of the squares of the successive gaps in
$`A+A`$ divided by $`|A+A|`$, as in
[Problem 2 on p. 345](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17).

## 1. An intersection bound with all low coordinates allowed

Let $`A`$ be an integer Sidon set of diameter $`D`$. For a real
$`B\ge1`$, a shift $`\tau`$, a sign $`\sigma\in\{1,-1\}`$ and
$`J\ge1`$ let $`E`$ consist of all $`a\in A`$ satisfying

```math
|a-\tau-\sigma B i j|\le J B
\qquad\text{for some }1\le i,j\le m,\quad i,j\in\mathbb Z .
\tag{1}
```

**Theorem.** Suppose $`D\ge Bm^2/(\log m)^2`$ and $`JB\le D`$. Then

```math
|E|\ll \frac{D}{B R(m)}+\sqrt{\frac{J D}{R(m)}} .
\tag{2}
```

In particular, under these assumptions, if $`D=O(n^2)`$ for $`n=|A|`$, $`B\gg n`$ and
$`J=o(R(m))`$, the fraction of marks in (1) tends to zero as
$`m\to\infty`$. This includes arbitrary translations and reflections
chosen after seeing the Sidon set. Every family with bounded $`Q(A)`$
has $`D=O(n^2)`$ by Cauchy–Schwarz.

**Products in intervals.** Put $`L=\log m`$. If $`m^2/L^2\le H\le m^2`$,
any interval of length $`H`$ contains at most

```math
O(H/R(m))
\tag{3}
```

distinct positive products of two integers at most $`m`$. To see this,
first enlarge or move the interval so that its intersection with
$`\{1,\ldots,m^2\}`$ is covered by an interval $`(x-h,x]`$ with
$`H\le h\le\min(2H,m^2)`$ and $`h\le x\le m^2`$. One can take
$`h=\min(2H,m^2)`$ and $`x`$ equal to the larger of $`h`$ and the
largest relevant integer, ignoring empty intersections.

Take $`y=m/L^4`$ and $`z=m`$. The products with at least one factor at
most $`y`$ are all at most $`m^2/L^4`$, hence contribute
$`O(H/L^2)`$ distinct integers. Every remaining product has a divisor
in $`(y,z]`$. In Ford's notation $`H_F(x,y,z)`$ counts positive
integers up to $`x`$ with such a divisor. We have
$`y\le\sqrt x`$, $`2y\le z\le y^2`$ and
$`x/(\log z)^{10}\le h\le x`$. By Theorem 2 and then the third range
of Theorem 1(v), their number in this interval is at most

```math
H_F(x,y,z)-H_F(x-h,y,z)
\ll\frac h x H_F(x,y,z)
\ll h u^\rho(\log(2/u))^{-3/2},\qquad
u=\frac{\log(z/y)}{\log y}.
```

Since $`u\asymp(\log L)/L`$ and $`\log(2/u)\asymp\log L`$, this gives
(3). For intervals longer than $`m^2`$ the same upper bound follows
from applying (3) at $`H=m^2`$.

**Proof of (2).** Assign each mark of $`E`$ to just one product
$`p=ij`$ as in (1). Denote the number of marks assigned to $`p`$ by
$`b_p`$, their total by $`s`$, and the number of occupied products by
$`T`$. All these products lie in an interval of length at most
$`D/B+2J\le3D/B`$, so $`T\ll D/(BR(m))`$ by (3). Every ordered
pair of different marks assigned to the same product has nonzero
integer difference of magnitude at most $`2JB`$. The Sidon condition
makes these differences distinct across all products. Consequently

```math
\sum_p b_p(b_p-1)\le4JB,\qquad
s^2\le T\sum_p b_p^2\le T(s+4JB).
\tag{4}
```

If $`s\le2T`$ the first term of (2) suffices. Otherwise
$`s^2\le8TJB`$ gives the second term.

## 2. Arbitrary selection of one low coordinate for each pair

Consider an integer patch

```math
\mathcal P=\{B i j+r_{ij}:1\le i,j\le m\},\qquad
B\ge m^2,\qquad 0\le r_{ij}\lt B,
\tag{5}
```

where $`B`$ and all the $`r_{ij}`$ are integers. No consistency
condition relates the different $`r_{ij}`$. A shift or reflection is
allowed. Define

```math
M(m)=\max_p|\{(i,j)\in\{1,\ldots,m\}^2:ij=p\}|.
```

**Corollary.** For a Sidon subset of (5), of size $`s`$ and diameter
$`D`$, either $`s\le2M(m)`$ or

```math
D\gg s^2 R(m).
\tag{6}
```

If $`D\lt B`$ there are at most two products because the low coordinate
belongs to $`[0,B)`$, giving the first alternative. For
$`D\ge Bm^2/(\log m)^2`$ apply (4) with $`J=1`$. Here
$`s\le m^2\le B`$, so $`s^2\le5BT\ll D/R(m)`$.

It remains to consider $`B\le D\lt Bm^2/(\log m)^2`$.
The integer products lie in an interval of length at most
$`H=2D/B`$. A single product accounts for $`O(m^{2/3})`$ pairs.
Indeed, with positive first coordinates increasing, the successive
steps $`(\Delta i,-\Delta j)`$ are distinct positive integer pairs
by strict convexity of the reciprocal curve. Their total coordinate
sum is at most $`2m`$. Of these steps, at most $`m^{2/3}`$ have
coordinate sum at most $`m^{1/3}`$, and at most $`2m^{2/3}`$ have
larger sum. If $`s\le2m`$ we obtain
$`s\ll m^{2/3}D/B`$ and hence $`D/s^2\gg m^{1/3}`$.

If $`s\gt2m`$, count possible second indices for each first index and
integrate the decreasing summand from zero to $`m`$ to obtain

```math
s\le m+\sum_{i=1}^m\min(m,H/i)
\le m+H(1+\log(m^2/H)).
```

Thus for $`w=H/m^2`$ we have

```math
\frac D{s^2}\gg\frac{1}{w(1+\log(1/w))^2}.
```

Here $`0\lt w\le 2/(\log m)^2`$. The denominator is increasing for
$`0\lt w\lt e^{-1}`$. The right side is therefore
$`\gg(\log m)^2/(\log\log m)^2`$, proving (6) in this case as well.

For any fixed $`\epsilon\gt0`$, $`M(m)\ll_\epsilon m^\epsilon`$
by the elementary divisor bound. Indeed for all sufficiently large
primes $`p`$ one has $`a+1\le 2^a\le p^{\epsilon a/2}`$ for every
nonnegative integer $`a`$. For each remaining prime the ratio
$`(a+1)/p^{\epsilon a/2}`$ is bounded. Multiply over the prime
powers of an integer at most $`m^2`$.

In particular let an $`n`$-mark Sidon set be contained in a union of
a bounded number of patches (5) whose sizes $`m`$ are bounded by
$`n^C`$ for a fixed $`C\gt0`$. One patch contains $`s\gg n`$ marks,
so its parameter satisfies $`m\ge\sqrt s`$. Take $`\epsilon\lt1/C`$
above to exclude the exceptional alternative for large $`n`$. Now (6)
and the fact that the full diameter is at least the diameter in this
patch give

```math
Q(A)\gg R(n)^2
=(\log n)^{2\rho}(\log\log n)^{3-2\rho}.
```

Indeed the sum of the gaps is twice the full diameter and the number
of sums is $`n(n+1)/2`$.

The small-selection exception matters. Given any finite integer
Sidon set, translate it to start at zero and take an integer $`m`$
larger than its diameter with at least as many divisors as there are
marks. For each mark use a separate pair $`(i,m/i)`$ of product
$`m`$ and put that mark in the low coordinate, with $`B=m^2`$.
Thus even a single translated patch with unrestricted parameters and
free low coordinates can contain any prescribed example. The original
unrestricted question remains open.

## Review record

A separate OpenAI Codex session reviewed the written proof on
27 December 2026 at SHA-256
`ea266cd1c1a660067028afc7b0aad5ff19f28f1a1bca40e4774c75b779a68b41`.
It checked the application and parameter ranges of Ford's theorems,
both interval counts, the difference budget and the conclusions for
one and several patches. No proof defect was found. Following that
review we made the inherited assumptions of the fraction statement
explicit. The review excluded priority, formal verification and the
proof of Ford's theorems.
