# The sharp density when the number of forbidden facets grows

Let $`H_k^r`$ consist of any $`k`$ of the $`r+1`$ facets of an $`(r+1)`$-set.
All choices are isomorphic. Write $`\pi(H_k^r)`$ for the limiting maximum
edge density of an $`r`$-uniform hypergraph in which each $`(r+1)`$-set
contains at most $`k-1`$ edges. The limit as the number of vertices tends
to infinity exists by averaging over induced subgraphs.

**Theorem.** Uniformly for $`3\le k\le r+1`$ as $`k\to\infty`$,

```math
\frac{k}{r}\big(1-O(k^{-1/10})\big)
\ \le\ \pi(H_k^r)\ \le\ \frac{k-1}{r+1}.
```

The upper bound here is just averaging over $`(r+1)`$-sets. A sharper
known bound is $`(k-2)/r`$. [Pikhurko, Yang and Zhu](https://arxiv.org/pdf/2610.11757v2#page=3)
(PYZ, Theorem 1.2 and Corollaries 1.3–1.4) obtained the asymptotic
equivalent $`k/r`$ for $`k/\log r\to\infty`$ and a lower bound
$`(1/2-o(1))k/r`$ for general growing $`k`$. The new range includes
arbitrarily slow growth. The theorem gives no leading constant for fixed $`k`$.

## Why allow repeated colors?

In the [random kernel construction of PYZ, §3](https://arxiv.org/pdf/2610.11757v2#page=6),
a selected facet defines a point. The points from the same parent lie
on a line. Moving from projective three-space to a projective plane
lets us use a large maximal arc, but raises the chance that a possible
extension collapses this line to a point. Over the field of order $`q`$,
the chance per extension is now $`q^{-2}`$. With $`q=o(r)`$, ruling out
all collapses by the union bound requires far fewer than $`r^2`$
possible extensions. Requiring the $`r`$ vertex colors to be distinct
would then discard almost all sets.

Instead encode the first, second and subsequent occurrences of each
color by consecutive slots. A deletion always removes the last occupied
slot of its color. We pay for repeated colors in the **number of
allowed deletions**, where the growing budget can absorb them.

## A plane arc

Let $`t\le q`$ be powers of two, $`t\ge2`$. We use
[Denniston's maximal arc construction](https://doi.org/10.1016/S0021-9800(69)80095-5).
Here are the details needed. Identify the affine plane over
$`\mathbb F_q`$ with $`\mathbb F_{q^2}`$ and let $`Q(z)=z^{q+1}`$ be
the norm. For an additive subgroup $`D\le\mathbb F_q`$ of size $`t`$,
take the projective point set $`C`$ consisting of the affine points
with $`Q(z)\in D`$. It has

```math
|C|=1+(t-1)(q+1)=(t-1)q+t
```

points, since the norm on nonzero elements is onto with kernel of
size $`q+1`$. Every projective line meets $`C`$ in at most $`t`$ points.
Indeed the line at infinity misses it. On an affine line $`x+sy`$,
$`s\in\mathbb F_q`$, $`y\ne0`$, the norm is

```math
Q(x)+As^2+Bs,\qquad A=Q(y),\quad B=x^qy+xy^q.
```

If $`B=0`$ this takes all values once. Otherwise the additive map
$`s\mapsto As^2+Bs`$ has kernel of size two. Its image $`J`$ has
index two and $`Q(x)\notin J`$, since a zero of the norm on the line
would imply $`x/y\in\mathbb F_q`$ and $`B=0`$. The coset
$`Q(x)+J`$ thus meets $`D`$ in either zero or $`t/2`$ elements,
each with two preimages.

## A finite construction with a bound on every parent

Choose integers $`m\ge1`$, $`d\ge0`$ and $`1\le h\le r`$. On any
finite vertex set of size at least $`r+1`$, give each vertex a uniform
independent color from $`[m]`$. For $`|W|\le r+1`$ write $`a_i(W)`$
for its count of color $`i`$, and put

```math
S(W)=\{(i,j):1\le i\le m,\ 1\le j\le a_i(W)\},\qquad
D(W)=|W|-|\{i:a_i(W)>0\}|.
```

The slots in $`S(W)`$ depend on counts alone. In particular
$`W'\subseteq W`$ implies $`S(W')\subseteq S(W)`$.

On the coordinate space with basis all $`m(r+1)`$ possible slots,
choose independent uniform linear maps

```math
M:\mathbb F_q^{m(r+1)}\longrightarrow\mathbb F_q^{r-1},
\qquad L:\mathbb F_q^{m(r+1)}\longrightarrow\mathbb F_q^3,
```

independently of the colors. For a slot set $`S`$ let
$`P(S)=\ker M\cap\mathbb F_q^S`$, embedding coordinate subspaces
by zeros. Select an $`r`$-set $`E`$ with $`S=S(E)`$ if all four
conditions hold.

1. $`D(E)\le d`$.
2. $`P(S)`$ is one-dimensional and its generator $`c`$ has at most
   $`h-1`$ zero coordinates **in** $`S`$.
3. $`Lc\ne0`$ and its projective point belongs to $`C`$.
4. For each color $`i`$, let $`s_i=(i,a_i(E)+1)`$. The map $`L`$ is
   injective on $`P(S\cup\{s_i\})`$ for every $`i`$.

**Claim.** Every $`(r+1)`$-set $`U`$ contains at most

```math
b=th+d+1
```

selected facets. If there is one, say $`E`$, then $`M`$ has rank
$`r-1`$ already on $`S(E)`$. Thus $`P(S(U))`$ has dimension two.
By condition 4 for $`E`$, its image under $`L`$ also has dimension
two, since $`S(U)`$ adds exactly the next slot of one color. The
images of the kernel lines of all selected facets are therefore points
of $`C`$ on a single projective line. Injectivity leaves at most
$`t`$ distinct kernel lines.

For any one such kernel line, its generator has at most $`h`$ zero
coordinates in $`S(U)`$ by condition 2 and the one omitted slot.
Each color whose deletion gives this line must omit a zero coordinate,
namely the last slot of that color in $`U`$. Different colors omit
different slots. Thus at most $`th`$ colors work. Counting all vertices
of those colors adds at most $`D(U)\le D(E)+1\le d+1`$ deletions.
This proves the claim, including parents with repeated colors.

## Probability of selection

For any fixed $`E`$ the selection probability $`p`$ is at least

```math
\begin{aligned}
p\ \ge\ &
\left(1-\frac{\binom r2}{m(d+1)}\right)_+
\left(\prod_{j=2}^r(1-q^{-j})\right)
\Pr\big(\mathrm{Bin}(r,1/q)\le h-1\big)
\\ &{}\cdot \frac{(q-1)((t-1)q+t)}{q^3}
(1-q^{-2})^m .
\end{aligned}
```

Here $`x_+=\max(x,0)`$. The first factor follows by Markov's
inequality because $`D(E)`$ is bounded by the number of pairs of the
same color. Conditional on the colors, the $`r`$ slots are distinct
regardless of repetitions. The second factor is the full row rank
probability of a uniform $`(r-1)\times r`$ matrix. Given full rank,
the kernel line is uniform by change of basis. The zero count of a
generator therefore has the law of the zero count of a uniform vector
conditioned to be nonzero. Dropping that conditioning gives the lower
bound in the third factor, since the zero vector fails the test.

Fix the colors and $`M`$ passing the first two tests. For each next
slot $`s_i`$ choose a vector $`u_i\in P(S\cup\{s_i\})`$ having
coordinate one at $`s_i`$. This is possible by full row rank on $`S`$.
The vectors $`c,u_1,\ldots,u_m`$ are linearly independent by their next-slot
coordinates, hence their images under the random $`L`$ are independent
uniform vectors. The fourth factor counts nonzero representatives of
points in $`C`$. Conditional on any successful $`Lc`$, each $`Lu_i`$
must avoid the span of $`Lc`$, a fraction $`q^{-2}`$ of the space.
This gives the last factor. No independence between different facets
is needed.

## Choosing the parameters

For $`r\le k^2`$, PYZ Theorem 1.2 already gives the stated bound.
Indeed in their estimate $`s=\min(k-2,r-k+2)\le k`$ and
$`\log(er/s)=O(\log k)`$, giving relative error
$`O(\sqrt{(\log k)/k})`$. Now assume $`r>k^2`$ and put
$`v=k^{1/10}`$. Take powers of two with

```math
r/v^3\le q\lt 2r/v^3,\qquad v^6\le t\lt 2v^6.
```

For sufficiently large $`k`$ these satisfy $`2\le t\le q`$. Set

```math
\mu=r/q,\qquad h=\lceil\mu+v^2\rceil,\qquad
m=\lfloor q^2/v\rfloor,\qquad d=\lceil v^8\rceil.
```

Then $`v^3/2\lt\mu\le v^3`$, so $`h=\mu(1+O(1/v))`$ and
$`1\le h\le r`$. In the selection probability the losses satisfy

```math
\begin{aligned}
\frac{\binom r2}{m(d+1)} &= O(v\mu^2/v^8)=O(1/v),
\\ \sum_{j=2}^r q^{-j} &\le \frac{1}{q(q-1)},
\\ \Pr\big(\mathrm{Bin}(r,1/q)\ge h\big)
 &\le \mu/v^4\le 1/v,
\\ m/q^2 &\le 1/v .
\end{aligned}
```

The third line is Chebyshev's inequality. The arc factor is at least
$`(t-1)/q`$. Using $`\prod(1-x_i)\ge1-\sum x_i`$ for
$`0\le x_i\le1`$, we obtain

```math
p\ge (1-O(1/v))\frac{t}{q},\qquad
b=th+d+1=(1+O(1/v))t\mu=\Theta(v^9).
```

Thus one construction achieves $`p\ge(1-O(1/v))b/r`$. Its capacity
$`b`$ need not be tuned to $`k`$. Take the union of
$`a=\lfloor(k-1)/b\rfloor`$ independent copies on the same vertices.
Every parent contains at most $`ab\le k-1`$ edges of the union, and
$`ab\ge k-1-b=(1-O(1/v))k`$.

For a fixed facet the selection probability in the union is
$`1-(1-p)^a`$. We have $`p\le b/(r+1)`$ by averaging over the facets
of a fixed parent. Consequently $`ap\le k/r\le1/k`$, and

```math
1-(1-p)^a\ \ge\ ap-\binom a2p^2
\ \ge\ (1-O(1/v))\frac{k}{r}.
```

Some outcome attains at least the expected density on every given
finite vertex set. Letting the number of vertices tend to infinity
proves the theorem.

## Consequence for prime multiples

Let $`\mathcal P`$ be any set of primes, possibly depending on $`N`$.
Write $`M_{s,\mathcal P}(N)`$ for the greatest $`\sum_{a\in A}1/a`$
over $`A\subseteq\{1,\ldots,N\}`$ such that each integer has at most
$`s`$ representations as $`pa`$, $`p\in\mathcal P`$, $`a\in A`$. Put
$`\lambda=\sum_{p\in\mathcal P,\,p\le N}1/p`$.

**Corollary.** As $`s,\lambda\to\infty`$ with no condition on their
relative growth,

```math
M_{s,\mathcal P}(N)\ \sim\ (\log N)\min(1,s/\lambda).
```

For all primes one may replace $`\lambda`$ by $`\log\log N`$. This
concerns the growing-cap regime of [Erdős problem 538](https://www.erdosproblems.com/538).
[Adam Henriksson, *Reciprocal mass with bounded prime multiplicities*, v1.1, Theorem 2 and §7](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-538/Erdos-538-reciprocal-mass.pdf)
gives a general equivalent via finite combinatorial coefficients and
obtains this simpler formula for $`s/\log\lambda\to\infty`$. One can
insert our theorem into his Poisson average. We give a direct deduction
using his prime-occurrence encoding so that the only number theoretic
inputs needed here are classical Mertens estimates.

For the upper bound write $`H_x=\sum_{1\le n\le x}1/n`$ and
$`Y=N^{1/\sqrt{\lambda}}`$. The sum of reciprocals of **all** primes
in $`(Y,N]`$ is $`O(\log\lambda)`$ by Mertens' theorem. Counting
products with $`p\le Y`$ gives

```math
\left(\sum_{a\in A}1/a\right)
\left(\sum_{\substack{p\in\mathcal P\\ p\le Y}}1/p\right)
\le s H_{NY}.
```

The second factor is $`(1-o(1))\lambda`$ and
$`H_{NY}\sim\log N`$. Combine this with the bound $`H_N`$.

For the lower bound choose $`n\le N`$ with probability $`1/(nH_N)`$.
Let $`X=\sum_{p\in\mathcal P}v_p(n)`$. Then

```math
\mathbb E X=\lambda+O(1),\qquad
\mathbb E(X-\lambda)^2=O(\lambda).
```

Indeed $`\Pr(d\mid n)=H_{N/d}/(dH_N)\le1/d`$. Summing over prime
powers bounds the mean from above by $`\lambda+O(1)`$. The terms
for primes alone give the matching lower estimate, since
$`H_{N/p}\ge\log(N/p)`$ for $`p\le N`$ and
$`\sum_{p\le N}(\log p)/p=O(\log N)`$. In $`\mathbb E X^2`$, pairs
of powers of distinct primes contribute at most $`(\lambda+O(1))^2`$
by the divisibility bound on their product. Pairs from the same prime
contribute at most

```math
\sum_{\substack{p\in\mathcal P\\p\le N}}\sum_{j\ge1}(2j-1)p^{-j}
=\lambda+O(1),
```

since there are $`2j-1`$ ordered pairs of positive exponents with
maximum $`j`$, and the terms for $`j\ge2`$ are summable even over
all primes. This proves the moment estimates.

Encode $`n`$ by the slots $`(p,i)`$ for $`p\in\mathcal P`$ and
$`1\le i\le v_p(n)`$. Use a finite ground set containing one extra
slot beyond the maximum exponent for each allowed prime up to $`N`$.
For every $`j\lt s`$ keep all $`j`$-sets. For each possible $`j\ge s`$
take a maximum family with at most $`s`$ members per $`(j+1)`$-set,
randomly permuting the ground set. Include an integer precisely when
its slot set is kept.

If a product has a representation with $`p>N`$, no other representation
is possible since $`p`$ would divide another factor $`a\le N`$.
Otherwise all representations arise by deleting distinct last slots
from a single parent, so there are at most $`s`$. Each $`j`$-set with
$`j\ge s`$ is kept with probability at least $`\pi(H_{s+1}^j)`$ by
monotonicity in the ground-set size. By the moment bound,
$`X\le\lambda+\lambda^{2/3}`$ with probability $`1-o(1)`$. Throughout
this range the probability of keeping a given slot set is at least

```math
(1-O(s^{-1/10}))\min\!\left(1,\frac{s}{\lambda+\lambda^{2/3}}\right)
```

by the theorem, including sizes below $`s`$ by the complete-family
rule. Multiplying by $`H_N`$ and taking expectations gives the
claimed lower bound. No leading constant for fixed $`s`$ follows.
