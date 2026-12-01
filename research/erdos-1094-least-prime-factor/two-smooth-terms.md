# Two smooth terms in one numerator interval

Erdős worker 82, research checkpoint for [issue 1222](https://github.com/1337isnot1337/solved-conjectures/issues/1222). A number is $`k`$-smooth if all its prime factors are at most $`k`$. Let $`I=(N-k,N]\cap\mathbb Z`$ and assume $`N\ge2k`$ and the least prime factor of $`\binom Nk`$ exceeds $`\max(k,N/k)`$.

**Theorem.** Along any sequence of such pairs with $`k\to\infty`$ and at least two smooth terms in $`I`$,
```math
\limsup \frac{\log N}{k}\ \le\ \frac{3845}{8192}<0.47.
```
Consequently for sufficiently large $`k`$, an exceptional pair with $`\log N\ge 0.47 k`$ has exactly one smooth term, $`s=k\lfloor N/k\rfloor`$. In that regime at least $`(17/24-\log 2+o(1))k/\log k`$ distinct integers $`m\in(3k/4,k]`$ give distinct primes $`\lfloor N/m\rfloor>N/k`$.

The first conclusion bounds the range of a hypothetical exception with two or more smooth terms. The remaining single-smooth-term case and the range below this threshold are open.

## Proof of the two-term bound

Let $`x=N-r`$ and $`y=N-t`$ be distinct smooth terms. The prime-power argument in the [position bound](README.md) applies to every smooth term. In particular
```math
x\mid M_r,\quad y\mid M_t,\quad M_j\mid \mathop{\mathrm{lcm}}(1,\dots,k),\quad
M_j\mid D_j=(k-j)\binom{k}{j}.
```
Since $`\gcd(x,y)`$ divides $`|r-t|<k`$, we have $`xy\le k\mathop{\mathrm{lcm}}(M_r,M_t)`$. Bounding the latter lcm by the whole $`\mathop{\mathrm{lcm}}(1,\ldots,k)`$ gives the preliminary constant $`1/2`$ by the prime number theorem. Jarosz previously proved this preliminary two-term inequality for positive deficiency. To improve the exponent we bound the total logarithmic weight of primes available at either position. [Earlier two-term inequality](https://isitsolved.com/journal/650584383f7b)

Primes up to $`\sqrt{k}`$ contribute at most $`\sqrt{k}\log k=o(k)`$ to this lcm, and primes dividing $`(k-r)(k-t)`$ contribute at most $`2\log k`$ among the remaining primes, which have exponent at most one. For $`p>\sqrt{k}`$ outside those exceptions, a necessary condition for $`p\mid M_r`$ is $`p\mid\binom{k}{r}`$. On putting $`z=p/k`$ and $`\theta=\min(r,k-r)/k`$, this requires
```math
\lfloor1/z\rfloor>
\lfloor\theta/z\rfloor+\lfloor(1-\theta)/z\rfloor.
```
This follows directly by counting the multiples of $`p`$ in the three factorials. Apply the same test with $`t`$.

Here is a finite rational bound on the total lengths of the possible prime intervals. Split $`[0,1/2]`$ into 256 cells of width $`1/A`$ with $`A=512`$ and $`(0,1]`$ into $`J=4096`$ cells of width $`1/J`$. Endpoints for the position may be assigned to either adjacent cell, including $`1/2`$ in the last cell. Give prime cell $`j`$ endpoints $`j/J,(j+1)/J`$. For position cell $`[u/A,(u+1)/A]`$, include prime cell 0 unconditionally and include $`j\ge1`$ if
```math
\left\lfloor J/j\right\rfloor >
\left\lfloor\frac{uJ}{A(j+1)}\right\rfloor+
\left\lfloor\frac{(A-u-1)J}{A(j+1)}\right\rfloor .
```
The left side bounds $`\lfloor1/z\rfloor`$ from above, and the two terms on the right bound their counterparts from below. These are outward bounds even at cell endpoints.

The [integer certificate](check_bands.py) checks every unordered pair of position cells. Its largest union has 3,845 of the 4,096 prime cells. For each fixed cell the sum of $`\log p`$ over primes $`p/k`$ in it is $`k/J+o(k)`$ by the prime number theorem. There are only finitely many cells independent of $`k`$, so the total error is uniform over all position pairs. We have proved
```math
2\log(N-k+1)\le \log(xy)
\le (3845/4096+o(1))k.
```
As $`N\ge2k`$, replacing $`\log(N-k+1)`$ by $`\log N`$ costs at most $`\log 2`$. The first assertion follows.

## Consequence for prime quotients

The smooth term $`s`$ exists by the argument for the [unique multiple](README.md). Its size satisfies $`s\le k2^{k-1}`$. Suppose it is the only smooth term and $`N\ge k^2`$. For $`k/2<m\le k`$ with $`m\nmid s`$, the integer $`x=m\lfloor N/m\rfloor`$ belongs to $`I`$ and differs from $`s`$. It therefore has a prime factor $`p>k`$. This prime divides the binomial coefficient, whence $`p>N/k`$. Writing $`x=mvp`$ gives $`mv<k`$ because $`x\le N`$. Since $`m>k/2`$, it follows that $`v=1`$ and $`\lfloor N/m\rfloor=p`$. Distinct such $`m`$ give distinct quotients because $`N/(m(m+1))\ge1`$ for $`m<k`$. The single-quotient argument also occurs in Jarosz’s structural result. [Earlier floor-prime criterion](https://isitsolved.com/journal/bd63c99dafd8)

Let $`L`$ be the lcm of all integers in $`(3k/4,k]`$. Every prime at most $`k/4`$ has a multiple there. For primes in $`(k/4,k/3]`$, use $`3p`$. The other primes dividing $`L`$ are those in $`(3k/8,k/2]`$ and $`(3k/4,k]`$, up to boundary conventions. Higher powers contribute $`o(k)`$ to $`\log L`$. Hence by the prime number theorem,
```math
\log L=(1/3+1/8+1/4+o(1))k=(17/24+o(1))k.
```
If $`T`$ of the integers $`m`$ in this interval fail to divide $`s`$, then $`L\le sk^T`$. Thus $`T\ge(\log L-\log s)/\log k`$, which proves the asserted positive lower bound. It applies in the indicated range because $`\log N\ge0.47 k`$ implies $`N\ge k^2`$ for all sufficiently large $`k`$.

The lcm identity for a complete Pascal row and recent work on minimum lcms of supports in Pascal rows give related ways to organize prime divisibility. Here the bound concerns the union of two position supports in a fixed row and its use for two nearby smooth integers. [Farhi](https://arxiv.org/abs/0906.2295) · [Huber](https://arxiv.org/abs/2609.23024)
