# A short-interval bound for the first two possible lengths in Erdős 295

[Problem and height bounds](README.md) · [Sources and scope](short-intervals-audit.md) · [Finite checks](check_short_intervals.py)

Write $`s(B)=\sum_{b\in B}1/b`$ for a finite set of positive integers. Let $`k(N)`$ be the minimum size of such a set in $`[N,\infty)`$ with sum one. Write $`h(N)`$ for the least $`h`$ such that

```math
 \sum_{n=N}^{N+h-1}\frac1n\ge1 .
```

Thus $`h(N)\le k(N)`$ and $`h(N)=(e-1)N+O(1)`$ by integral comparison. Put

```math
 \theta_0=\frac{4-\sqrt7}{3}=0.451416\ldots .
```

**Theorem 1.** For each $`\theta>\theta_0`$,

```math
 \#\{N\le X:k(N)\le h(N)+1\}\ll_\theta X^\theta .
```

There is no restriction on the largest denominator. In particular this gives the same estimate for $`k(N)-(e-1)N\le C`$ at each fixed $`C\lt(5-e)/2`$. Indeed

```math
 h(N)\ \ge\ (e-1)(N-1/2)
```

by integrating the convex function $`1/t`$ on the unit intervals centered at the denominators. Hence in that range $`k(N)-h(N)\lt 2`$.

Here is the main estimate. For a rational number $`u`$ let $`H(u)`$ denote the logarithm of its positive reduced denominator, including $`H(0)=0`$. For $`0\le d\le X`$, write $`F(d)=d\log(eX/d)`$, with $`F(0)=0`$. Fix $`A>0`$. For $`X\le N\lt2X`$ consider **any** representing set $`D`$ of length at most $`(e-1)N+A\log X`$. Call $`B=D\cap[N,N^2]`$ its core. Its remaining terms form the tail.

**Theorem 2 (separation of the edited cores).** For $`\theta_0\lt\theta\lt1/2`$ there are constants $`c,\delta>0`$ such that for any two such sets, at starts $`N,N'=N+d`$ in this range, with cores $`B,B'`$,

```math
 H(s(B)-s(B'))\ge c F(d)
 \qquad (X^\theta\le d\le\delta X)
 \tag{1}
```

for all sufficiently large $`X`$. The sets may have different sizes. Equivalently, the same lower bound holds for the difference of their tail sums.

Theorem 2 controls the denominator **after** omissions and insertions. It uses large prime factors of a short product at the lower end. At the upper end the edits are numerous but most of them lie in a band narrower than those primes.

A second application concerns a wider range of lengths.

**Theorem 3 (an intermediate denominator).** For $`\theta_0\lt\theta\lt\tau\lt1/2`$ there are $`a>0`$ and $`K>0`$, depending on $`\theta,\tau,A`$, with the following property. Outside $`O_{\theta,\tau,A}(X^\tau)`$ starts in $`[X,2X)`$, **every** representing set as above either has more than $`a\log X`$ terms above $`N^2`$, or contains a denominator $`y`$ with

```math
 X^\theta\le \log y\le K\sqrt X(\log X)^{3/2}.
 \tag{2}
```

In particular (2) is forced outside this exceptional set for lengths at most $`(e-1)N+b\log X`$ if $`b>0`$ is sufficiently small. For bounded excess one can have several tail terms. Theorem 3 still allows an intermediate term alongside a much larger one. The results leave the unrestricted divergence question open.

## 1. A large prime factor in a positive proportion of a short interval

We give the sieve estimate with the parameters needed here. Fix $`\theta_0\lt\theta\lt1/2`$ and put $`L=\lfloor X^\theta\rfloor`$. For some $`\beta>1-\theta`$, uniformly in integers $`x\asymp X`$,

```math
 \#\{x\lt n\le x+L:\text{ some prime }p>X^\beta\text{ divides }n\}
 \gg_\theta L .
 \tag{3}
```

The implied constant can also depend on the fixed comparison bounds for $`x/X`$. We shall use $`\rho,\beta`$ satisfying

```math
 0\lt\rho\lt (3\theta-1)/2,\qquad
 \beta>1-\theta,\qquad
 (3\beta-1)/2\lt\theta,\qquad
 \theta+\frac{\beta^2-\theta^2}{\rho}\lt1 .
 \tag{4}
```

At $`\rho=(3\theta-1)/2`$ and $`\beta=1-\theta`$, the last inequality reduces to $`3\theta^2-8\theta+3\lt0`$. The preceding inequality holds since $`\theta>2/5`$. Choose the parameters just inside these bounds.

### 1.1. Counting divisors in residue class zero

Put $`V=X^\beta`$, $`R=X^\rho`$ and $`\nu(m)=\#\{x\lt n\le x+L:m\mid n\}`$. Uniformly in $`L\le U\le V`$ and integers $`1\le r\le R`$,

```math
 \sum_{\substack{U\lt m\le V\\r\mid m}}\nu(m)
 =\frac Lr\log(V/U)+E_r(U),
 \qquad
 |E_r(U)|\ll
 1+(\log X)\left((X/r)^{1/3}+\frac{V^{3/2}}{r\sqrt X}\right).
 \tag{5}
```

To see this, subtract the floors of $`(x+L)/m`$ and $`x/m`$. The linear terms contribute $`(L/r)\log(V/U)+O(L/U)`$. For the sawtooth terms write $`m=rj`$ and split into dyadic pieces $`J\le j\le2J`$, allowing truncated pieces. Put $`T=x/r`$ or $`(x+L)/r`$. For $`J\le T^{1/3}`$ use the trivial bound. Otherwise put $`H_0=\lfloor J/T^{1/3}\rfloor`$. The [van der Corput second derivative bound](https://arxiv.org/pdf/2006.13930#page=27), with second derivative comparable to $`hT/J^3`$, gives

```math
 \left|\sum_j e^{2\pi i hT/j}\right|
 \ll (hT/J)^{1/2}+J^{3/2}(hT)^{-1/2}.
```

By the [Erdős–Turán inequality](https://arxiv.org/pdf/2006.13930#page=26) (Lemma 5.3 in dimension one), the sum of $`\{T/j\}-1/2`$ on the piece is bounded in absolute value by a constant times

```math
 \frac J{H_0}+\sum_{h=1}^{H_0}\frac1h
 \left|\sum_j e^{2\pi i hT/j}\right|
 \ll T^{1/3}+J^{3/2}T^{-1/2}.
```

Indeed the sawtooth sum is the integral of an interval counting discrepancy, up to sign. Since $`J\le V/r`$, summing the pieces proves (5).

### 1.2. The prime contribution

We include the short Selberg upper-bound argument to keep track of the leading constant. Write $`z=\sqrt R`$, $`G=\sum_{u\le z}\mu^2(u)/\varphi(u)`$. Then $`G\ge\sum_{n\le z}1/n\ge\log z`$, by grouping reciprocals by their squarefree kernel (the product of all distinct prime factors). For squarefree $`u`$ the sum over positive integers with that kernel is $`1/\varphi(u)`$.

Choose weights on squarefree $`d\le z`$ by

```math
 \frac{\lambda_d}{d}
  =\sum_{\substack{u\le z\\d\mid u}}
    \mu(u/d)\frac{\mu(u)}{\varphi(u)G}.
```

Thus $`\lambda_1=1`$ and $`|\lambda_d|\le1`$. For the latter, the absolute value is $`d/(\varphi(d)G)`$ times the sum defining $`G`$ restricted to $`u\le z/d`$ coprime to $`d`$. All products of these indices with divisors of $`d`$ enter $`G`$, and $`\sum_{a\mid d}1/\varphi(a)=d/\varphi(d)`$. Inversion and the identity $`\sum_{u\mid n}\varphi(u)=n`$ give

```math
 \sum_{d,f}\frac{\lambda_d\lambda_f}{[d,f]}
 =\sum_{u\le z}\varphi(u)
  \left(\sum_{d:\,u\mid d}\lambda_d/d\right)^2
 =1/G ,
```

where $`[d,f]`$ is the lcm. Each prime $`p>U`$ exceeds $`z`$, so the square of $`\sum_{d\mid m}\lambda_d`$ majorizes the prime indicator here. Apply (5) after expanding. Each lcm $`r`$ occurs at most $`\tau(r)^2=X^{o(1)}`$ times by the elementary divisor bound. Uniformly in $`U`$, for some $`\xi>0`$,

```math
 \sum_{U\lt p\le V}\nu(p)
 \le \frac L{\log z}\log(V/U)+O(X^{\theta-\xi}).
 \tag{6}
```

In fact the error is at most $`X^{o(1)}(R+X^{1/3}R^{2/3}+V^{3/2}X^{-1/2})`$, and (4) makes all three exponents strictly smaller than $`\theta`$.

Weight (6) at $`U=L`$ by $`\log L`$, then add its integral against $`dU/U`$ from $`L`$ to $`V`$. This gives

```math
 \sum_{L\lt p\le V}\nu(p)\log p
 \le \frac{L}{2\log z}\left((\log V)^2-(\log L)^2\right)
       +o(L\log X)
 =\left(\frac{\beta^2-\theta^2}{\rho}+o(1)\right)L\log X .
```

The product of all integers in the interval has logarithm $`L\log X+O(L)`$. Prime powers with base $`p\le L`$ contribute at most $`\log(L!)+O(\pi(L)\log X)=L\log L+O_\theta(L)`$ as an upper bound, since each power divides at most one more term than in $`[1,L]`$. Higher powers with $`p>L`$ contribute $`o(L\log X)`$. Indeed write a multiple of $`p^2`$ as $`b p^2`$ with $`b\ll X/L^2`$. For each $`b`$ at most one such $`p`$ is possible by spacing, and $`X/L^2=o(L)`$. By (4) a positive proportion of the logarithm remains for primes greater than $`V`$. Each affected integer accounts for $`O(\log X)`$. This proves (3).

## 2. Where edits can occur

All bounds from here on are uniform for the sets in Theorem 2, with constants allowed to depend on $`A,\theta`$. Set $`k=|D|`$, $`M=N+k-1=eN+O_A(\log X)`$ and $`J=[N,M]\cap\mathbb Z`$. The exact reciprocal loss is

```math
 0\le s(J)-1
 =\sum_{b\in J\setminus D}\left(\frac1b-\frac1M\right)
   +\sum_{b\in D\setminus J}\left(\frac1M-\frac1b\right)
 \ll_A \frac{\log X}{X}.
 \tag{7}
```

For the upper bound use $`s(J)=\log(1+k/N)+O(1/N)`$. All terms on the right are nonnegative. If there are $`t`$ omissions, their distances from $`M`$ sum to at least $`t(t-1)/2`$. Thus $`t\ll_A\sqrt{X\log X}`$, and there are equally many insertions. For any $`1\le W=o(X)`$, each edit outside $`[M-W,M+W]`$ costs at least a constant times $`W/X^2`$. We have

```math
 \#\{\text{edits outside the band}\}\ll_A X\log X/W .
 \tag{8}
```

In particular $`|B\triangle J|\le 2t`$. Each tail term costs $`\gg1/X`$ so there are $`O_A(\log X)`$ of them. With the sharper length hypothesis $`k\le(e-1)N+T`$, $`T\ge0`$, (7) is $`O((T+1)/X)`$ and the tail count is $`O(T+1)`$ with an absolute constant for $`T\le A\log X`$ and large $`X`$.

We use two more bounds. First, for an absolute $`\gamma>0`$ and large $`X`$,

```math
 H(s(B))=H(1-s(B))\ge\gamma X .
 \tag{9}
```

Indeed, take primes in $`[1.6N,1.8N]`$. Each occurs just once in $`J`$. At most $`2t`$ of them occur among the edits inside $`[N,N^2]`$, since no two such primes can divide one integer there. Every other prime in the interval survives in the reduced denominator by reduction modulo that prime. The prime number theorem gives (9). In particular the tail is nonempty, and the sum of its logarithms is at least $`\gamma X`$.

Second, with $`H_*=\sqrt X(\log X)^{3/2}`$,

```math
 H(s(B)-s(B'))\le C_0(F(d)+H_*).
 \tag{10}
```

All edited entries of the two cores have product with logarithm $`O_A(H_*)`$. The uncancelled intervals of $`J,J'`$ have lengths $`O_A(d+\log X)`$ and lie below $`7X`$. For an interval of $`m`$ consecutive integers ending at $`b`$, its lcm divides

```math
 \binom b m\mathop{\mathrm{lcm}}(1,\ldots,m).
```

Indeed, for each prime the factorial denominator subtracts the sum of the counts $`\lfloor m/p^j\rfloor`$ while the numerator contains at least those counts. All powers above $`m`$ dividing the term of largest valuation contribute extra. The logarithm of the lcm is therefore $`O(m\log(7eX/m))`$ by the binomial estimate and Chebyshev's bound. Applying this to both differences proves (10), also when the intervals are disjoint.

## 3. Proof of Theorem 2

First suppose $`X^\theta\le d\le X^\sigma`$ with $`1/2\lt\sigma\lt\beta`$. Choose

```math
 \max(1-\theta,\sigma)\lt\omega\lt\beta,\qquad W=X^\omega .
```

The two comparison intervals overlap. Their lower difference is $`[N,N')`$ and their upper difference lies between $`M`$ and $`M'=M+ed+O_A(\log X)`$. The upper difference and both edit bands lie together in a single interval of length $`O(W)`$, disjoint from the lower difference.

Take disjoint full blocks of length $`L`$ inside $`[N,N')`$. They cover at least half of that interval. By (3) at least a constant times $`d`$ lower integers have a prime divisor $`p>X^\beta`$. These primes are distinct since $`d\lt X^\beta`$. Remove primes dividing any edit of either core outside its band. By (8) there are only $`O_A(X^{1-\omega}\log X)=o(d)`$ of them, since each edited denominator is at most $`4X^2`$ and hence contributes a bounded number of such primes.

For each remaining prime, the signed sum $`s(B)-s(B')`$ contains one lower multiple $`pu`$ with coefficient $`+1`$. There is at most one other uncancelled multiple $`pv`$, since the upper interval has length less than $`p`$. It may have **either** sign. In that case $`u\ne v`$ and $`u+v\ll X/p\lt p`$ for large $`X`$, since $`\beta>1/2`$. After multiplication by $`p`$ the residue is $`1/u`$ or $`1/u\pm1/v`$, nonzero modulo $`p`$. This accounts for $`\gg d\log X`$ in the logarithmic denominator, as required.

For $`X^\sigma\lt d\le\delta X`$ we spell out the longer-interval argument of [Branch](https://github.com/oakplank/mathematics/blob/2ac71b59ffddd11fa4a8f5f0aeefa2cf9b39be32/erdos/295/typical-excess.md). Choose $`\delta`$ small. The two intervals overlap and the upper difference has length less than $`4d`$. Let $`P`$ be the product of the primes greater than $`4d`$ dividing an integer of $`[N,N')`$. Then

```math
 \log P\ge \log\binom{N+d-1}{d}-O(\pi(4d)\log X)
       \ge d\log(X/d)-O_\sigma(d).
```

For the first inequality, each prime contributes at most $`\log(2X)`$ to the binomial logarithm by the factorial valuation formula. The larger primes occur to exponent one since $`(4d)^2>2X`$. Decreasing $`\delta`$ makes this lower bound at least a positive constant times $`F(d)`$. Delete **all** primes in the edits of the two cores, costing $`O_A(H_*)=o(d)`$ in the logarithm. Each remaining prime has just one multiple in the lower difference and at most one in the upper difference. As above its residue cannot cancel, since $`X/p^2=o(1)`$. This proves (1).

## 4. The first two lengths

Take $`k\le h(N)+1`$. We work on $`[X,2X)`$ and use $`\theta_0\lt\theta\lt1/2`$. By (9) there is at least one tail term.

If there are at least two terms above $`N^2`$, remove two of them. At most $`h(N)-1`$ terms remain. Thus, writing $`M_h=N+h(N)-1`$,

```math
 1-2/N^2\le\sum_{n=N}^{M_h-1}\frac1n\lt1 .
```

The midpoint integral estimate gives the sum as $`\log((2M_h-1)/(2N-1))+O(X^{-2})`$, since the error per term is $`O(X^{-3})`$. Consequently

```math
 |2M_h-1-e(2N-1)|\ll1/X .
```

Two distinct such starts a distance $`d`$ apart give $`\|de\|\ll1/X`$, where the double bars denote distance to the nearest integer. [Euler's continued fraction](https://arxiv.org/abs/math/0601660) for the base of natural logarithms implies $`\|de\|\gg1/(d\log(2d))`$. To recall the details, take successive convergent denominators $`q_j\le d\lt q_{j+1}`$. The best-approximation property gives $`\|de\|\ge\|q_je\|>1/(q_j+q_{j+1})`$. The partial quotients grow at most linearly in the index, and $`j=O(\log(2d))`$ by Fibonacci growth. So these starts have spacing $`\gg X/\log X`$ and number $`O(\log X)`$.

For all other starts in question choose a representing set of the indicated length. Its unique tail denominator $`y`$ satisfies $`\log y\ge\gamma X`$ by (9). Partition $`[X,2X)`$ into a fixed number of intervals of length at most $`\delta'X`$, with $`0\lt\delta'\le\delta`$ small enough that $`C_0 F(\delta'X)\lt\gamma X/3`$. Two starts in one interval satisfy

```math
 |s(B)-s(B')|=|1/y'-1/y|\le2e^{-\gamma X}.
```

But by (10) the logarithmic denominator is less than $`\gamma X/2`$ for large $`X`$. A nonzero rational with that denominator cannot be so small. The core sums agree. By (1) the starts are at distance less than $`X^\theta`$. This bounds the number in the dyadic interval by $`O_\theta(X^\theta)`$. Summing the geometric series proves Theorem 1, with larger exponents following immediately.

## 5. An interval of forced heights

We adapt the grouping argument of [Branch, Sections 3–4](https://github.com/oakplank/mathematics/blob/2ac71b59ffddd11fa4a8f5f0aeefa2cf9b39be32/erdos/295/typical-excess.md). The improvement comes from (1) in the last group. In (10) the edit cost is still of order $`H_*`$. In (1) there is no subtraction for the edits.

Fix $`1\le Q\le\log X`$. Count starts admitting a representation with at most $`Q`$ tail terms and avoiding (2). Pick one such representation per start. We claim the count is bounded by

```math
 C_1^Q \binom{Q+\lceil 2\log X\rceil}{Q}\,X^\theta
 \tag{11}
```

for a sufficiently large constant $`C_1`$ depending only on $`A,\theta`$.

Call a tail term small if $`\log y\lt X^\theta`$. The small terms have total logarithm at most $`QX^\theta=o(H_*)`$. All other tail terms have $`\log y>K H_*`$. There is at least one by (9). For each of these larger terms round $`\min(X,\log y)`$ down to a power of two, and sort the resulting list

```math
 w_1\le\cdots\le w_m,\qquad 1\le m\le Q .
```

Fix the rounded list. Set $`S_i=H_*+2\sum_{j\le i}w_j`$, so $`S_0=H_*`$. Then $`S_m\gg X`$ by (9), whether a term was capped at $`X`$ or not. Fix a large constant $`R_0`$ and take $`K>2R_0`$. Start a group at every $`i`$ with $`w_i>R_0 S_{i-1}`$. The first index starts one. Ties cannot be split by a group boundary. No capped entry precedes the start of a group.

Consider a group $`i,\ldots,j`$, put $`h=w_i`$ and $`r=j-i+1`$. The actual logarithms in the group are at least $`h`$, and all earlier large terms have total logarithm at most $`2\sum_{l\lt i}w_l`$. Furthermore

```math
 S_j\le (2+1/R_0)(1+2R_0)^{r-1} h
```

by the failure of the group-start inequality after $`i`$ within the group.

Process groups from the largest down. Assume we have a family of starts in which all higher groups have equal reciprocal sums, with diameter $`D_0`$ satisfying $`F(D_0)\le C_2 S_j`$. At the top there is no equality condition and $`F(D_0)\le X`$, so the assumption holds with $`C_2`$ large.

Partition this interval into pieces of width at most $`w`$, where $`F(w)=h/R_0`$. This is possible since $`F`$ increases from zero to $`X`$, and $`w\le\delta X`$ for large enough $`R_0`$. The number of pieces is at most $`C_3^r`$ for a constant $`C_3`$. Indeed if $`D_0\ge w`$ and $`u=D_0/w`$, then

```math
 \frac{F(D_0)}{F(w)}\ge\frac{u}{1+\log u}\gg\sqrt u ,
```

while the ratio on the left is at most $`C_2 R_0 S_j/h`$.

For two starts in one piece, let $`G,G'`$ denote the denominators in the current group and $`Y,Y'`$ all earlier tail terms, including the small terms. The difference $`s(G)-s(G')`$ has absolute value at most $`2Qe^{-h}`$ and equals

```math
 s(B')-s(B)+s(Y')-s(Y).
```

By (10) its logarithmic denominator is at most

```math
 C_0(h/R_0+H_*)+2QX^\theta+4\sum_{l\lt i}w_l
 \le C_4 h/R_0
```

with $`C_4`$ independent of $`R_0`$, since $`S_{i-1}\lt h/R_0`$. Take $`R_0>2C_4`$. The two group sums must agree.

It follows that the difference of the **core** sums equals $`s(Y')-s(Y)`$. If the distance $`d`$ is at least $`X^\theta`$, (1) now gives

```math
 c F(d)\le 2QX^\theta+4\sum_{l\lt i}w_l .
 \tag{12}
```

For a shorter distance $`F(d)\le F(X^\theta)=o(H_*)`$. Thus in either case $`F(d)\le C_2 S_{i-1}`$ for $`C_2`$ sufficiently large in terms of $`c`$ and (9). This proves the assumption for the next group by taking the two extreme starts in the piece.

When $`i=1`$ the sum in (12) vanishes. The resulting diameter is $`O(X^\theta)`$, since $`Q\le\log X`$ and for every fixed $`C>0`$,

```math
 F(CX^\theta)\sim C(1-\theta)X^\theta\log X .
```

There are at most $`C_3^m`$ final pieces for the fixed list. At most $`\lceil2\log X\rceil`$ powers of two are available, so counting multisets of size at most $`Q`$ and adjusting the constant gives (11).

Take $`Q=\lfloor a\log X\rfloor`$ with $`a`$ small. The factor before $`X^\theta`$ in (11) is at most $`X^{O(a\log(2/a))}`$, less than $`X^{\tau-\theta}`$ for an appropriate $`a`$. This proves Theorem 3. Its final assertion follows from the $`O(T+1)`$ tail count after (8).

## Remaining case

The height comparison uses two starts. At one isolated start it gives no bound on how accurately the edited core can approach one. Also, when there is an intermediate denominator, the exact comparison with an adjacent start can retain its logarithm on the right of (12). This is why the argument does not give a sub-square-root exceptional estimate at every fixed excess, or a pointwise lower bound tending to infinity.
