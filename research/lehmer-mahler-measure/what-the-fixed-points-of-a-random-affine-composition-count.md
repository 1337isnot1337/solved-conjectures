# What the fixed points of a random affine composition count

Let $`p`$ be prime, $`y\in\mathbb F_p^\times`$, and $`y^n\ne1`$. At each stage $`j=0,\ldots,n-1`$ choose a fresh random function $`F_j(v)=yv+B_{j,v}`$, with all the bits independent and fair. Let $`X`$ be the number of fixed points of $`F_{n-1}\circ\cdots\circ F_0`$. Equivalently, give each vertex of the graph on $`\mathbb F_p\times\mathbb Z/n`$ one of its two arrows to the next layer, and count cycles making exactly one turn. Each such cycle crosses layer zero once.

Write $`\mu_n`$ for the law of the ordinary sum of the powers $`1,y,\ldots,y^{n-1}`$ with fair binary coefficients. Put $`c_n=\sum_v\mu_n(v)^2`$, $`L_n=\max_v\mu_n(v)`$, and $`D=1-\mathop{\mathrm{Var}}(X)`$. For every such $`p,y,n`$ one has
```math
 \mathbb E X=1,\qquad c_n\le D\le n c_n.  \tag{1}
```
Uniformly, with absolute error constants,
```math
 e^{-1}-\Pr(X=0)=\frac{D}{2e}+O(D nL_n),\qquad
 d_{\rm TV}(X,\mathop{\mathrm{Poi}}(1))=\frac{3D}{4e}+O(D nL_n).  \tag{2}
```
Total variation is one half the sum of the absolute mass differences. At $`n=\lfloor\log_2 p\rfloor`$ and every order $`q>p^{1/3}`$, the relative errors tend to zero. Indeed a dissociated set of $`b_n`$ positions gives $`L_n\le 2^{-b_n}`$ by conditioning on the other positions, and $`b_n\gg n(\ln\ln n/\ln n)^3`$ uniformly. In particular the logarithm of the reciprocal of the derangement probability deficit differs from $`-\ln c_n`$ by at most $`\ln n+O(1)`$. All vertices participate, and the observable records just whether the map fixes a point. [Independent-position bound, proof of (1)](how-the-shortest-relation-controls-binary-collisions-and-closed-walk-meetings.md#lifting-just-the-shortest-relation)

At these widths Lehmer's conjecture is equivalent to a uniform upper bound $`e^{-1}-\Pr(X=0)\le p^{-\delta}`$ with some fixed $`\delta>0`$, on a density-one set of primes, for every eligible multiplier. One may reduce the exponent to absorb a power of $`n`$. To see the support-to-collision direction, the lexicographically first representatives of the different endpoints have VC dimension at most $`b_n`$. Indeed, if a shattered set admitted two different partial bit patterns with equal sums, the lexicographically later one could never occur on those sites in a first representative. Sauer–Shelah now shows that exponentially many representatives force $`b_n\gg n`$ with a constant depending on their growth rate. Conversely $`|\mathop{\mathrm{supp}}\mu_n|\ge1/c_n`$. The unconditional stretched exponential from independent positions allows a sublinear exponent in $`n`$. [Prime and order quantifiers](how-the-shortest-relation-controls-binary-collisions-and-closed-walk-meetings.md)

## Count meetings at equal stages

A tape of $`n`$ bits has exactly one closed initial vertex. Its law is the push-forward $`\nu`$ of $`\mu_n`$ by division by $`1-y^n`$. A cyclic rotation gives the same marginal at each stage. Each tape occurs in the sampled composition with probability $`2^{-n}`$, since it specifies one bit in each layer. Distinct realized tapes have different vertices at every common stage. If two met, the deterministic future together with periodicity would make their entire trajectories coincide. Conversely any ordered family of $`k`$ tapes which avoid each other at every equal stage prescribes $`kn`$ distinct fair bits.

Consequently $`\mathbb E[(X)_k]=1-D_k`$, where $`(X)_k`$ is the falling factorial and $`D_k`$ is the probability of a meeting between some pair of $`k`$ independent uniform closed tapes. Here $`D_0=D_1=0`$, $`\mathbb E X=1`$, and $`D_2=1-\mathbb E[(X)_2]=1-\mathop{\mathrm{Var}}(X)`$. Two tapes meet at a specified stage with probability $`\|\nu\|_2^2=c_n`$. Testing one stage and taking the union over all stages proves (1). There is also an exact spectral expression. Let $`Q`$ be the transition matrix of the difference walk with digit $`B-B'`$ for independent fair bits, killed at zero. The trace $`\mathop{\mathrm{tr}}Q^n`$ counts pairs of tapes whose unique closed difference trajectory avoids zero throughout. Hence $`D=1-\mathop{\mathrm{tr}}Q^n`$. [Counting all equal-stage meetings](how-the-shortest-relation-controls-binary-collisions-and-closed-walk-meetings.md#counting-every-possible-set-of-meetings)

For the full difference transition matrix $`T`$ one has $`T^j(0,0)=c_j`$, with $`c_0=1`$. The resolvent cofactor identity gives a positive interpretation of a logarithmic coefficient,
```math
 D=n[z^n]\log\!\left(\sum_{j\ge0}c_j z^j\right).
```
Indeed the series in parentheses is $`\det(I-zQ)/\det(I-zT)`$ near zero, and $`\mathop{\mathrm{tr}}T^n=1`$ at the stipulated width. If $`V`$ counts the equal stages of two independent closed tapes, then $`\mathbb EV=nc_n`$ and $`\mathbb EV^2=nc_n+n\sum_{a=1}^{n-1}c_a c_{n-a}`$. A meeting at two specified stages requires zero difference displacements on both intervening complementary blocks. The bits of the two blocks are independent, and the unique closed difference root then starts at zero at the specified cut. Cauchy–Schwarz gives the additional lower bound
```math
 D\ge\frac{n c_n^2}{c_n+\sum_{a=1}^{n-1}c_a c_{n-a}} .
```

## The first correction to the Poisson law

Conditional on any one tape, the probability that a fresh tape meets it is at most $`nL_n`$. Write $`A_{ij}`$ for a meeting between independent tapes $`i,j`$. Two events with a common index have joint probability at most $`D nL_n`$, by conditioning on the common tape. Two disjoint pairs of indices give $`D^2\le D nL_n`$. The first two Bonferroni bounds therefore give, for every $`k`$,
```math
 \left|D_k-\binom{k}{2}D\right|\le k^4 D nL_n.
```
Expanding $`\mathbb E z^X`$ about $`z=1`$ in factorial moments and collecting the pair term gives
```math
 \Pr(X=s)=\frac{e^{-1}}{s!}
   \left(1-\frac D2(s^2-3s+1)\right)+r_s,\qquad
 \sum_{s\ge0}|r_s|\le C D nL_n.  \tag{3}
```
Indeed the sum of the absolute coefficients of $`(z-1)^k`$ is $`2^k`$ and $`\sum_k 2^k k^4/k!`$ is finite, so the error estimate holds for the entire distribution. The pair term in the generating function is $`-D(z-1)^2 e^{z-1}/2`$. Its polynomial factor in (3) is negative just at $`s=1,2`$ and has mean zero under $`\mathop{\mathrm{Poi}}(1)`$. Its absolute mean is $`3/e`$. This gives both constants in (2).

## A positive finite bound for the derangement probability

At every admissible prime and width one has
```math
 e^{-1}(1-e^{-1/2})D\le e^{-1}-\Pr(X=0)\le (\cosh 1)D/2.  \tag{4}
```
Label the tapes by $`i`$, with common occurrence probability $`w_i=2^{-n}`$. Join two different labels when they meet at an equal stage. For a label set $`A`$, write $`X_A`$ for the number realized, $`Z_A(t)=\mathbb E(1-t)^{X_A}`$, and $`N[i]`$ for the closed neighborhood of $`i`$. For $`0\le t<1`$, $`Z_A>0`$. Expanding in jointly realizable families gives
```math
 Z_A=Z_{A\setminus\{i\}}-tw_i Z_{A\setminus N[i]}.
```
Deleting labels increases $`Z_A`$, so adding a label $`j`$ reduces $`Z`$ by a factor at most $`1-tw_j`$. On adding the labels in any fixed order, the ratio $`Z_{A\setminus N[i]}/Z_{A\setminus\{i\}}`$ is therefore at least $`1+t\sum_{j<i,\,j\sim i}w_j`$. Apply $`\ln(1-u)\le-u-u^2/2`$ to the recursion and sum. Since $`D=\sum_i w_i^2+2\sum_{j<i,\,j\sim i}w_iw_j`$ and $`\sum_i w_i=1`$, this gives $`Z_{\rm all}(t)\le e^{-t-t^2D/2}`$. Let $`t`$ increase to one and use concavity of $`1-e^{-D/2}`$ on $`[0,1]`$ for the lower bound in (4). For the upper bound expand $`e^{-1}-Z_{\rm all}(1)=\sum_{k\ge2}(-1)^k D_k/k!`$. Keep the even terms and use $`D_k\le\binom{k}{2}D`$.

If the binary sums are injective at width $`n`$, all the distinct tape trajectories are disjoint at equal stages, since rotations preserve injectivity. Their occurrence indicators are then independent and $`X`$ has the exact binomial law $`\mathop{\mathrm{Bin}}(2^n,2^{-n})`$. This realizes the lower endpoint $`D=c_n=2^{-n}`$ of (1), for example at $`y=2`$ and $`n=\lfloor\log_2p\rfloor`$ for odd primes. The small departure from the Poisson law can thus persist even with complete decoding.

Exact enumeration compared all 40,031,464 stage-map sequences in 39 small prime, multiplier and width configurations through $`p=11`$ and $`n=4`$ with an independent count of compatible sets of tapes. All 395 tested factorial moments agreed, including the variance in (1).
