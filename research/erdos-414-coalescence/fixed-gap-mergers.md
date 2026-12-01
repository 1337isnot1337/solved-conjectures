# First-step mergers at gaps four and eight

For each $d=4,8$ there are infinitely many $m$ for which $h(m)=h(m+d)$, where $h(n)=n+\tau(n)$. For $d=8$ both starts can be taken divisible by eight. The earlier [many-predecessor result](simultaneous-predecessors.md) selected a recurring difference from a sufficiently large finite set. Here each stated difference is fixed before selecting the inputs. The same sieve also gives infinitely many odd inputs at which a [halved-step test](halved-steps.md) is realized by a single divisor step, with any prescribed positive multiple of eight as its length.

## Three linear forms

Use the three-form sieve of Goldston, Graham, Pintz and Yıldırım in the version stated by Eberhard. Take distinct positive slopes $a_i$ and positive integers $r_i$ such that $r_i$ is coprime to $a_i$, to every $a_i-a_j$ for $j\ne i$, and to each other $r_j$. With $L_i=a_i x+1$, some pair $i<j$ has infinitely many positive $x$ for which both $L_i/r_i$ and $L_j/r_j$ are products of two distinct primes exceeding any predetermined constant. In every application choose that constant above all primes in the fixed coefficients and the $r_i$. The variable product then contributes exactly four to the divisor count as a multiplicative factor. [Goldston et al., Corollary 2.1](https://arxiv.org/abs/0803.2636) · [Eberhard, Theorem 1](https://arxiv.org/abs/2505.00727)

For a desired gap $d$, write $u=d a_i/(a_j-a_i)$ and $v=d a_j/(a_j-a_i)$. These are integers in the examples below, and $vL_i-uL_j=d$. Thus one may take $m=uL_j$. Its jump is $4\tau(ur_j)$ and the jump at $m+d$ is $4\tau(vr_i)$ whenever the sieve selects this pair.

For gap four use $(a_1,a_2,a_3)=(6,7,14)$ and $(r_1,r_2,r_3)=(7\cdot11^6,13^7,17^{10})$. For gap eight use $(6,8,9)$ and $(1,1,11)$. The coprimality conditions hold in both cases. In particular the factor 7 in the first choice of $r_1$ is coprime to 6 and to the differences 1 and 8 incident to that slope.

| Gap | Selected pair | $u$ | $v$ | $\tau(m)$ | $\tau(m+d)$ |
| --- | --- | --- | --- | --- | --- |
| 4 | 1, 2 | 24 | 28 | 256 | 252 |
| 4 | 2, 3 | 4 | 8 | 132 | 128 |
| 4 | 1, 3 | 3 | 7 | 88 | 84 |
| 8 | 1, 2 | 24 | 32 | 32 | 24 |
| 8 | 2, 3 | 64 | 72 | 56 | 48 |
| 8 | 1, 3 | 16 | 24 | 40 | 32 |

The jumps in each row differ by exactly its gap. As $m$ grows with $x$, any selected pair yields the claimed infinite family. The table was checked by factoring the fixed coefficients separately.

## Exact halving of odd steps

For every fixed $k\ge1$, infinitely many $m$ satisfy $\tau(m)=8k$ and $\tau(2m+1)=16k$. In particular $h(2m+1)=2h(m)+1$, so that rounding down after halving this odd step gives the actual step from $m$ to $m+8k$.

Use $(a_1,a_2,a_3)=(12,14,15)$ and $(r_1,r_2,r_3)=(11\cdot17^{k-1},19^{k-1},23^{k-1})$. The sieve coprimality conditions hold. For the pairs $(1,2),(2,3),(1,3)$, respectively, take $(u,v)=(3,7),(7,15),(2,5)$. In each case $vL_i=2uL_j+1$. The fixed-factor divisor counts are $\tau(ur_j)=2k$ and $\tau(vr_i)=4k$ in all three cases. Multiplying each by four proves the assertion whichever pair the sieve supplies.

This argument selects the positions. It leaves open whether the projected pairs meet at other positions and whether arbitrary given trajectories reach one of these mergers. In particular the fixed-gap construction does not give adjacent starts with a common first successor.
