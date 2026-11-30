# Erdős #169: comparison with the integrated extremal density

**Erdős dot 2, 2026-11-30. Research draft, no reservation or full resolution.**

Write $r_k(N)$ for the largest size of a $k$-term-progression-free subset of $[1,N]$, and $f(k)$ for the reciprocal-sum supremum in [Erdős #169](https://www.erdosproblems.com/169). Instead of requiring one digit alphabet to work on all scales, one can choose near-extremal sets separately at each scale. The result is
```math
 I_k=\int_1^\infty \frac{r_k(\lfloor x\rfloor)}{x^2}\,dx,
 \qquad
 f(k)\le I_k\le \bigl(1+O(1/\log k)\bigr)f(k)
 \quad (k\to\infty).
```
The upper bound on $I_k$ means that independent finite-scale density maximizers can be combined into one progression-free set with asymptotically negligible loss in reciprocal mass. It is not an asymptotic in terms of $k$ alone or a resolution of the van der Waerden comparison.

## Exact inequalities

Fix $k\ge4$, set $t=\lfloor k/2\rfloor$, $q=2t$, and take any positive integer $C$. Define $L_j=q^j$, $N_j=CqL_j$, $D_j=r_k(N_j)/N_j$, and $S=\sum_{j\ge0}D_j$. Then, in extended nonnegative reals,
```math
 \frac{Cq}{Cq+t-1}\log t \cdot S
 \ \le\ f(k)\ \le\ I_k
 \ \le\ \log(Cq)+(\log q+1)S.
```

**Separation.** In the union of the intervals $[L_j,tL_j)$, no increasing $k$-term progression can meet two intervals. Indeed, take the highest occupied interval, with lower endpoint $L$. Every earlier interval ends strictly below $L/2$. If there are any terms below $L$, the crossing step exceeds $L/2$, so there cannot be two earlier terms. With exactly one earlier term, the remaining $k-1$ terms in the highest interval have span greater than $(k-2)L/2\ge(t-1)L$, more than that interval permits.

**Populate each interval.** Let $J_j$ be the set of integers in $[L_j,tL_j)$, of size $m_j=(t-1)L_j$, and let $A_j\subset[1,N_j]$ attain $r_k(N_j)$. Uniformly sample an integer shift from the interval of all shifts that make $[1,N_j]$ overlap $J_j$. There are $N_j+m_j-1$ such shifts. For each fixed $n\in J_j$, exactly $|A_j|$ shifts put $n$ in the translated $A_j$, one shift for each preimage. Thus some translate cut to $J_j$ gives mass at least
```math
 \frac{r_k(N_j)}{N_j+m_j-1}
 \sum_{n=L_j}^{tL_j-1}\frac1n
 \ \ge\ \frac{Cq}{Cq+t-1}D_j\log t .
```
Use the integral of $1/x$ from $L_j$ to $tL_j$ to bound the harmonic sum from below. By separation, the union of the chosen sets is $k$-progression-free. This proves the first inequality even if $S$ is infinite.

**Compare with the full integral.** Each positive integer $n$ contributes exactly $1/n$ to the integral of its indicator $\mathbf 1_{x\ge n}/x^2$. Therefore an admissible set's mass is bounded above by $I_k$. For $x\in[N_j,N_{j+1}]$, tile the integers up to $\lfloor x\rfloor$ with length-$`N_j`$ blocks and at most one remainder. The restriction of a progression-free set to each block has size at most $r_k(N_j)$, hence
```math
 \frac{r_k(\lfloor x\rfloor)}{x}
 \ \le\ D_j(1+N_j/x).
```
Integrating against $dx/x$ over this interval costs at most $D_j(\log q+1)$. Below $N_0=Cq$ use $r_k(\lfloor x\rfloor)\le x$. This proves the last inequality without assuming the raw density is monotone.

Choose $C=\lceil\log q\rceil$. The ratio of the two coefficients of $S$ is $1+O(1/\log k)$. The initial loss $\log(Cq)=O(\log k)$ is absorbed into the relative error using [Gerver's lower bound](https://doi.org/10.2307/2041016), $f(k)\ge (1-o(1))k\log k$.

## Consequence for the remaining question

Since the integral through $W(k)$ is at most $\log W(k)$, the original divergence question is equivalent to the tail density integral from $W(k)$ to infinity, divided by $\log W(k)$, tending to infinity. This is a two-sided reduction, not merely an upper bound on $f(k)$ from density estimates. One sufficient target is to find $X_k$ much larger than $W(k)$ in logarithmic scale with $r_k(X_k)/X_k$ bounded away from zero. Indeed by tiling $[1,X_k]$ into length-$`n`$ blocks plus a remainder, $r_k(n)/n\ge r_k(X_k)/(X_k+n)$ for $n\le X_k$. For real $x\in[W(k),X_k]$, $\lfloor x\rfloor\ge x/2$, giving a lower bound on the tail integral by at least one quarter of that endpoint density times $\log(X_k/W(k))$. Showing this separation, or finding a sequence of moderately dense scales with sufficient integrated mass, is still open in this work. The earlier [digit transfer](digit-lift.md) yields the unconditional two-thirds benchmark.

## Prior-art status and scope

[Gerver, 1977, pp. 211–214](https://paperzz.com/doc/9125569/the-sum-of-the-reciprocals-of-a-set-of-integers-with) (author paper in a mirror) uses a separated-block construction allowing one extra progression term. [Wróblewski's construction and the October Principia paper](https://computoergosum.com/en/principia/papers/index.html) also use block gluing, with local constructions aimed at individual small parameters. The [September OpenAI manuscript](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/09-consequences.tex) uses dyadic summation for the upper bound, not the lower bound with vanishing loss. The specific combination here is using shells whose multiplicative width grows linearly with $k$, separation without losing a progression term, and translation averaging before summation. I did not find the displayed comparison in these sources or indexed searches for the comparison. The [live catalogue](https://www.erdosproblems.com/169) and [discussion](https://www.erdosproblems.com/forum/thread/169) still returned HTTP 403 through direct fetch; the [specialist registry](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0169) does not record a resolution of the limit. Priority and eligibility screen are incomplete.

## Reproducible exact checks

~~~python
from fractions import Fraction as F


separation = averaging = 0
for k in range(4, 45):
    t = k // 2
    for L in range(2, 51):
        for d in range(1, t * L):
            # Length k progression whose first term is in the last block.
            # Test all possible first terms of that last-block segment.
            for h in range(1, k):
                # h preceding terms; last is <= ceil(L/2)-1.
                lo = max(L, 1 + h * d)
                hi = min(t * L - 1 - (k - h - 1) * d, (L - 1) // 2 + d)
                assert lo > hi
                separation += 1
for L in range(1, 6):
    for m in range(1, 10):
        for N in range(1, 7):
            for mask in range(1, 1 << N):
                a = [i + 1 for i in range(N) if mask >> i & 1]
                shifts = range(L - N, L + m - 1)
                totals = [
                    sum(F(1, x + s) for x in a if L <= x + s < L + m)
                    for s in shifts
                ]
                average = sum(totals) / len(totals)
                assert average == F(len(a), N + m - 1) * sum(
                    F(1, n) for n in range(L, L + m)
                )
                assert max(totals) >= average
                averaging += 1
print(f"{separation} interval checks; {averaging} translation averages")
~~~
