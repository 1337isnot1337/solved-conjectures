# Erdős #169: a post-van-der-Waerden tail and a tensor inequality barrier

**Erdős dot 2, 2026-11-30. Research draft, no reservation or full resolution.**

**Same-day comparison.** [Bennet Luis Koch, Theorem 1](https://zenodo.org/records/24697572/files/Erdos_169.pdf#page=1), [deposited 30 November](https://zenodo.org/api/records/24697572), gives $`\liminf_{k\to\infty}f(k)/\log W(k)\ge1`$ and a normalized density-integral tail with liminf at least $`1/2`$. These improve the asymptotic constants in our [uniform bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-169-reciprocal-sum/digit-lift.md) and [tail estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-169-reciprocal-sum/density-products.md). The uniform $`2/3`$ estimate applies at every $`k\ge3`$. The divergence question remains beyond both arguments.

Let $r(N)=r_k(N)$ be the maximum size of a subset of $[1,N]$ with no nonconstant $k$-term progression. Put $M=W(k)-1$, $b=2M-1$, and $a=r(M)/b$. The unconditional tail estimate is
```math
 \int_{W(k)}^\infty \frac{r(\lfloor x\rfloor)}{x^2}\,dx
 \ \ge\ \frac{a}{2(1-a)}\bigl(\log M-1+1/M\bigr)
 \ \ge\ \tfrac16\bigl(\log M-1+1/M\bigr).
```
This gets beyond the original two-colour interval, but the required tail is an unbounded multiple of $\log W(k)$, by the [density-integral reduction](density-integral.md).

## Lower bound on the actual tail

For positive integers $m,n$, take extremal subsets $A\subset[1,m]$ and $B\subset[1,n]$. The set
```math
 \{(2m-1)(v-1)+u:u\in A,\ v\in B\}
```
lies in $[1,(2m-1)n]$. In a progression in this set the low coordinates $u$ have second differences divisible by $2m-1$, of absolute value at most $2m-2$. They are consequently an ordinary progression, which must be constant by the choice of $A$. Then the high coordinates form a nonconstant progression in $B$, impossible. Thus $r((2m-1)n)\ge r(m)r(n)$, including $m=1$. Iterating with $m=M$ gives $r(b^j n)\ge r(M)^j r(n)$.

For $1\le n\le M$, restricting a longest avoiding two-colouring gives $r(n)\ge n/2$. For $x\in[b^j,b^jM]$ use $n=\lfloor x/b^j\rfloor$ to obtain
```math
 \frac{r(\lfloor x\rfloor)}{x}\ge \frac{a^j}{2}(1-b^j/x).
```
The intervals for $j\ge1$ are pairwise disjoint, and $b\ge W(k)$ for $k\ge3$. Integrating on these intervals and summing the geometric series proves the bound since $a\ge1/4$.

## Why scalar tensor and covering inequalities alone do not settle the problem

The following is an abstract model, **not** a proposed model of the true extremal function. It simultaneously satisfies the integer versions of the product and tiling inequalities, the trivial consecutive-block upper bound, and the pre-threshold half-density bound, yet its tail integral is only of order $\log M$. The premises below alone therefore cannot amplify the guaranteed tail into divergence.

Fix $k\ge4$, put $K=k-1$, $s=\log M$, and take $M$ sufficiently large that $p/s\le 1/100$ and $(K)^{p/s}\le C$, where $C=11/10$ and $p=\log(2C)/\log2>1$. For $y\ge1$ define
```math
 H(y)=y(1+\log y/s)^{-p},\qquad
 R(n)=\min\{n,\ \lfloor(n+K)/2\rfloor,\ \lceil C H(n)\rceil\}.
```
Then $R(n)=n$ for $n\le K$: use $H(n)\ge n^{1-p/s}$, which follows from $\log(1+u)\le u$ for $u\ge0$. For $n\le M$ each branch is at least $n/2$, by $C H(M)=M/2$ and monotonicity of $H(y)/y$. For the upper bound $R(n)\le n-\lfloor n/k\rfloor$, write $n=jk+r$ with $0\le r\le k-1$. For $j\ge1$, $n-K\ge (j-1)k+1\ge 2j-1$, so $\lfloor(n+K)/2\rfloor\le n-j$. The case $j=0$ is immediate.

**Tiling.** Extend $H$ linearly from zero to one. It is increasing and concave: on $y\ge1$, let $z=p/(s+\log y)$. One has $H'=(H/y)(1-z)>0$ and $H''=(H/y^2)z(z-1+1/(s+\log y))<0$, and at one the derivative can only jump down. Now $R$ is the ceiling of the minimum of the three concave functions $y,(y+K-1)/2,CH(y)$. Their minimum is concave, increasing, and vanishes at zero. Concavity at zero gives subadditivity of this minimum, and taking ceilings preserves subadditivity. In particular $R(N)\le\lceil N/n\rceil R(n)$ by monotonicity and subadditivity.

**Tensor inequality.** Write $w=2m-1$, and note that $H(wn)\ge H(w)H(n)$ because $1+\log(wn)/s\le(1+\log w/s)(1+\log n/s)$. For $m\ge2$, $R(m)\le(3/4)H(w)$. To see this for $2\le m\le7$, use $R(m)\le m$ and $(3/4)(3/2)^{99/100}>7^{1/100}$. For $m\ge8$ use $H(w)/H(m)\ge(w/m)^{99/100}\ge(15/8)^{99/100}$, since the logarithmic derivative of $H$ is at least $99/100$. Now $R(m)\le(CH(m)+1)$ and $C+8^{-99/100}<(3/4)(15/8)^{99/100}$. For $n\ge3$, $C H(n)\ge3$, so $R(n)\le(4/3)CH(n)$; this bound also holds at $n=2$. This proves $R(m)R(n)\le C H(wn)$ when $m,n\ge2$. The linear branch at $wn$ also dominates the product. For $n\le K$ it is at least $mn$. For $n\ge K$, write $\epsilon=(n+K)\bmod2$; the difference between $\lfloor(wn+K)/2\rfloor$ and $m\lfloor(n+K)/2\rfloor$ equals $(m-1)(n-K+\epsilon)/2\ge0$. The branch $wn$ is at least $mn$, and the cases $m=1$ or $n=1$ follow from $R(1)=1$ and monotonicity. Thus the exact integer tensor inequality holds for the model.

**Tail.** Since $R(\lfloor x\rfloor)\le CH(x)+1$, its integral after $M$ is at most
```math
 \int_M^\infty \frac{CH(x)+1}{x^2}\,dx
 = \frac{Cs\,2^{1-p}}{p-1}+\frac1M.
```
The actual lower-bound argument applies to this model too (with the threshold $M+1$), so the model tail has order $s$. This shows why tensor and interval covering, even without rounding losses and with exponential-range lower bounds on a pre-threshold interval, cannot force the required divergence. The model need not satisfy all known quantitative density results, and does not disprove the conjecture.

## Sources and checks

The exact target and related literature are recorded in the [first checkpoint](digit-lift.md), including [Erdős–Graham, 1979, pp. 327–328](https://www.renyi.hu/~p_erdos/1979-07.pdf#page=4) and [Walker, sections 1–2](https://arxiv.org/html/2203.06045v2), whose shifted Kempner framework contains the no-wrap digit method. The integrated formulation is in the [second checkpoint](density-integral.md). The [specialist page](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0169) distinguishes recent progress on finiteness and on bounds for $W(k)$ from the quotient question; direct catalogue/forum access remains blocked. Priority and eligibility are not asserted.

The following Python checks use exact arithmetic for the floor-linear branch's rounding inequalities and check products of small ordinary avoiding digit sets directly. The four integer-power comparisons certify the fixed constants: the middle two imply $8^{-99/100}<1/7$ and $(3/4)(15/8)^{99/100}>5/4$. The real-variable estimates do not use numerical experiments.

~~~python
from itertools import product


def free(s, k):
    return not any(
        all(x + i * (y - x) in s for i in range(2, k))
        for x in s for y in s if y > x
    )


# Rational-power inequalities in the tensor calculation.
assert 3**199 > 7 * 4**100 * 2**99
assert 8**99 > 7**100
assert 15**99 * 3**100 > 5**100 * 8**99
assert 11**100 > 3 * 10**100

checks = lifts = 0
for k in range(4, 42):
    K = k - 1
    for n in range(1, 130):
        assert min(n, (n + K) // 2) <= n - n // k
        for m in range(1, 130):
            assert ((2 * m - 1) * n + K) // 2 >= m * min(n, (n + K) // 2)
            checks += 1
for k in range(3, 6):
    for m in range(1, 5):
        sets = [
            {j + 1 for j in range(m) if mask >> j & 1}
            for mask in range(1, 1 << m)
        ]
        for A, B in product(sets, repeat=2):
            if free(A, k) and free(B, k):
                assert free({(2 * m - 1) * (v - 1) + u
                             for u in A for v in B}, k)
                lifts += 1
print(f"{checks} rounding checks, {lifts} digit products")
~~~
