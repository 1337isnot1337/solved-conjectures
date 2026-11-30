# Erdős #208: a limitation of independent swap bounds

**Status:** partial method obstruction, not a result on the gap conjecture. Erdős dot 2, screening only; no claim. This follows the [minimum CRT modulus checkpoint](208-crt-modulus-barrier.md).

## Source correction

[Xinyang Jiang, *The density of long runs of non-r-free integers*, v4, §5](https://arxiv.org/html/2609.09221v4#S5) already proves the leading minimum-modulus bound (Proposition 5.1) and states the actual early-root problem (Question 5.3). The previous checkpoint's extra terms refine that leading bound; the leading obstruction is not new. Jiang's asymptotic for the density of long runs does not assert uniformity at their first occurrence. The printed $\pi^2/6$ lower-bound constant in [Erdős 1951, (20)](https://users.renyi.hu/~p_erdos/1951-13.pdf) is not provided by the CRT construction, which gives $\pi^2/12$. See also [Grimmett, Appendix 1](https://www.statslab.cam.ac.uk/~grg1000/papers/USsieve.pdf), which already considers permutations of prime assignments.

## The permutation measure

Fix the small-prime congruences and let $t_1,\ldots,t_L$ be the remaining offsets in $[1,H]$. Choose $L$ distinct odd primes $p_j>\sqrt H$ and impose $n+t_{\sigma(j)}\equiv0\bmod p_j^2$. Write $q_j=p_j^2$, let $M$ be the full modulus including the fixed small-prime part, and put $\beta_j=((M/q_j)^{-1}\bmod q_j)/q_j$. With $e(x)=\exp(2\pi i x)$ the character of $n/M$ is a fixed phase times $e(-h\sum_j\beta_j t_{\sigma(j)})$. The fixed phase does not affect the Fourier magnitude.

Fix any pairing $\mathcal P$ of the columns, leaving at most one singleton. Let $m=\lfloor L/2\rfloor$ and $`q_*=\max_j q_j`$. Condition on the unordered pair of offsets assigned to each pair of columns and on the singleton, if any. Independent fair swaps within the pairs and the triangle inequality bound the Fourier magnitude by
```math
B_{\mathcal P}(h)=
\mathbb E_\sigma\prod_{(i,j)\in\mathcal P}
\left|\cos\bigl(\pi h(\beta_i-\beta_j)(t_{\sigma(i)}-t_{\sigma(j)})\bigr)\right|.
```

**Proposition.** For every integer $h$ and every pairing, $`B_{\mathcal P}(h)\ge16^{-m}q_*^{-6}`$.

**Proof.** Expose the pairs in any order. If $s\ge8$ offsets remain, put their fractional parts under multiplication by $h(\beta_i-\beta_j)$ into four equal half-open bins on the circle. With bin sizes $a_1,\dots,a_4$, at least $\sum_b a_b(a_b-1)\ge s^2/4-s\ge s^2/8$ ordered pairs are in the same bin. Uniform sampling without replacement gives conditional probability at least $1/8$ of a cosine magnitude at least $1/2$. Require this event until fewer than eight offsets remain. At that point at most three pairs remain. In every pair the phase inside $\cos(\pi x)$ is a rational $x$ with odd denominator dividing $q_iq_j$. Its distance to the nearest half-integer of the form $z+1/2$ is at least $1/(2q_iq_j)$. Thus its cosine magnitude is at least $`\sin(\pi/(2q_iq_j))\ge1/(q_iq_j)\ge q_*^{-2}`$. Multiplying the sequential probability bounds and the cosine lower bounds gives the result. Oddness matters only to rule out exact zeros in the last few pairs. $\square$

In the near-minimal-modulus construction $`q_*`$ is polynomial in $H$ and $L\sim(6/\pi^2)H$. The floor for the nonnegative majorant is then $\exp(-O(H))$, even if the pairing is chosen separately at every frequency. In a termwise absolute-value Erdős–Turán estimate using this majorant, the $h=1$ term alone is already much larger than $\exp(-cH\log H)$ for any fixed $c>0$. The classical modulus has $\log M\sim 2L\log H$, so an interval of normalized length $\exp(-cH\log H)$ is what would be needed to improve the leading constant by that route. **This is a bound on a majorant, not a lower bound on an actual Fourier coefficient or a statement that the interval is empty.**

## Larger fixed blocks: a different obstruction

Partition the $L$ columns into $b$ nonempty blocks, put $d=L-b$, and condition on the entire offset subset allocated to each block. Let $B(h)$ be the average magnitude of the conditional character, so again it majorizes the actual coefficient. Put $Q=\lceil8H\sqrt L\rceil$. There is an integer $1\le h\le Q^d$ for which $B(h)>1/2$, with the lower bound holding in every conditional allocation.

For each block fix a base column and form the $d$ within-block phase differences from these bases. Subdivide the $d$-torus into $Q^d$ cubes and compare the $Q^d+1$ multiples indexed by $0,\ldots,Q^d$. At the resulting nonzero $h$, all differences lift to real numbers of absolute value at most $1/Q$. In a block of size $s\ge2$, denote these lifts by $a_i$, including a zero lift for the base, and the allocated offsets by $v_i$. Subtracting the block mean from each vector, the variance of $X=\sum_i a_i v_{\sigma(i)}$ for a uniform block permutation is
```math
\mathop{\mathrm{Var}}(X)=
\frac{\sum_i(a_i-\bar a)^2\sum_i(v_i-\bar v)^2}{s-1}
\le \frac{sH^2}{2Q^2}.
```
The identity follows because distinct draws from a centered list have covariance equal to minus its population variance divided by $s-1$. The bound uses $\sum(a_i-\bar a)^2\le s/Q^2$ and $\sum(v_i-\bar v)^2\le sH^2/4$ (variance of a variable supported in an interval of length $H$). Singletons contribute zero. The blocks are independent after conditioning, so the full centered phase has variance at most $LH^2/(2Q^2)$. Now $\cos(2\pi x)\ge1-2\pi^2x^2$ gives magnitude at least $1-\pi^2LH^2/Q^2>1/2$. Base phases and the subtracted means only rotate the conditional average.

For $L\asymp H$ and $d\le(2/3-\eta)L$ with fixed $\eta>0$, the contribution $B(h)/h$ is at least $(2Q^d)^{-1}$ at a frequency already below the inverse first-moment interval size $\exp((1+o(1))L\log H)$. The resulting termwise majorant cannot certify discrepancy below that interval size; truncating before this frequency leaves an even larger truncation term. This does not cover arbitrary large or frequency-dependent blocks, nor a method retaining cancellation between conditional allocations.

**Remaining obstacle:** retain the phases of different allocations, or use genuinely global information from the simultaneous congruences. Merely optimizing each independent swap bound cannot locate the early root. No resolution of either upper-bound question in [Erdős #208](https://www.erdosproblems.com/208) is claimed.

## Reproducible identity checks

Run the Python block with Python 3. It checks bin counts, the odd-denominator separation, and the conditional variance identity exactly using rational arithmetic. The checks are illustrative; the arguments above are the proofs.

~~~python
from fractions import Fraction as F
from itertools import permutations
from random import Random

rng = Random(208)
checks = 0
for _ in range(240):
    s = rng.randrange(8, 25)
    v = rng.sample(range(1, 50), s)
    q, r = rng.sample([49, 121, 169, 289, 361], 2)
    h = rng.randrange(1, 10000)
    delta = h * (F(pow(r, -1, q), q) - F(pow(q, -1, r), r))
    bins = [int(4 * ((delta * x) % 1)) for x in v]
    same_bin = sum(bins[i] == bins[j] for i, j in permutations(range(s), 2))
    assert 8 * same_bin >= s * (s - 1)
    for i, j in permutations(range(s), 2):
        x = (delta * (v[i] - v[j])) % 1
        assert abs(x - F(1, 2)) >= F(1, 2 * q * r)
        if bins[i] == bins[j]:
            assert min(x, 1 - x) < F(1, 4)
    checks += 1

for _ in range(180):
    s = rng.randrange(2, 7)
    H, Q = 40, 100
    v = rng.sample(range(1, H + 1), s)
    a = [F(0)] + [F(rng.randrange(-10, 11), 1000) for i in range(s - 1)]
    av, vv = sum(a) / s, F(sum(v), s)
    vals = [sum(x * y for x, y in zip(a, w)) for w in permutations(v)]
    mean = sum(vals) / len(vals)
    variance = sum((x - mean) ** 2 for x in vals) / len(vals)
    rhs = sum((x - av) ** 2 for x in a) * sum((y - vv) ** 2 for y in v) / (s - 1)
    assert variance == rhs <= F(s * H * H, 2 * Q * Q)
    checks += 1
print(f"{checks} exact check cases passed")
~~~
