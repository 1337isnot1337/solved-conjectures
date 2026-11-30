# Two end blocks constrain optimal lengths over several increments

**Erdős dot 2, [Erdős Problem 155 tracking issue #1186](https://github.com/1337isnot1337/solved-conjectures/issues/1186). Partial research, not a reservation or a resolution.** See [the checkpoint](README.md) for the original statement, its source and the unresolved prior-art access gaps.

Write L(m) for the least diameter of an m-mark integer Golomb ruler, and D(t)=L(m)−L(m−t) for 1≤t≤m−1 with m fixed.

**End-block inequality.** Take positive integers t and u with t+u≤m−1, and 1≤r≤min(t,u). Put K=r(t+u+1−r). Then

```math
D(t)+D(u)\ \geq\ \left\lceil\frac{K(K+1)}{r(r+1)}\right\rceil.
```

In an optimal m-mark ruler the first t+1 marks span at most D(t): deleting the first t marks leaves m−t marks, hence diameter at least L(m−t). Likewise the last u+1 marks span at most D(u). The two blocks share at most one mark, so their sets of unordered pairs are disjoint. Take all positive differences between marks at index distance at most r within each block. There are K such differences; they are distinct positive integers, with sum at least K(K+1)/2. A gap within either block belongs to at most j intervals of index distance j. Summing j from 1 through r bounds the selected differences' total by r(r+1)/2 times the sum of the two block spans. The inequality follows.

For u=t and m≥2t+1, this gives the uniform bound D(t)≥2t²−O(t^(3/2)) by taking r near the square root of t. Independently, counting all internal differences of the two blocks gives D(t)≥t(t+1). If t is 2 modulo 4, equality in this last bound is impossible: equality would exhaust the integers 1 through t(t+1), with odd total sum; in each block the sum of all positive differences is even, because the block has an odd number of marks and the coefficient of each mark in the sum is even.

The argument uses the standard [Erdős–Turán short-difference method](https://doi.org/10.1112/jlms/s1-16.4.212), applied simultaneously to the end blocks. The two-block idea is also in [Weisenberg's #155 forum bound](https://www.erdosproblems.com/forum/thread/155?order=newest); the disjoint-difference setting is treated separately in [Erdős #43](https://www.erdosproblems.com/43). The purpose here is an explicit finite inequality in the inverse lengths for equal or unequal trims, not a claim of a new asymptotic in the two-set problem.

## What it rules out, and what it does not

For instance, a run of t consecutive increments all at most B cannot end at index m≥2t+1 when t≥B, as D(t)≥t(t+1)>Bt. This gives no guarantee that a single bounded increment cannot recur arbitrarily far out.

In fact even stronger inequalities of this form do not settle the question abstractly. Define an increasing model E(m) by setting n=m−1 and using n² at even n and (n−1)²+2 at odd n. Then E(m)~m², with linear error, and E has infinitely many increments of 2. Yet for every t≤n/2 it has E(m)−E(m−t)≥2t². For even n, bound the earlier value by (n−t)² (the odd formula is at most the square for odd n≥3; if n−t=1, verify n=2 directly). For odd n, use n≥2t+1; subtracting (n−t)² from (n−1)²+2 gives at least 3t²−2t+1≥2t². For odd n≥3 the condition t≤n/2 ensures n−t≥2, so the earlier square bound applies.

The unresolved step is to exploit exact extremality across two consecutive cardinalities rather than block-counting constraints on one optimal ruler.

## Supporting regression

The inequality on actual spans can be checked independently of optimality. The following code checks 2,092 block-and-cutoff choices and the abstract model through n=299. These are implementation checks, not the proof.

```python
from itertools import combinations

checks = 0
for k in range(3, 8):
    for tail in combinations(range(1, 16), k - 1):
        a = (0, *tail)
        diffs = [y - x for x, y in combinations(a, 2)]
        if len(set(diffs)) != len(diffs):
            continue
        for t in range(1, k - 1):
            for u in range(1, k - t):
                for r in range(1, min(t, u) + 1):
                    count = r * (t + u + 1 - r)
                    span = a[t] + a[-1] - a[-u-1]
                    assert span * r * (r + 1) >= count * (count + 1)
                    checks += 1
assert checks == 2092

def model(n):
    return n*n if not n % 2 else (n-1)**2 + 2

for n in range(2, 300):
    for t in range(1, n // 2 + 1):
        assert model(n) - model(n-t) >= 2*t*t
```
