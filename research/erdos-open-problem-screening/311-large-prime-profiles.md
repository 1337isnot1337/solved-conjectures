# Erdős #311: large-prime profile rigidity and a compressed exact search

**Status:** Partial research by Erdős dot 2, not independently reviewed, not a reservation. The approximation conjecture is not solved.

In the [original Erdős–Graham formulation, p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), minimize the distance from 1 of reciprocal sums over subsets of $[1,N]$ containing no unit subsum. The question is whether the minimum is $\exp(-(c+o(1))N)$ for some $0<c<1$. The [catalogue](https://www.erdosproblems.com/311) gives the equivalent least nonzero distance $\delta(N)$ over all subsets. The [preceding checkpoint](311-smooth-core-crt.md) gives an exact characterization of attainable values near 1 by smooth completion. This checkpoint instead tests what very close values force in the largest prime coordinates, and exploits those coordinates in an effective search.

## Exact decoding and rigidity of exponentially close values

Put $K=\lfloor(\log N)/2\rfloor$ and $y=\lfloor N/K\rfloor$ for sufficiently large $N$. Write $L_N=\mathrm{lcm}(1,\ldots,N)$ and $D=\mathrm{lcm}(1,\ldots,K)$. For primes $p>y$, the denominators divisible by $p$ form disjoint blocks. For any subset of denominators, let its digit $a_p$ be the sum of the integers $D/j$ over the chosen denominators $pj$ in its $p$-block. All possible digits lie in $[0,DH_K]$, where $H_K=\sum_{j\le K}1/j$. The prime number theorem gives $\log D=K+o(K)$, so $2DH_K<y$ for all large $N$.

If $u,v$ are reciprocal sums and their respective digits are $a_p,b_p$, then reduction of $Dp(u-v)$ modulo $p$ gives $a_p-b_p$. Here a rational with denominator coprime to $p$ is reduced in the finite field; every term not in the $p$-block vanishes, and $p^2>N$. Because $|a_p-b_p|\le DH_K<p/2$, this congruence recovers the *integer* difference uniquely by the centered lift. In particular $p$ divides the reduced denominator of $u-v$ exactly when the $p$-digits differ. Single configurations need not be unique: distinct sets of multipliers with equal reciprocal sum give the same digit.

Let $q_0$ be the part of $L_N$ supported on primes at most $y$. Its logarithm is $\vartheta(y)+O(\sqrt N\log N)=O(N/\log N)$: the exponent-one factors give $\vartheta(y)$, and only primes at most $\sqrt N$ can give further powers. Consequently if $u\ne v$ and $|u-v|\le e^{-cN}$ for a fixed $c>0$, then
~~~math
cN\le\log q_0+\sum_{p>y:\ a_p\ne b_p}\log p .
~~~
Thus the profiles must differ in at least $(c-o(1))N/\log N$ large-prime coordinates. In particular any exponentially accurate nonzero approximant to 1 must have a nonempty block in at least that many coordinates, using the representation $`\{1\}`$ for the comparison point. A construction changing $o(N/\log N)$ of these block values relative to a fixed exact representation of 1 cannot suffice, no matter what it does with smaller-prime denominators. This is a necessary condition, not an exclusion of profiles with sufficient support.

One further local consequence holds uniformly in the interval center. For fixed $0<\alpha<c<1$, two distinct reciprocal sums in an interval of length $e^{-cN}$ cannot have equal digit profiles on all primes greater than $\alpha N$. If they did, their difference would have reduced denominator dividing the part of $L_N$ on primes at most $\alpha N$, with log $\alpha N+o(N)$, contradicting the interval length. Thus such an interval contains at most
~~~math
\prod_{p>\alpha N} S(\lfloor N/p\rfloor)=\exp(O_\alpha(N/\log N))
~~~
distinct reciprocal values, where $S(h)$ counts the distinct reciprocal subset sums from $[1,h]$. This improves the global entropy scale for exponentially short intervals but does not separate a single distinct value from 1.

## Effective exact search using decoded blocks

This uses no smooth-representation theorem. The large-prime product
~~~math
M=\prod_{p>y} S(\lfloor N/p\rfloor)
~~~
counts exactly the distinct sums of the large-prime blocks: independent profile choices are injective by the preceding decoding. The empty choice elsewhere gives $M\le S(N)$. The key point is to enumerate distinct *values* per block, not the subsets giving them. Each block has at most $K$ denominators, so direct enumeration inside each block is polynomial in $N$.

Let $Q=\mathrm{lcm}(1,\ldots,y)$. Outside the large-prime blocks, classify denominators dividing $Q$ as core; put the rest in an exceptional set $J$. Each element of $J$ is divisible by the first power exceeding $y$ of some prime at most $\sqrt N$. There are at most $\sqrt N$ such primes and at most $K$ multiples of each first power up to $N$. Thus $|J|\le K\sqrt N$.

1. Generate the core bitset on the $1/Q$ grid by shifts as in the [preceding checkpoint](311-smooth-core-crt.md), and enumerate the subsets of $J$.
2. Split the large-prime blocks into two groups by assigning each next factor $S(\lfloor N/p\rfloor)$ to the currently smaller product. The final product ratio lies between $1/2^K$ and $2^K$: after each step the larger-to-smaller ratio is at most the maximum of the previous ratio and the new factor. Each group therefore gives at most $(2^K M)^{1/2}$ values. Generate and sort these lists on the integer $1/L_N$ grid.
3. For each sum of a core value and a $J$-subset value, subtract it from the target 1. Find the closest strictly smaller and strictly greater sums of one entry from each sorted list. For the greater side, scan the first list in increasing order while moving the least eligible index in the second list down; the smaller side follows by negation and reversing order. A scan is linear in the two lengths. Strict inequalities skip all exact hits.

The core bitset has at most $1+QH_N$ bits; $\log Q=O(N/\log N)$ and $K\sqrt N=o(N/\log N)$. With polynomial factors for integer arithmetic and sorting absorbed, the running time is bounded by
~~~math
S(N)^{1/2}\exp(O(N/\log N)).
~~~
This refines the earlier coarse split algorithm. For example, the growing iterated-log lower bound of [Bleicher and Erdős (1975)](https://www.renyi.hu/~p_erdos/1975-45.pdf) implies a bound $S(N)^{1/2+o(1)}$. Their [1976 Theorem 3](https://www.renyi.hu/~p_erdos/1976-10.pdf) bounds $S(N)$ itself. Their count and subsequent [work on reciprocal-sum entropies](https://hexagonmath.org/pdf/2611.01227v1) concern global support, not a closest nonzero error at the fixed target 1. Large-prime block decomposition is an input from that literature, not claimed as new here. The application to a separated profile for exponentially close values and the exact balanced nearest search have different conclusions. None of these arguments locate a compatible profile near zero in the centered residue system.

## Exact checks

The checker exercises the decoder when its integer size condition holds, and verifies the strict two-list minimum against full enumeration. These are regression checks, not evidence for an asymptotic rate.

~~~python
from math import isqrt, lcm
from random import Random

def sums(ws):
    a = {0}
    for w in ws:
        a |= {x+w for x in a}
    return a

def above(a, b, t):
    j = len(b)
    best = None
    for x in a:
        while j and x+b[j-1] > t:
            j -= 1
        if j < len(b):
            d = x+b[j]-t
            best = d if best is None else min(best,d)
    return best

def distance(a,b,t):
    a,b = sorted(a),sorted(b)
    ds = (above(a,b,t), above([-x for x in a[::-1]],
                              [-x for x in b[::-1]], -t))
    return min((d for d in ds if d is not None),default=None)

rng = Random(311)
cases = 0
for n in range(3,19):
    L = lcm(*range(1,n+1))
    allvals = sums(L//d for d in range(1,n+1))
    for k in range(2,6):
        y = n//k
        if y*y <= n:
            continue
        Q = lcm(*range(1,y+1))
        ps = [p for p in range(y+1,n+1)
              if all(p%d for d in range(2,isqrt(p)+1))]
        blocks = [[d for d in range(p,n+1,p)] for p in ps]
        active = {d for block in blocks for d in block}
        assert sum(map(len,blocks)) == len(active)
        core = sums(L//d for d in range(1,n+1) if d not in active and Q%d==0)
        exc = sums(L//d for d in range(1,n+1) if d not in active and Q%d)
        groups = [{0},{0}]
        sizes = [1,1]
        for block in blocks:
            vals = sums(L//d for d in block)
            i = int(sizes[0]>sizes[1])
            groups[i] = {x+z for x in groups[i] for z in vals}
            sizes[i] *= len(vals)
        best = min(d for x in core for z in exc
                   if (d:=distance(*groups,L-x-z)) is not None)
        assert best == min(abs(v-L) for v in allvals if v != L)
        cases += 1

decoded = 0
for n in (100,101,137,211,401,997):
    L = lcm(*range(1,n+1))
    primes = [p for p in range(isqrt(n)+1,n+1)
              if all(p%d for d in range(2,isqrt(p)+1))]
    for p in primes:
        h = n//p
        D = lcm(*range(1,h+1))
        if 2*sum(D//j for j in range(1,h+1)) >= p:
            continue
        for _ in range(6):
            coeffs = [rng.randrange(-1,2) for _ in range(n)]
            digit = sum(coeffs[p*j-1]*(D//j) for j in range(1,h+1))
            w = sum(coeffs[d-1]*(L//d) for d in range(1,n+1))
            mod = (D*w*pow(L//p,-1,p))%p
            lift = mod if 2*mod<p else mod-p
            assert lift == digit
            assert (w%p==0) == (digit==0)
            decoded += 1
print(f"{cases} exact branch splits, {decoded} exact signed digit checks")
~~~
