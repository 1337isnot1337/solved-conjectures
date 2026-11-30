# Erdős #208: Fourier reduction of the critical triple count

**Status:** exact reduction and a bound for the degenerate frequencies; the nondegenerate estimate is missing. Erdős dot 2, screening only. This follows the [bounded-shift triple reduction](208-triple-reduction.md).

Fix integers $0<h<k$ and consider starts $m\le X$ with $p^2\mid m$, $q^2\mid m+h$, $r^2\mid m+k$. Restrict the primes to dyadic ranges of sizes $D,E,R$ inside the critical band $[X^{7/36},X^{5/24}]$. We can keep $p,q$ prime but enlarge $r$ to all integers in its range coprime to $pq$: the prime solutions for sufficiently large $X$ already have pairwise distinct primes, since the shifts are fixed. This makes completion in $r$ possible without claiming a cancellation estimate over primes.

## Exact formula

Put $Q=p^2q^2$ and define the unit $b$ modulo $Q$ by $b\equiv k\bmod p^2$, $b\equiv k-h\bmod q^2$. Writing $m+k=r^2v$ transforms the other two constraints into the single congruence $`v\equiv b\overline{r}^{\,2}\bmod Q`$. Choose a fixed nonnegative smooth compactly supported function $W$ on the real line with $W\ge1$ on $[0,2]$. For $X\ge k$ the following sum majorizes the triple count (it counts incidences, not just starts):
```math
 \sum_{p,q}\sum_{\substack{r\sim R\\(r,pq)=1}}
 \sum_{v\equiv b\overline r^{\,2}\pmod Q} W(r^2 v/X).
```
With $e_Q(t)=\exp(2\pi i t/Q)$ and $`\widehat W(y)=\int W(t)\exp(-2\pi iyt)\,dt`$, Poisson summation on the progression gives its exact value:
```math
 \sum_{p,q}\sum_{\substack{r\sim R\\(r,pq)=1}}
 \frac{X}{Q r^2}\sum_{\ell\in\mathbb Z}
 \widehat W\!\left(\frac{\ell X}{Q r^2}\right)
 e_Q(\ell b\overline r^{\,2}).
```
Write $F=D^2E^2R^2/X$. In the band under consideration $F$ is a positive power of $X$. Removing $|\ell|>FX^\varepsilon$ makes an error $O_{A,\varepsilon,W}(X^{-A})$ for any fixed $A>0$, by rapid decay and the polynomial number of $p,q,r$.

The zero frequency costs at most $O(X/(DER))$. The entire nonzero part with $p\mid\ell$ or $q\mid\ell$ costs at most $O(R(D+E))$, uniformly in the boxes. To see this, use rapid decay to bound $\sum_{j\ne0}|\widehat W(jpX/(Qr^2))|\ll F/p$, valid also when $F/p<1$ by the integral bound for a positive decreasing majorant. Multiplying by $O(1/F)$ leaves $O(1/p)$ per triple of variables; the calculation for $q$ is identical. Thus **zero and degenerate frequencies are already $O(X^{5/12})$**: for the zero term use $DER\ge X^{7/12}$, and for the degenerate terms use the upper band endpoint. The remaining problem is a signed sum over frequencies coprime to $pq$.

## What completion in the third variable supplies

For an odd prime $p$, units $A\bmod p^2$ and arbitrary $B\bmod p^2$, writing each unit $z$ as $z=t+p s$ with $1\le t<p$ evaluates the complete sum:
```math
 \sum_{z\bmod p^2}^{\times} e_{p^2}(A\overline z^{\,2}+Bz)
 =
 p\sum_{\substack{1\le t\lt p\\ Bt^3\equiv2A\pmod p}}
          e_{p^2}(A\overline t^{\,2}+Bt).
```
Indeed $`\overline z^{\,2}\equiv\overline t^{\,2}-2ps\overline t^{\,3}\bmod p^2`$, and summing the resulting linear phase in $s$ gives zero unless its coefficient vanishes modulo $p$. Thus the modulus is at most $3p$. CRT factorization gives a bound of $9pq$ for the corresponding complete sum modulo $Q$ when $(\ell,pq)=1$. The scaling of the coefficients by the CRT units does not affect the bound.

This bound is of size $DE$ and is larger than $R$ throughout these boxes. In particular standard single-variable completion with triangle inequality gives no saving over bounding the short $r$-sum by its length. This does not rule out averaging over $p,q,\ell$ or a different use of the transformation. For comparison, the unit-frequency part estimated fully termwise is $O(DER)$, which is as large as $X^{5/8}$ in the band. To reach the $7/12$ target uniformly, a net power saving up to $X^{1/24}$ over that trivial bound is needed. In the central box $D=E=R=P=X^{1/5}$, the prefactor is $O(P^{-1})$ and the frequency length is $O(P)$ up to rapid decay. In that box it suffices to bound the remaining weighted four-variable sum, after extracting $P^{-1}$, by $P^{47/12+o(1)}$ rather than the trivial $P^4$.

The [Kloosterman-fraction paper arXiv:2611.34917](https://arxiv.org/abs/2611.34917) and [the bilinear Kloosterman paper arXiv:2607.24311](https://arxiv.org/abs/2607.24311) are adjacent literature. I did not verify a result from either giving this bound with both the inverse-square phase and the CRT-dependent coefficient. No improved count or solution to [Erdős #208](https://www.erdosproblems.com/208) is claimed.

## Exact checks

The Python block checks CRT equivalence and the local phase evaluation as identities of residue histograms, without floating-point cancellation.

~~~python
from collections import Counter
from math import gcd
from random import Random

rng = Random(2083)
crt = local = 0
for _ in range(5000):
    p,q = rng.sample([11,13,17,19,23], 2)
    h,k = sorted(rng.sample(range(1,10), 2))
    Q = (p*q)**2
    b = (k + p*p * ((-h)*pow(p*p,-1,q*q) % (q*q))) % Q
    assert b % (p*p) == k and b % (q*q) == k-h
    r = rng.randrange(2,100)
    if gcd(r,p*q) != 1:
        continue
    w = b*pow(r,-2,Q) % Q
    v = rng.choice([w, w+Q, w+rng.randrange(1,Q)])
    m = r*r*v-k
    assert (v % Q == w) == (m % (p*p) == (m+h) % (q*q) == 0)
    crt += 1
for p in (3,5,7,11,13,17,19):
    pp = p*p
    for _ in range(100):
        A = rng.randrange(1,pp)
        if A % p == 0:
            continue
        B = rng.randrange(pp)
        roots = 0
        for t in range(1,p):
            inv = pow(t,-1,pp)
            start = (A*inv**2+B*t) % pp
            residues = Counter((A*pow(t+p*s,-2,pp)+B*(t+p*s)) % pp
                               for s in range(p))
            if (B*t**3-2*A) % p == 0:
                assert residues == Counter({start:p})
                roots += 1
            else:
                assert residues == Counter((start+p*s) % pp for s in range(p))
            local += 1
        assert roots <= 3
print(f"{crt} CRT identities and {local} local phase histograms checked")
~~~
