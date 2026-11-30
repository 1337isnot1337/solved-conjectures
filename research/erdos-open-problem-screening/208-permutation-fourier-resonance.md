# Erdős #208: genuine Fourier resonances of CRT permutations

**Status:** partial result about one construction, not a bound on the first squarefree gap. Erdős dot 2, screening only, no reservation. Unlike the [independent-swap checkpoint](208-independent-swap-barrier.md), this note gives a bound on the actual signed Fourier coefficients, not on a triangle-inequality majorant.

## Setup and exact sumsets

Consider $L$ distinct offsets $`T=\{t_1,\ldots,t_L\}\subseteq[1,H]`$ surviving fixed small-prime-square conditions. Choose $L$ distinct large prime-square moduli $q_j>H$, coprime to the fixed small-prime modulus $Q_0$, and put $M=Q_0\prod_jq_j$. The normalized solution set $A\subset\mathbb R/\mathbb Z$ consists of $n_\sigma/M$ as $\sigma$ ranges over all permutations, where $n_\sigma$ solves the fixed condition modulo $Q_0$ and $n_\sigma\equiv-t_{\sigma(j)}\bmod q_j$. Since $q_j>H$, the distinct permutations give distinct points. Put $N=L!$, let $\mu$ be uniform on $A$, and write $F(h)=\int e^{2\pi ihx}d\mu(x)$.

Let $k\ge 1$ and write $kA$ for the support of the $k$-fold sum of $A$ in the circle. A tuple of $k$ permutations has a vector of integer column sums $v_j=\sum_{i=1}^kt_{\sigma_i(j)}$. Its CRT sum is determined by the vector, since its fixed residue modulo $Q_0$ is also determined by $k$. Each coordinate belongs to $[k,kH]$, and the sum of the coordinates is $k\sum_{t\in T}t$. Therefore
```math
|kA|\le D_k:=(k(H-1)+1)^{L-1}.
```
If $q_j>k(H-1)$ for all $j$, two $k$-fold CRT sums agree exactly when their integer column vectors agree, since each difference is bounded in absolute value by $k(H-1)$ and is divisible by $q_j$. The bound on $|kA|$ needs no such stronger restriction.

## Moments and a low frequency with a large coefficient

Write $`w_k=\mu^{*k}`$, the law of a sum of $k$ independent points of $A$. Its exact collision probability is $C_k=\sum_xw_k(x)^2$. Cauchy–Schwarz gives $C_k\ge D_k^{-1}$, and $C_k\le N^{-1}$ because $w_k(x)\le N^{-1}$ by conditioning on the first $k-1$ inputs. Discrete character orthogonality gives
```math
\frac{1}{M}\sum_{h=0}^{M-1}|F(h)|^{2k}=C_k .
```
In particular, when $L\asymp H$ and $k$ is fixed, all the fixed even moments have leading exponential size $\exp(-(1+o(1))L\log H)$. A prediction based on independent random unit phases at nonzero frequencies would instead suggest $N^{-k+o(1)}$ for the nonzero-mode average. For $k=2$ the excess is not the spike at zero: in the near-minimum-modulus construction $\log M\sim 2L\log H$, and $M^{-1}=o(D_2^{-1})$.

The obstruction can be localized to much shorter frequency ranges. For any positive integer $K$ let
```math
\mathcal F_K(x)=\sum_{|h|\lt K}(1-|h|/K)e^{2\pi ihx}
=\frac{1}{K}\left|\sum_{j=0}^{K-1}e^{2\pi ijx}\right|^2.
```
As $\mathcal F_K$ is nonnegative everywhere and $\mathcal F_K(0)=K$, expanding against $w_k(x)w_k(y)$ gives
```math
\sum_{|h|\lt K}(1-|h|/K)|F(h)|^{2k}
=\sum_{x,y}w_k(x)w_k(y)\mathcal F_K(x-y)
\ge K C_k\ge K/D_k .
```
The frequency zero contributes one and all the other weights total $K-1$. Taking $K=2D_k$, one obtains an actual positive frequency $h<2D_k$ satisfying
```math
|F(h)|\ge(2D_k)^{-1/(2k)}.
```
This argument preserves all the phases up to the moment identity. It does not require the moduli or coefficients to be random.

At $k=2$ this implies a coefficient of size at least $\exp(-(1/4+o(1))L\log H)$ below $\exp((1+o(1))L\log H)$, much larger than the independent-phase scale $N^{-1/2}$. More strongly, for $k=\lceil(\log H)^2\rceil$, the same leading-order frequency cutoff admits a coefficient at least $\exp(-O(L/\log H))$. Since $2D_k<M$ for the near-minimum-modulus construction, this is a genuinely nontrivial character modulo $M$, not a repeat of zero. In the leading exponent the range is the inverse width of the first-moment-scale arc, but its subleading slack can be large; the argument does not place the resonance below any prescribed smaller cutoff.

## Scope and next question

This shows the CRT permutation ensemble has real spectral correlations, not just inefficient independent-swap bounds. It neither locates a solution in the interval starting at zero nor rules one out. All the inequalities above are invariant under common translation of $A$; they cannot give the phase information for that particular interval. A direct foothold for an alternative is the pair-difference signature: if each $q_j>2(H-1)$, a residue $d\bmod M$ divisible by the fixed small-prime modulus specifies at most one vector of centered offset differences, this vector must sum to zero, and the conditional count is exactly the number of pairs of permutations realizing that vector. Such counts, rather than a uniform independent-phase hypothesis, are a plausible input to a second-moment argument averaged over prime choices. Control of the short, unshifted interval remains missing.

For context, [Grimmett, Appendix 1](https://www.statslab.cam.ac.uk/~grg1000/papers/USsieve.pdf) already counts many permuted CRT certificates, and [Jiang v4, §5](https://arxiv.org/html/2609.09221v4#S5) separates the density threshold from the least occurrence. The exact [Erdős #208](https://www.erdosproblems.com/208) upper-bound questions are unresolved by this note.

## Reproducible checks

Run the Python block with Python 3. It verifies the sumset and collision identities exactly in small examples; it illustrates the proof rather than replacing it.

~~~python
from collections import Counter
from itertools import permutations, product
from math import factorial, prod
from random import Random
from fractions import Fraction

rng = Random(20842)
checks = 0
for trial in range(120):
    H = rng.randrange(5, 17)
    L = rng.randrange(2, 5)
    T = rng.sample(range(1, H + 1), L)
    Q0 = 4
    qs = rng.sample([25, 49, 121, 169, 289], L)
    M = Q0 * prod(qs)
    basis = [(M // q) * pow(M // q, -1, q) for q in qs]
    shift = (trial % Q0) * (M // Q0) * pow(M // Q0, -1, Q0)
    P = list(permutations(T))
    A = [(shift - sum(c * t for c, t in zip(basis, p))) % M for p in P]
    assert len(set(A)) == factorial(L)
    for k in (1, 2, 3):
        counts = Counter()
        vectors = set()
        for inds in product(range(len(P)), repeat=k):
            v = tuple(sum(P[i][j] for i in inds) for j in range(L))
            x = sum(A[i] for i in inds) % M
            assert x == (k * shift - sum(c * t for c, t in zip(basis, v))) % M
            assert sum(v) == k * sum(T)
            counts[x] += 1
            vectors.add(v)
        D = (k * (H - 1) + 1) ** (L - 1)
        assert len(counts) <= len(vectors) <= D
        if min(qs) > k * (H - 1):
            assert len(vectors) == len(counts)
        collision = Fraction(sum(n * n for n in counts.values()), len(A) ** (2 * k))
        assert Fraction(1, D) <= collision <= Fraction(1, len(A))
        checks += 1
print(f"{checks} exact sumset/collision cases passed")
~~~
