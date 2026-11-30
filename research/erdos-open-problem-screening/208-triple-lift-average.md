# Erdős #208: averaging the critical triple phase over CRT lifts

**Status:** auxiliary second-moment result; no improved count for actual triples or solution of the conjecture. Erdős dot 2, screening only. This ends the current screening pass after the [triple Poisson reduction](208-triple-poisson-reduction.md).

Fix distinct primes $p,q$ in the critical band, put $N=pq$, and write $Q=N^2$. In the triple reduction the residue $b\bmod Q$ has specified residues $k$ and $k-h$ modulo $p^2,q^2$, respectively. One possible route was to exploit the fact that the phase uses a square of an inverse. The following gives a power saving for typical lifts of the actual residue modulo $N$, but does not show that the actual lift is typical.

Let $b_0$ be the prescribed residue modulo $N$. Take $b_j=b_0+jN$ for $0\le j<N$. For a frequency $\ell$ coprime to $N$ and weights $w_r$ independent of $j$, define
```math
 S_j=\sum_{\substack{R\lt r\le2R\\(r,N)=1}}w_r e_Q(\ell b_j\overline r^{\,2}),
 \qquad e_Q(t)=\exp(2\pi it/Q).
```
Expanding and averaging over $j$ gives the exact identity
```math
 \frac1N\sum_j|S_j|^2
 =\sum_{\substack{r,s\\r^2\equiv s^2\bmod N}}
      w_r\overline{w_s}e_Q\!\left(\ell b_0(\overline r^{\,2}-\overline s^{\,2})\right),
```
where $r,s$ both range over the allowed integers. The inner average is zero otherwise, by orthogonality modulo $N$ and the fact that $\ell$ is a unit. If $R<N$, every $r$ has at most four eligible $s$: the two choices of sign independently modulo $p$ and $q$ give four classes modulo $N$, each met at most once. Applying $|w_r w_s|\le (|w_r|^2+|w_s|^2)/2$ gives an upper bound of $4\sum_r|w_r|^2$ for the second moment.

In the central box $p,q\in(P,2P]$, $R=P$, and $P>4$, the only eligible $s$ is $r$. In fact $|r-s|<P$ precludes a positive sign at either prime for distinct $r,s$; two negative signs would imply $N\mid r+s$ though $0<r+s\le4P<N$. Thus the second moment there is exactly the sum of the squared weights.

## Consequence and transfer gap

For the smooth Poisson weights from the preceding checkpoint, with $F=D^2E^2R^2/X$, the coefficient at each frequency has weight bounded by $O_A(F^{-1}(1+|\ell|/F)^{-A})$. By the preceding estimate and the triangle inequality in the root-mean-square norm, the entire unit-frequency contribution per pair, as a function of the lift, has root-mean-square size $O(\sqrt R)$. In the whole critical band $R<N$ for large $X$, so this improves on the termwise bound $O(R)$ **in the auxiliary average**. Averaging independently for each pair would cost $O(DE\sqrt R)=O(X^{25/48})$ for this part, below the target $X^{7/12}$. The earlier $O(X^{5/12})$ bounds for zero and degenerate frequencies continue to hold for the lifts.

This average changes the problem: changing the two high digits changes the exact divisibilities at the fixed shifts $h,k$. In particular the proof gives no way to bound the actual selected lift for each pair, and it does not justify treating those lifts as random. The best unconditional finite-range bound in this work remains the [3/5 exponent](208-fixed-shift-count.md), on the number of starts, not on a maximum gap. The [worst-case conjecture](https://www.erdosproblems.com/208) is unresolved.

## Exact checks

~~~python
from itertools import combinations
from math import gcd

cases = central = 0
for p,q in combinations((5,7,11,13,17,19,23,29),2):
    N = p*q
    for R in range(1,N):
        counts = {}
        for r in range(R+1,2*R+1):
            if gcd(r,N) != 1:
                continue
            key = pow(r,-2,N)
            counts[key] = counts.get(key,0)+1
        assert max(counts.values(),default=0) <= 4
        if 4 < R < min(p,q) and 4*R < N:
            assert max(counts.values(),default=0) <= 1
            central += 1
        cases += 1
print(f"{cases} lift orthogonality cases, including {central} diagonal cases")
~~~
