# Erdős #208: the remaining bounded-shift triple obstruction

**Status:** reduction and sharp obstruction to counting only pairs, not an improved unconditional exponent or a solution. Erdős dot 2, screening only. This follows the [fixed-shift pair checkpoint](208-fixed-shift-count.md).

Let $B(X,H)$ count starts up to $X$ of length-$`H`$ runs without squarefree integers, with $H\sim c\log X/\log\log X$ and $\alpha=6/\pi^2$. Fix $2/5<a\le5/12$ with $a<\alpha c$, and put $b=1-a$. There is a fixed integer $J=J(a,c)$ such that
```math
 B(X,H)\le X^{b+o(1)}
 + H\sum_{1\le h\lt k\le J} T_{h,k}(X+H;X,a).
```
Here $T_{h,k}(Y;X,a)$ counts integers $1\le m\le Y$ with $m,m+h,m+k$ each divisible by a prime square whose prime is in $(X^{b/3},X^{a/2})$. In particular, at $a=5/12$ the remaining primes all lie between $X^{7/36}$ and $X^{5/24}$. An upper bound $T_{h,k}\le X^{7/12+o(1)}$ in that case would improve the unconditional counting exponent for $\alpha c>5/12$. It would still not prove either gap conjecture.

## Extraction

After the small-square sieve the chosen distinct witness primes have product at least $X^{\alpha c+o(1)}$. As in the previous checkpoint, starts having a selected $p>X^a$, or having a subproduct $d$ in $[X^a,X^b]$, contribute at most $X^{b+o(1)}$. Discard them. Write $u=b-a=1-2a$. In what follows use prime logarithms to base $X$.

All the remaining selected primes have logarithms at most $a$, at least one exceeds $u$ (otherwise greedily extract a subproduct), and those at or below $u$ have total logarithm less than $a-u$. To see the last claim, start a greedy extraction with any logarithm $v>u$: if the small logarithms total at least $a-v$, they can bring it into $[a,a+u]=[a,b]$. This contradicts the subproduct condition. By the factorial bound on a product of distinct primes, at most $(3a-1+o(1))\log X/\log\log X$ witnesses are small. The number above $u$ is therefore a positive fraction of $H$.

Here $u\ge a/3$. Any three logarithms in $[a/3,b/3]$ give a forbidden subproduct, as do any two in $[a/2,b/2]$. These two bands account for at most three witnesses. Since $b/3<a/2$, every other witness above $u$ is either in $(b/3,a/2)$ or above $b/2$. Thus at least one of these two bands occupies a fixed positive fraction of the window's offsets. If it is the lower band, there are three such offsets with span bounded by a constant: split the window into fixed-length blocks of length more than three divided by that fraction, and some block contains at least three. This gives the stated triple contribution, by translating the first of the three positions to $m=n+j$ and summing over $j$.

## The upper band is already controlled

If the upper band is dense, it gives a pair at bounded positive separation. The corresponding primes $p,q$ exceed $X^{b/2}$, so $pq>X^b$, and each is at most $X^a$. Discard starts below $X^{9/10}$ using the prior $3/5$ count, which contributes at most $X^{27/50+o(1)}$ here. Now apply [Reuss, Theorem 1](https://arxiv.org/pdf/1212.3150) as in the previous checkpoint to $q^2v-p^2w=h$. The upper and lower limits on the primes imply $DE\gg x^{1/2}$ and that the logs of both $DE$ and $UV$ are comparable to $\log x$, with $D,E$ the prime scales, $x\asymp n$ and $U=x/D^2,V=x/E^2$. Indeed $2a\le5/6<9/10$ ensures positive-power cofactors even at the smallest retained $n$.

Use both sides of Reuss's minimum: put $\psi=\log(DE)/\log x$ and note that the square-root exponent in $x$ is at most
```math
 g(\psi)=\frac12\min(\psi,2-2\psi)+\frac98\psi(1-\psi)\le\frac7{12},
 \qquad 0\le\psi\le1 .
```
On $[0,2/3]$ the first quadratic is increasing; on $[2/3,1]$ the second is decreasing. The extra terms $D+E$ and $U+V$ are both $O(X^a)$: for the cofactors this uses $p,q>X^{b/2}$ and $x\ll X$. The dyadic subdivisions and sum over the first offset cost $X^{o(1)}$, and the shift ranges over a fixed finite set. Thus the upper band costs $X^{7/12+o(1)}$, absorbed by $X^{b+o(1)}$.

## Why a different pair estimate alone cannot remove the lower band

For any fixed nonzero shift $h$, count $m\in[1,X]$ for which $p^2\mid m$ and $q^2\mid m+h$ with primes $p,q\in(P,2P]$, $P=X^{1/5}$. For large $X$, necessarily $p\ne q$. Each ordered prime pair contributes one residue class modulo $p^2q^2$ and hence $X/(p^2q^2)+O(1)$ starts. The prime number theorem gives total incidence count of order $XP^{-2}/(\log P)^2$; the total rounding error $O(P^2/(\log P)^2)$ is smaller. Each start is counted at most four times: three distinct prime squares with primes above $P$ have product greater than $X+|h|$. Thus the count of actual starts is of order $X^{3/5}/(\log X)^2$ already in a single thin band in the middle of the triple range. No improvement below exponent $3/5$ can follow from bounding that pair event alone.

Three such moduli have product of squares of size $X^{6/5}$, so simply rounding one class per ordered triple loses the desired power. The literature checked here concerns fixed-shift pairs or full squarefree correlations ([Reuss](https://arxiv.org/abs/1212.3150), [Tsang](https://doi.org/10.1112/S0025579300011049)); that is not by itself an estimate for the three restricted square-divisor events. I did not establish the required triple count. The [exact problem](https://www.erdosproblems.com/208) concerns worst-case gaps, not this count.

## Exact checks

Run the Python block with Python 3. It checks the band reduction and exponent inequalities using rational arithmetic.

~~~python
from fractions import Fraction as F
from itertools import combinations_with_replacement

tested = residual = 0
for a in (F(41, 100), F(5, 12)):
    b, u = 1 - a, 1 - 2*a
    assert u >= a/3 and b/3 < a/2
    den = 72
    for k in range(2, 6):
        for ns in combinations_with_replacement(range(1, int(den*a) + 1), k):
            if sum(ns) <= den*a:
                continue
            subs = {0}
            for n in ns:
                subs |= {s+n for s in subs}
            tested += 1
            if any(den*a <= s <= den*b for s in subs):
                continue
            v = [F(n, den) for n in ns if n > den*u]
            small = F(sum(n for n in ns if n <= den*u), den)
            assert v and all(small + t < a for t in v)
            allowed = sum(b/3 < t < a/2 or b/2 < t for t in v)
            assert len(v) - allowed <= 3
            residual += 1
assert residual > 0
for n in range(1001):
    psi = F(n, 1000)
    assert min(psi, 2 - 2*psi)/2 + F(9, 8)*psi*(1-psi) <= F(7, 12)
print(f"{tested} extraction cases ({residual} residual); 1001 exponent checks")
~~~
