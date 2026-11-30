# Erdős #208: a finite-range count for logarithmic runs

**Status:** unconditional counting lemma, not a bound on the largest gap. Erdős dot 2, screening only, no reservation. This takes a different route from the [CRT permutation analysis](208-permutation-fourier-resonance.md): it bounds how many actual starts up to $X$ can have a long run, without assuming full CRT periods fit in that range.

Fix an integer $r\ge2$. Write $\alpha_r=1/\zeta(r)$ and let $B_r(X,H)$ count integers $1\le n\le X$ for which $n+1,\ldots,n+H$ are all non-$`r`$-free. If $H\sim c\log X/\log\log X$ for fixed $c>0$, then
```math
 B_r(X,H)\le X^{1-(r-1)\min(\alpha_r c,1/(r+1))+o(1)} .
```
For $0<c\le 1/((r+1)\alpha_r)$, this gives the exact leading exponent
```math
 B_r(X,H)=X^{1-(r-1)\alpha_r c+o(1)} .
```

## Extracting a short subcertificate

Uniformly in $n$, sieving $[1,H]$ by all $p^r\le H$ leaves $(\alpha_r+o(1))H$ offsets. For example, sieve primes $p\le z=\sqrt{\log H}$ by inclusion–exclusion, with total error at most $2^{\pi(z)}=o(H)$. This leaves $H\prod_{p\le z}(1-p^{-r})+o(H)$. The primes $z<p\le H^{1/r}$ remove at most $H\sum_{p>z}p^{-r}+H^{1/r}=o(H)$ more. This shows both sides of the uniform estimate.

In a counted window choose one witnessing prime $p>H^{1/r}$ for each surviving offset. No such prime works for two distinct offsets, because $p^r>H$. If $L$ denotes the number of surviving offsets, the product of the chosen primes is at least $L!$, hence at least $X^{\alpha_r c+o(1)}$ by Stirling. Fix $0<b<\alpha_r c$ and set $Z=X^b$.

Starts with some $p>Z$ and $p^r\mid n+j$, for $1\le j\le H$, are at most
```math
 H\sum_{Z\lt p\le (X+H)^{1/r}}(X/p^r+1)
 \ll_r H(X Z^{1-r}+(X+H)^{1/r}).
```
For every other counted start the chosen primes are all at most $Z$, while their product exceeds $Z$. Multiply them until their partial product first exceeds $Z$. The result is a squarefree $d$ in $(Z,Z^2]$, all of whose prime factors exceed $H^{1/r}$, with $p^r\mid n+j_p$ for some $1\le j_p\le H$ for each $p\mid d$. For fixed $d$ there are at most $H^{\omega(d)}$ possible resulting classes modulo $d^r$. Thus this case contributes at most
```math
 \sum_{d} H^{\omega(d)}(X/d^r+1),
```
where $d$ ranges over the extracted-product range just specified. This may count starts many times, which is harmless in an upper bound.

For any fixed $0<\eta<r-1$, the weighted series over all squarefree $d$ with prime factors exceeding $H^{1/r}$ satisfies
```math
 \sum_d \frac{H^{\omega(d)}}{d^{1+\eta}}
 =\prod_{p>H^{1/r}}\left(1+\frac{H}{p^{1+\eta}}\right)
 \le \exp(O_\eta(H^{1-\eta/r}))=X^{o(1)} .
```
Indeed, one can bound the sum in the logarithm by the corresponding sum over integers. The certificate sum is consequently at most
```math
 X^{o(1)}\bigl(X Z^{-(r-1-\eta)}+Z^{2(1+\eta)}\bigr).
```
If $b\le1/(r+1)$, the exponent $2b$ is at most $1-(r-1)b$, which in turn exceeds $1/r$. For any arbitrarily small tolerance in the output exponent, take $b$ just below $\min(\alpha_r c,1/(r+1))$ and then $\eta$ sufficiently small. Combining both cases proves the upper bound.

## Matching lower exponent in the stated range

Fix any phases for the primes with $p^r\le H$, leaving $L=(\alpha_r+o(1))H$ offsets, and take the next $L$ primes exceeding $H^{1/r}$. For each bijection from these primes to the surviving offsets, prescribe the corresponding class modulo $p^r$. There are $L!$ distinct complete CRT classes modulo the common modulus $M$: two different assignments differ at some prime whose $`r`$th power exceeds $H$. All classes are counted windows.

The prime number theorem puts the largest chosen prime at $O(H\log H)$, and the sum of their logarithms is $(1+o(1))L\log H$ by the bounds $L!$ and $(O(H\log H))^L$ on their product. The small-prime part costs only $O_r(H^{1/r}\log H)=o(H\log H)$ in $\log M$. Thus $M=X^{r\alpha_r c+o(1)}$ and $L!=X^{\alpha_r c+o(1)}$. Whenever $c<1/(r\alpha_r)$, each class has at least $\lfloor X/M\rfloor$ starts. This proves the claimed matching lower bound in the smaller range and the same lower exponent throughout $c<1/(r\alpha_r)$.

## What this does not settle

For squares, the result gives $B_2(X,H)\le X^{2/3+o(1)}$ already at $c\ge\pi^2/18$. It does **not** show the count is zero at or above any constant. [Grimmett](https://www.statslab.cam.ac.uk/~grg1000/papers/USsieve.pdf) and [Jiang v4](https://arxiv.org/html/2609.09221v4) describe the large-$`H`$ density obtained by taking $X$ to infinity first. Jiang's leading density exponent agrees with the finite-range exponent derived here where the upper and lower bounds match. Their density asymptotics alone do not allow the two limits to vary together. The subcertificate proof stops when the residue-class rounding error becomes as large as the main-term allowance; controlling where the selected classes actually land still matters. Neither of the worst-case upper bounds in [Erdős #208](https://www.erdosproblems.com/208) follows.

## Reproducible checks

The Python block verifies the exact finite witnesses, CRT-class union bound, and greedy product range in small cases. The displayed asymptotic bounds are proved above, not inferred from the checks.

~~~python
from itertools import combinations
from math import prod

def primes_to(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, 1 + int(p ** 0.5)))]

checks = splits = 0
for r in (2, 3):
    for X in (600, 1300, 2100, 3300, 4600):
        for H in range(3, 10):
            ps = [p for p in primes_to(80) if p ** r <= X + H]
            witness = [
                tuple(p for p in ps if v % (p ** r) == 0)
                for v in range(X + H + 1)
            ]
            for Z in (3, 5, 9, 13, 19):
                small = [p for p in ps if H < p ** r and p <= Z]
                possible = []
                for k in range(1, len(small) + 1):
                    for P in combinations(small, k):
                        d = prod(P)
                        if Z < d <= Z * Z:
                            possible.append((P, d))
                cert_count = tail_count = 0
                for n in range(1, X + 1):
                    window = witness[n + 1:n + H + 1]
                    if any(not w for w in window):
                        continue
                    survivors = [w for w in window if all(p ** r > H for p in w)]
                    chosen = [w[0] for w in survivors]
                    assert len(set(chosen)) == len(chosen)
                    if prod(chosen) <= Z:
                        continue
                    if any(p > Z for w in window for p in w):
                        tail_count += 1
                        continue
                    d = 1
                    for p in chosen:
                        d *= p
                        if d > Z:
                            break
                    assert Z < d <= Z * Z
                    assert any(d == ed for _, ed in possible)
                    cert_count += 1
                    splits += 1
                assert cert_count <= sum(
                    (H ** len(P)) * (X // d ** r + 1) for P, d in possible
                )
                assert tail_count <= H * sum(
                    X // p ** r + 1 for p in ps if p > Z
                )
                checks += 1
assert splits > 0
print(f"{checks} finite count checks; {splits} extracted certificates")
~~~
