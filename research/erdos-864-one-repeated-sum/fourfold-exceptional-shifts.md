# Exceptional shifts for reflected near-extremal Sidon sets

**Partial result, not a solution to [Erdős #864](https://www.erdosproblems.com/864).** The earlier [Ruzsa argument](ruzsa-reflections.md) excludes every shift in the interior for one algebraic family. This note excludes almost every shift for **any** near-extremal integer Sidon set, without using a modular lifting, including after an adversarial small deletion. The exceptional shifts can still include the one used in a hypothetical counterexample.

## Result

Fix $0<\delta<1$. Let $B\subseteq[1,M]$ be Sidon, with $k=|B|$, and put
~~~math
 \Delta=\left|1-\frac{k}{\sqrt M}\right|+M^{-1/4}.
~~~
For sufficiently small $\Delta$ and sufficiently large $M$ (depending on $\delta$), there is a set $E_B$ of at most $C_\delta\Delta^2M$ integers in $[(-1+\delta)M,(3-\delta)M]$ with the following property. For every integer $s$ in that interval outside $E_B$ and every $B'\subseteq B$ obtained by removing at most $c_\delta\sqrt M$ marks, $s$ has an ordered representation $x+y+z-w=s$ with all four marks in $B'$. The constants depend only on $\delta$. The same exceptional set works for every deletion.

In particular, if $2M+1\le s\le(3-\delta)M$ is outside $E_B$, then $B'\cup(s-B')$ has **at least two** repeated unordered sums. A Sidon set with $k=\sqrt M+O(M^{1/4})$ has at most $O_\delta(\sqrt M)$ candidate shifts in this range, not necessarily zero.

## Fourier decomposition

Work on the integer line, with unit-circle Fourier transform and normalized Haar measure. Write $f=1_B$, $g=(k/M)1_{[1,M]}$, and $h=f-g$. For any real function $v$ let $\widetilde v(n)=v(-n)$; its transform is the complex conjugate. Let $`R=f*f*f*\widetilde f`$ and $`G=g*g*g*\widetilde g`$. Theorem 6.3 of [Ortega and Prendiville, *Extremal Sidon sets are Fourier uniform*](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1239.pdf) gives $`\|\widehat h\|_\infty\ll\sqrt{\Delta M}`$ on the full circle, not just at rational sample points. Abbreviate $\eta=\sqrt{\Delta}$.

Sidon uniqueness, including the diagonal pair sums, gives
~~~math
 \int|\widehat f|^4=2k^2-k.
~~~
Also $`\|\widehat g\|_\infty=k`$ and $`\|\widehat g\|_2^2=k^2/M=O(1)`$ by Parseval. Consequently $\int|\widehat g|^4\le k^4/M=O(M)$, and $\int|\widehat h|^4=O(M)$ by the triangle inequality in $L^4$.

Expand $R-G$ using $f=g+h$. All the mixed terms have inverse transforms bounded pointwise by $O(\eta M)$ in total. Indeed a term with one $h$ factor has Fourier $L^1$ norm at most
~~~math
 \|\widehat h\|_\infty\|\widehat g\|_\infty\|\widehat g\|_2^2.
~~~
Two $h$ factors cost at most $`\|\widehat h\|_\infty^2\|\widehat g\|_2^2=O(\eta^2 M)`$. Three $h$ factors cost at most
~~~math
 \|\widehat h\|_\infty
 \|\widehat h\|_4^2
 \|\widehat g\|_2=O(\eta M)
~~~
by Cauchy–Schwarz. Conjugation for a negative coordinate does not change any estimate. The only term without a uniform estimate at that scale is $`H=h*h*h*\widetilde h`$. Parseval gives
~~~math
 \sum_s |H(s)|^2=\int|\widehat h|^8
 \le \|\widehat h\|_\infty^4\int|\widehat h|^4
 \ll \Delta^2 M^3.
~~~
Keeping the mixed terms separate is what gives a squared rather than a first-power dependence on $\Delta$ in the counting bound.

For $s/M\in[-1+\delta,3-\delta]$, put $a=(s/M+1)/4$. Choosing each of $x/M,y/M,z/M$ within $\delta/32$ of $a$ puts $w/M=(x+y+z-s)/M$ within $3\delta/32$ of $1-a$. All four coordinates then lie in $(0,1)$, and there are $\gg_\delta M^3$ integer choices of the first three. Thus $G(s)\ge c_0(\delta) M$ for $\Delta$ small. Take $\Delta$ small enough that the mixed terms are in absolute value at most $c_0M/4$, and define $E_B$ by $|H(s)|\ge c_0M/4$ within the shift interval. The square-sum bound proves the claimed size, and $R(s)\ge c_0M/2$ elsewhere.

## Deletions and the reflected set

For a fixed negative mark $w$ and shift $s$, there are at most $2k$ representations: choose $x$ and then use at most two ordered pairs for the required $y+z$. For a fixed positive mark $x$, choose $y$. The prescribed difference $z-w$ is nonzero except for at most one $y$, and each nonzero difference has at most one ordered realization in a Sidon set. A zero difference has $k$ realizations. Fixing any positive mark therefore also leaves at most $2k$ representations. Removing $d$ marks destroys at most $8kd$ representations, uniformly in $s$. Choosing $c_\delta$ sufficiently small proves robustness without enlarging $E_B$.

If the two reflected copies are disjoint with $s\ge 2M+1$, a surviving representation yields $x+y=(s-z)+w<s$. The two pairs differ because the first lies entirely in the lower copy and the second contains an upper point. The sum $s$ also has at least two representations, from the two distinct reflection pairs available once $M$ is large.

## Check and limitation

The following integer-only regression enumerates small Sidon sets, including both odd and even shifts and diagonal representations. It checks the separated convolution terms exactly after multiplying by $M^4$, tests the per-mark bound, and verifies the two repeated sums directly. It does not test the asymptotic Fourier theorem or certify the complete conjecture.

~~~python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def four(a, b, c, d):
    out = Counter()
    for (i, u), (j, v), (l, w), (m, z) in product(
        a.items(), b.items(), c.items(), d.items()
    ):
        out[i + j + l - m] += u * v * w * z
    return out


tested = collisions = 0
for M in range(1, 10):
    for k in range(1, M + 1):
        for B in combinations(range(1, M + 1), k):
            pair = [a + b for a, b in combinations_with_replacement(B, 2)]
            if len(set(pair)) != len(pair):
                continue
            g = dict.fromkeys(range(1, M + 1), k)
            f = dict.fromkeys(B, M)
            h = {i: f.get(i, 0) - k for i in g}
            full, smooth, residue = four(f, f, f, f), four(g, g, g, g), four(h, h, h, h)
            mixed = Counter()
            for mask in range(1, 15):
                mixed.update(four(*(h if mask & (1 << j) else g for j in range(4))))
            assert all(
                full[s] == smooth[s] + residue[s] + mixed[s]
                for s in range(3 - M, 3 * M + 1)
            )
            for mark in B:
                for j in range(4):
                    counts = Counter(
                        a + b + c - d
                        for a, b, c, d in product(
                            *((mark,) if j == i else B for i in range(4))
                        )
                    )
                    assert max(counts.values(), default=0) <= 2 * k
            if k >= 2:
                for s in range(2 * M + 1, 3 * M + 1):
                    if full[s]:
                        A = tuple(B) + tuple(s - x for x in B)
                        reps = Counter(a + b for a, b in combinations_with_replacement(A, 2))
                        assert reps[s] == k
                        assert any(t < s and r >= 2 for t, r in reps.items())
                        collisions += 1
            tested += 1
print(tested, collisions)
~~~

A single absent interior value of $3B-B$ is enough for the reflected strategy to evade this count. An $L^2$ bound allows all of its exceptional mass to be concentrated at a chosen target, and the proof provides no uniform sign bound on $H(s)$. It also does not assume or prove that the lower half of every symmetric one-exception set is near-extremal as a Sidon set.
