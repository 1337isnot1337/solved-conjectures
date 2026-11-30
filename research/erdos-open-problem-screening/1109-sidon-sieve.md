# Screening Erdős #1109: Sidon sets evade a truncated square sieve

**Screening checkpoint, not a reservation or a resolution.** [Erdős #1109](https://www.erdosproblems.com/1109) requires every pair sum, including doubles, to be squarefree. The [additive-energy restriction](1109-additive-energy.md) leaves sets of low additive energy. Imposing squarefreeness on every double and all the small prime-square tests on the remaining sums still allows polynomial-size sets with *minimum* additive energy.

## A low-energy obstruction

There is an absolute constant $c_0>0$ such that for all sufficiently large $N$ and any $y\ge2$ there is a Sidon set $A\subseteq[1,N]$ of size at least
~~~math
 c_0\sqrt N\,2^{-\pi(y)}
~~~
such that $2a$ is squarefree for every $a\in A$, and no sum in $A+A$ is divisible by $p^2$ for any prime $p\le y$. Here $\pi(y)$ counts primes up to $y$.

Start with a Sidon set $B$ in $[0,\lfloor N/8\rfloor]$ with $|B|\gg\sqrt N$, from the [Bose–Chowla construction](https://arxiv.org/abs/2104.12711) and a prime of size comparable to $\sqrt N$. With $T=\lfloor N/8\rfloor$, consider the marks $a=4(b+t)+1$ for $0\le t<T$. They all lie in $[1,N]$ and in the same class modulo four. Fix $b$. For each odd prime $p\le\sqrt N$ at most $T/p^2+1$ shifts make this mark divisible by $p^2$, since $4$ is invertible modulo $p^2$. The sum of $p^{-2}$ over odd primes is less than $1/2$, as can be seen by summing $n^{-2}$ over all integers $n\ge3$. The total of the additive errors is $O(\sqrt N)=o(T)$. Hence at least a fixed positive proportion of the shifts make the mark squarefree. Averaging over $t$ and deleting all nonsquarefree marks at the chosen shift leaves a Sidon set $A_0$ of size $\gg\sqrt N$. Every mark is odd, so all doubles are squarefree.

For each odd prime $p\le y$ independently choose one of each opposite pair of nonzero residues modulo $p^2$, by fair coin flips. Keep a mark of $A_0$ exactly when its residue is chosen for every such $p$. Individual marks never have residue zero, by squarefreeness, so each survives with probability $2^{1-\pi(y)}$. The resulting set never has a sum zero modulo $p^2$ for any of these primes. Modulo four all sums are two. An orientation with at least the expected size proves the assertion. Every such subset is still Sidon, so its ordered additive energy is exactly $2|A|^2-|A|$, the minimum at that cardinality.

For any fixed $0<c<1/(2\log2)$, take $y=c\log N\log\log N$. By the prime number theorem the resulting size is at least $N^{1/2-c\log2-o(1)}$. Thus the small-prime truncation cannot prove subpolynomial size even if it is supplemented by the strongest possible bound on ordinary additive energy and by full diagonal squarefreeness.

## Why one fourth-moment upgrade loses strength

Let $q=p^2$ for an odd prime, let $n=|A|$, and write $F(\alpha)=\sum_{a\in A}e^{2\pi i\alpha a}$. If $A+A$ avoids zero modulo $q$, the residue counts $m_r$ are supported on at most $(q-1)/2$ residues: nonzero opposite residues cannot both occur. Parseval and Cauchy–Schwarz yield
~~~math
 \sum_{j=1}^{q-1}|F(j/q)|^2\ge n^2,\qquad
 \sum_{j=1}^{q-1}|F(j/q)|^4\ge \frac{n^4}{q-1}.
~~~
The denominator cannot be dropped on the basis of this modular exclusion. Indeed, take one mark from every opposite residue pair, with independent unbiased orientations. At each nonzero frequency the real part of $F$ is $-1/2$ because the sum over all nonzero residues is $-1$. The imaginary part is a sum of $(q-1)/2$ independent signed sines. Expanding its fourth moment leaves only terms with every sign appearing an even number of times, so the expected fourth power is $O(q^2)$. The expected sum of fourth powers at nonzero frequencies is $O(q^3)$, exactly the order of $n^4/(q-1)$ for these sets. Some orientation therefore attains this order. This blocks the stronger local estimate one would want before trying to apply a large sieve to the convolution.

## Finite algebra checks

The script below checks the fourth-moment inequality without floating point by cyclic convolution and checks the survival averaging and Sidon invariant on translations of a small ruler. It does not test the asymptotic conjecture.

~~~python
from itertools import combinations_with_replacement, product
from math import isqrt

patterns = translations = 0
for q in (9, 25):
    n = (q-1)//2
    for bits in product((0, 1), repeat=n):
        A = [r if bits[r-1] else q-r for r in range(1, n+1)]
        counts = [0]*q
        for a, b in product(A, repeat=2):
            counts[(a+b) % q] += 1
        assert counts[0] == 0
        nonzero_fourth = q*sum(c*c for c in counts) - n**4
        assert (q-1)*nonzero_fourth >= n**4
        patterns += 1
for t in range(120):
    raw = [4*(b+t)+1 for b in (0, 1, 4, 9, 11)]
    B = [a for a in raw if all(a % (d*d) for d in range(2, isqrt(a)+1))]
    total = 0
    for bits in product((0, 1), repeat=4):
        residues = {r if bits[r-1] else 9-r for r in range(1, 5)}
        A = [a for a in B if a % 9 in residues]
        ss = [a+b for a, b in combinations_with_replacement(A, 2)]
        assert len(ss) == len(set(ss))
        assert all(s % 4 and s % 9 for s in ss)
        total += len(A)
    assert total == 8*len(B)
    translations += 1
print(patterns, translations)
~~~

The examples pass only the stated truncation: large prime squares may still divide off-diagonal sums. No lower bound for the true extremal function is claimed here.
