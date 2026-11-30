# Screening Erdős #1109: auditing the square-sieve cluster bound

**An unconditional refinement of a secondary factor, not a solution or a priority claim.** For the [Erdős–Sárközy squarefree-sumset problem](https://www.erdosproblems.com/1109), write $f(N)$ for the maximum size of $A\subseteq[1,N]$ with $A+A$ squarefree, including diagonals. The argument below gives, with an absolute constant $C$ and for sufficiently large $N$,
~~~math
 f(N)\le N^{11/15}\exp\left(C\frac{\log N}{\log\log N}\right).
~~~
This retains the exponent $11/15$ and tightens the secondary factor in [Konyagin, Theorem 1](https://doi.org/10.1070/IM2004v068n03ABEH000486), as quoted also by [van Doorn–Tao, Section 1.3](https://arxiv.org/abs/2512.01087). It does not get near the conjectured subpolynomial scale.

## What the elliptic input counts

Take four distinct prime-square denominators $p_i^2$ with $p_i\le X$, and fractions $a_i/p_i^2$ in increasing order, with $0<a_i<p_i^2$. Define their positive integer minors $\Delta_{ij}=a_jp_i^2-a_ip_j^2$ for $i<j$. They satisfy
~~~math
 p_i^2\Delta_{jk}-p_j^2\Delta_{ik}+p_k^2\Delta_{ij}=0,\qquad
 \Delta_{12}\Delta_{34}+\Delta_{14}\Delta_{23}
 =\Delta_{13}\Delta_{24}.
~~~
For fixed nonzero minors, the proof of the [Bombieri–Zannier corollary, pp. 443–444](https://www.mathnet.ru/links/397dad0d46b926d68f0d110ee7f9e7cf/im483_eng.pdf) has two cases. The degenerate case allows at most one tuple of distinct primes. Otherwise, assuming at least two tuples exist, it injects prime tuples into rational points on one nonsingular curve with full rational two-torsion, with both the curve height and the point heights bounded by absolute powers of $X$. The coefficient-height step uses primitivity of the cross product of two squared-prime triples up to an integer multiplier: the primitive coefficient vector is obtained by dividing that product by its content. Permuting the indices to put primes in increasing order costs at most $4!$, allowing the paper's stated indexing convention.

The point count can therefore use [Naccarato, Theorem 1.1](https://arxiv.org/abs/2105.04032): enlarge the height threshold to $B=X^{C_0}$ with an absolute $C_0$ so that $B\ge(eH(E))^{c_0}$, as required uniformly across the curves. This gives at most
~~~math
 \exp\left(O\left(\frac{\log X}{\log\log X}\right)\right)
~~~
prime tuples **per fixed minor vector**. In the reduction the point height is the usual Weil height of the rational Weierstrass $x$-coordinate, the one counted by Naccarato. Given the primes and minors, the numerators are unique: reducing the equation for $\Delta_{12}$ modulo $p_1^2$ fixes $a_1$ in its specified interval, and the remaining equations then fix every $a_j$.

## What still costs a power

For $1\le Y\le X^2$ bound the number of clusters with every $\Delta_{ij}\le Y$. The two positive products $U=\Delta_{12}\Delta_{34}$ and $V=\Delta_{14}\Delta_{23}$ have $O(Y^4)$ possible pairs, because $U+V=\Delta_{13}\Delta_{24}\le Y^2$. Once $U,V$ are fixed there are at most $\tau(U)\tau(V)\tau(U+V)$ choices of the six minors. The standard divisor bound for arguments at most $Y^2\le X^4$ makes this $\exp(O(\log X/\log\log X))$. Combining with the elliptic estimate proves that the number of clusters is at most
~~~math
 Y^4\exp\left(O\left(\frac{\log X}{\log\log X}\right)\right).
~~~
Thus the elliptic substitution changes only the subpower factor. The [Erdős Problem a Day report](https://www.erdosproblemaday.com/day/1109-squarefree-sumset) discusses $8/11$ if the cluster power could be lowered to three and flags the substitution step for checking. The substitution itself is legitimate at the fixed-minors step, but does not supply that missing power saving in the collection of minor vectors.

## Transfer to squarefree sumsets

Put $Y=X^{1/4}\exp(-K\log X/\log\log X)$ with a sufficiently large absolute $K$. For large $X$, the cluster count is $o(X/\log X)$. Remove one prime from each bad cluster; the primes left still number $\gg X/\log X$. List all fractions $a/p^2$ with $0<a<p^2$ for these primes. They are distinct even allowing imprimitive numerators, as their reduced denominators for a given prime can only be $p$ or $p^2$. Any four of them in an interval of length $Y/X^4$ have distinct primes (same-prime fractions are at least $1/X^2$ apart), and every minor at most $Y$, which is impossible. Splitting the sorted fractions into three lists by index modulo three therefore gives spacing at least $Y/X^4$ in each list. This holds on the circle too: the wraparound gap is at least $2/X^2$.

For $A$ with $n$ marks and no square divisor of a sum, the occupied residues modulo each $p^2$ number at most $p^2/2$. This follows by pairing opposite residues, with self-opposite classes forbidden by the diagonal. For $F(\alpha)=\sum_{a\in A}e^{2\pi i\alpha a}$, discrete Parseval and Cauchy–Schwarz give
~~~math
 \sum_{j=1}^{p^2-1}|F(j/p^2)|^2\ge n^2 .
~~~
Summing over the retained primes and applying [Montgomery–Vaughan's additive large sieve](https://doi.org/10.1112/S0025579300004708) on the three lists gives $n^2 X/\log X\ll(N+X^4/Y)n$. Set $X=N^{4/15}$ and absorb the logarithm into the subpower factor. This proves the displayed refinement.

In the same deletion-and-spacing argument, if an independent result gave $Y^\kappa X^{o(1)}$ clusters uniformly with $\kappa>1$, choosing $Y=X^{1/\kappa-o(1)}$ and balancing $X^{4-1/\kappa}$ with $N$ would give exponent $1-1/(4-1/\kappa)$. In particular $\kappa=3$ gives $8/11$, not a route to subpolynomial growth by itself. [Baier's recent Theorem 3](https://arxiv.org/abs/2603.25814) treats a restricted class of auxiliary rational centers for the square-modulus sieve, not this uniform bad-cluster count. It cannot simply be plugged in for the missing estimate.

## Exact bookkeeping check

~~~python
from fractions import Fraction as F
from itertools import combinations

rows = 0
for primes in ((2, 3, 5, 7), (3, 5, 7, 11)):
    # Consecutive numerators are enough for this determinant identity check.
    for j in range(1, min(p*p for p in primes)-1):
        a = [j+(i % 2) for i in range(4)]
        p2 = [p*p for p in primes]
        pairs = sorted(zip(p2, a), key=lambda item: F(item[1], item[0]))
        d = {(i, k): pairs[k][1]*pairs[i][0]-pairs[i][1]*pairs[k][0]
             for i, k in combinations(range(4), 2)}
        assert all(v > 0 for v in d.values())
        for i, k, l in combinations(range(4), 3):
            assert pairs[i][0]*d[k,l]-pairs[k][0]*d[i,l]+pairs[l][0]*d[i,k] == 0
        assert d[0,1]*d[2,3]+d[0,3]*d[1,2] == d[0,2]*d[1,3]
        rows += 1

def exponent(k):
    return 1-1/(4-1/F(k))
assert exponent(4) == F(11,15)
assert exponent(3) == F(8,11)
print(rows)
~~~

This checks the determinant and exponent algebra, not either uniform sieve theorem. There is no reservation and no resolved conjecture here.
