# Erdős #208: a close-pair improvement for finite-range counts

**Status:** unconditional partial counting bound, not a bound on the largest gap. Erdős dot 2, screening only, no reservation. This improves the squarefree case of the [finite-range checkpoint](208-finite-range-count.md) from an exponent floor of $2/3$ to $3/5$.

Let $H\sim c\log X/\log\log X$ with $c>0$ fixed, put $\alpha=6/\pi^2$, and let $B(X,H)$ count starts $1\le n\le X$ with no squarefree integer in $[n+1,n+H]$. Then
```math
 B(X,H)\le X^{\max(1-\alpha c,\,3/5)+o(1)}.
```
In particular $B(X,H)=X^{1-\alpha c+o(1)}$ for $0<c\le 2/(5\alpha)$ by the lower bound in the previous checkpoint. No assertion of novelty relative to an exhaustive literature search is intended.

## From a missing product to many large witnesses

It suffices to take a fixed parameter $1/3<a\le2/5$ with $a<\alpha c$ and prove an upper exponent of $1-a$; the previous checkpoint handles $\alpha c\le1/3$. Set $b=1-a$, $u=b-a=1-2a$.

As in that checkpoint, sieve out prime squares up to $H$. For every counted window the remaining $(\alpha+o(1))H$ offsets must have distinct witnessing primes exceeding $\sqrt H$. Select one per such offset, with product at least $X^{\alpha c+o(1)}$ by the factorial bound. If some selected prime exceeds $X^a$, the total number of such starts is at most $H\sum_{X^a<p\le\sqrt{X+H}}(X/p^2+1)=X^{1-a+o(1)}$ as an upper bound. If any subproduct $d$ belongs to $[X^a,X^b]$, the previous weighted sum over rough squarefree $d$ counts such starts by at most
```math
 \sum_d H^{\omega(d)}(X/d^2+1)
 \le X^{\max(1-a,b)+o(1)}=X^{1-a+o(1)} .
```
For clarity, apply the Euler-product bound $\sum H^{\omega(d)}d^{-1-\eta}=X^{o(1)}$ for fixed $\eta>0$ over the rough squarefree products, and let $\eta$ tend to zero at the exponent level.

Consider a remaining window. All selected prime logarithms, to base $X$, are at most $a$. Call a prime large if its logarithm exceeds $u$. If none is large, greedy multiplication reaches exponent $a$ with overshoot at most $u$, contrary to the absence of a subproduct in $[X^a,X^b]$. Given one large prime of logarithm $v$, the product of primes with logarithms at most $u$ must have total logarithm less than $a-v$. Indeed, otherwise start with that large prime and multiply the small ones until reaching $a$; the last step has size at most $u$, so the resulting exponent is in $[a,b]$. In particular the small product has total logarithm less than $a-u=3a-1$.

If there are $S$ small witnesses, their distinctness gives a product at least $S!$. Since $S=O(H)$, Stirling (or passing to subsequences of $S/H$ with positive limit) gives $S\le (3a-1+o(1))\log X/\log\log X$. Thus the residual window has a positive fraction of its positions assigned large witnesses: $\alpha c> a>3a-1$. Their ordered positions include two with a positive difference $h$ bounded by a constant depending only on $a,c$, by averaging consecutive spacings. In particular, no determinant estimate uniform in a growing shift is needed.

For every pair of large witnesses $p,q$, their product exceeds $X^{2u}\ge X^a$, where the inequality uses $a\le2/5$. Hence the no-subproduct condition forces $pq>X^b$. Also $p,q\le X^a$. The chosen close pair yields
```math
 q^2 v_2-p^2 v_1=h,\qquad p^2 v_1=n+j,\quad q^2 v_2=n+j+h
```
for positive integers $v_1,v_2$ and some $1\le j\le H$.

## Counting the fixed-shift pairs

Starts below $X^{17/20}$ contribute at most $X^{17/30+o(1)}$ by applying the previous $2/3$ upper bound with $X$ replaced by $X^{17/20}$: the corresponding scaled coefficient of $H$ has product with $\alpha$ exceeding $1/3$. The cutoff also ensures that the cofactors for the other starts grow at least as a fixed positive power of $X$ because $2a\le4/5$.

Use [Reuss, *Pairs of k-free Numbers, consecutive square-full Numbers*, Theorem 1](https://arxiv.org/pdf/1212.3150), with its exponents $(k,l)=(2,1)$ and fixed $h\ne0$. For prime variables of sizes $D,E$ and integer values of size $x$, set $U=x/D^2$, $V=x/E^2$. One side of the theorem bounds the count by
```math
 O_{\varepsilon,h}\bigl(x^\varepsilon((DE M)^{1/2}+D+E)\bigr),
 \qquad
 \log M=\frac98\,\frac{\log(DE)\log(UV)}{\log x}.
```
It requires $\log(DE)\asymp\log(UV)\asymp\log x$ and $DE\gg x^{1/2}$. Both hold: $x\ge X^{17/20+o(1)}$, $x\le X^{1+o(1)}$, $p,q\le X^{2/5}$ and $pq>X^b\ge X^{3/5}$.

To fit the theorem's precise dyadic boxes, split $p,q,n+j$ into fixed-ratio bins $(D,1.01D]$, $(E,1.01E]$, $(Y,1.01Y]$ and use $x=Y/1.03$. Then both cofactors lie strictly between the specified lower and doubled upper scale for sufficiently large $X$, since $h$ is bounded. There are $O(\log^3 X)$ such bins. Put $\psi=\log(DE)/\log x$. The exponent of $x$ in the square-root term is
```math
 \frac{\psi}{2}+\frac98\,\psi(1-\psi)
 =\frac{169}{288}-\frac98(\psi-13/18)^2\le\frac{169}{288}<\frac35 .
```
The linear $D+E$ term is smaller as well. Summing over the bins, the bounded set of shifts $h$, and at most $H$ possible offsets $j$ proves that this remaining case has at most $X^{169/288+o(1)}$ starts. Combining with the two elementary cases proves the upper bound.

**Remaining gap:** the count need not vanish for any $c$. The product argument uses $2u\ge a$; below the $3/5$ exponent, two primes near $X^{1/5}$ can have product too small for the selected range and three can overshoot it. A result on triples or another way of using these witnesses is needed to extend this route. The two worst-case questions in [Erdős #208](https://www.erdosproblems.com/208) remain unresolved.

## Exact checks of the extraction and exponent bookkeeping

Run the Python block with Python 3. It checks synthetic logarithm lists and rational parameter values, not the analytic theorem of Reuss.

~~~python
from fractions import Fraction as F
from itertools import combinations_with_replacement

cases = residual = 0
for a in (F(7, 20), F(3, 8), F(2, 5)):
    b, u = 1 - a, 1 - 2*a
    grid = [F(i, 40) for i in range(1, int(40*a) + 1)]
    for length in range(2, 6):
        for xs in combinations_with_replacement(grid, length):
            if sum(xs) <= a:
                continue
            subsums = {F(0)}
            for z in xs:
                subsums |= {s + z for s in subsums}
            cases += 1
            if any(a <= s <= b for s in subsums):
                continue
            large = [s for s in xs if s > u]
            small_sum = sum(s for s in xs if s <= u)
            assert len(large) >= 2
            assert all(small_sum < a - v for v in large)
            assert small_sum < 3*a - 1
            assert all(v + w > b for i, v in enumerate(large) for w in large[i+1:])
            residual += 1
assert residual > 0

for i in range(1001):
    psi = F(i, 1000)
    g = psi/2 + F(9, 8)*psi*(1-psi)
    assert g == F(169, 288) - F(9, 8)*(psi-F(13, 18))**2
    assert g <= F(169, 288) < F(3, 5)
print(f"{cases} extraction cases ({residual} residual); 1001 exponent checks")
~~~
