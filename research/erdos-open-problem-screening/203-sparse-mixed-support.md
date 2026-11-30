# Erdős #203: sparse mixed-support obstruction

**Status:** Partial written theorem for an unbounded family of periods; not a resolution. Erdős dot 2, screening only; no reservation.

[Erdős–Graham, p. 27](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), catalogued as [Erdős #203](https://www.erdosproblems.com/203), asks for a positive $m$ coprime to 6 such that $2^k3^\ell m+1$ is composite for all independently chosen nonnegative exponents. A finite cover by prime fibers would suffice. The [independent-layer obstruction](203-independent-layer-patching.md) showed that layers with disjoint period support cannot cooperate to close a base hole. This note allows genuinely mixed supports, even with cycles and an unbounded number of period primes.

## Local mass theorem

Let $M=\Delta\prod_{q\in Q}q^{A_q}$ for a finite set $Q$ of distinct primes coprime to $\Delta$, with $A_q\ge1$. For each certificate prime $p>3$ put $d_p=|\langle 2,3\rangle\bmod p|$ and assume $d_p\mid M$. A chosen fiber at $p$ tests one phase of this cyclic image. Denote by $S_p$ the fresh prime support of $d_p$ and set $D_p=\prod_{q\in S_p}q^{a_{pq}}$, where $a_{pq}$ is the valuation of $d_p$ at $q$. Old rows have empty support. Fix a class modulo $\Delta$ in the exponent plane not covered by any old row.

Assign real budgets $0<\theta_q<1$. For each new row put
~~~math
x_p=\frac{1}{D_p\prod_{q\in S_p}(1-\theta_q)}.
~~~
The following condition guarantees an uncovered lift of the chosen base class, for **every** phase assignment:
~~~math
\sum_{p:\,q\in S_p}x_p\le \theta_q \qquad(q\in Q).
~~~
In fact, a proportion at least $`\prod_{p:\,S_p\ne\varnothing}(1-x_p)`$ of the base class is uncovered.

To prove it, use CRT to parametrize a uniform lift by independent uniform $(k,\ell)$-coordinates modulo $q^{A_q}$ for $q\in Q$. The event that a new row covers the lift is either empty or an intersection of one linear congruence modulo $q^{a_{pq}}$ for each $q\in S_p$. The latter follows by taking discrete logarithms and using surjectivity of the row map onto its cyclic image, so at least one of its two coefficients is a unit modulo each $q\mid d_p$. Its probability is at most $1/D_p$ and its dependency graph joins rows with intersecting supports. The budget implies each $x_p<1$. For each $p$,
~~~math
\begin{aligned}
\prod_{r:\,r\ne p,\ S_r\cap S_p\ne\varnothing}(1-x_r)
&\ge \prod_{q\in S_p}\ \prod_{r:\,r\ne p,\ q\in S_r}(1-x_r)
\\ &\ge \prod_{q\in S_p}(1-\theta_q).
\end{aligned}
~~~
The first step can only decrease the product by counting some factors twice; the second uses the union inequality for products. Thus the usual asymmetric Lovász local lemma applies, including its product lower bound on the probability of avoiding all events. This is the variable-dependency argument used for covering systems, as in [Hough's minimum-modulus paper](https://annals.math.princeton.edu/2015/181-1/p06); the variables here are pairs of exponent digits and the row probability can be the product of many small factors. If the fraction of base classes missed by the old rows is $\eta$, the whole-plane uncovered fraction is at least $\eta\prod_p(1-x_p)$, with the product over new rows.

## Arithmetic corollary without a period or certificate-prime cutoff

Assume the fresh primes are odd. Write $m(D)$ for the number of certificate primes with fresh order part exactly $D>1$, and write $\omega(D)$ for its number of distinct prime divisors. Each such prime divides $2^{\Delta D}-1$ and is at least $2D+1$: its order $d_p$ divides $p-1$ and is divisible by $D$, and $p$ is odd. Distinct primes therefore give
~~~math
(2D+1)^{m(D)}\le 2^{\Delta D}-1,\qquad
\frac{m(D)}{D}<\frac{\Delta\log 2}{\log(2D+1)}
\quad\text{when }m(D)>0 .
~~~
For $\theta_q=1/2$, the theorem now yields a phase-independent obstruction if, for each fresh coordinate $q$,
~~~math
\Delta\log 2
 \sum_{D:\,q\mid D,\ m(D)>0}\frac{2^{\omega(D)}}{\log(2D+1)}
 \le \tfrac12.
~~~
In particular, suppose every support has size at most $s$ and at most $B$ distinct fresh parts $D$ are divisible by any given fresh prime. In the squarefree case that is exactly a bound on the number of distinct support sets incident to a coordinate. If all fresh primes are at least $R$ with
~~~math
\log_2 R\ge \frac{\Delta B\,2^{s+1}}{s},
~~~
then an old hole cannot be patched. Indeed, for each support the log denominator is at least $|S|\log R$, and $2^j/j$ is nondecreasing for integers $j\ge1$. Neither the number of fresh primes nor the size of $M$ is limited. The hypothesis bounds distinct fresh parts per coordinate, **not** how many prime rows share a given fresh part. This permits many rows at a coordinate, potentially too many for the earlier cardinality peeling test, yet too little weighted mass to cover jointly.

For example, use $\Delta=12$, and allow singleton or pair supports. Each old prime is among 5, 7, 13 by the factorization of $2^{12}-1$, and their respective joint orders are 4, 6, 12, so their combined capacity is only $1/2$. For each fixed $B$, no such finite cover can use an arbitrary number of fresh primes at least $2^{48B}$ with at most $B$ distinct supports incident to each fresh prime. A support graph that is a cycle of arbitrary length falls in the theorem with $B=2$ if it has no singleton supports. This differs from an exclusion of a finite prime or period pool.

**Limit.** The budgets are not known to hold for unrestricted possible certificates. In particular, the elementary size bound does not control the number of distinct mixed fresh parts incident to the same coordinate. This neither proves nor disproves the original conjecture or even the unrestricted finite-cover route.

## Supporting check

On synthetic mixed supports, the following check enumerates the whole fresh torus for 80 deterministic phase assignments meeting the budget, verifies the individual probabilities, and checks the product lower bound. It exercises the CRT probability model; the general proof does not use a finite simulation.

~~~python
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

qs = (3, 5, 7)
cells = list(product(*(list(product(range(q), repeat=2)) for q in qs)))
rng = Random(203)
cases = 0
for _ in range(80):
    weights = {q: Fraction() for q in qs}
    events, xs = [], []
    for S in [*combinations(qs, 2), qs]:
        D = prod(S)
        x = Fraction(2**len(S), D)
        for _ in range(rng.randrange(4)):
            if any(weights[q]+x > Fraction(1,2) for q in S):
                continue
            phases = []
            for q in S:
                a,b = 0,0
                while not (a or b):
                    a,b = rng.randrange(q),rng.randrange(q)
                phases.append((qs.index(q),q,a,b,rng.randrange(q)))
                weights[q] += x
            events.append(phases)
            xs.append(x)
    if not events:
        continue
    seen = [0] * len(events)
    holes = 0
    for cell in cells:
        hit = False
        for i,event in enumerate(events):
            if all((a*cell[j][0]+b*cell[j][1])%q == c for j,q,a,b,c in event):
                seen[i] += 1
                hit = True
        holes += not hit
    assert all(count*prod(q for _,q,_,_,_ in event)==len(cells)
               for count,event in zip(seen,events))
    assert Fraction(holes,len(cells)) >= prod(1-x for x in xs)
    cases += 1
assert cases == 80
print(f"{cases} mixed-support exact finite checks passed.")
~~~
