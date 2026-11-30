# Screening Erdős #1109: the Plücker count really costs four powers

**Obstruction to one proof route, not a solution or a reservation.** In the [cluster audit](1109-cluster-audit.md) the exponent $11/15$ comes from counting positive minor vectors with each entry at most $Y$. A bound $Y^{3+o(1)}$ at that step would yield $8/11$, but cannot hold if one retains only the Plücker equation and even the primitivity condition. There are $\gg Y^4$ such vectors. The point is not a new rational-lattice counting theorem: the scale is consistent with [Schmidt's primitive lattice count and its refinements](https://arxiv.org/abs/2012.04508). The elementary box argument below keeps all six minors positive and comparable.

## Counting primitive minor vectors with positive coordinates

Let $T$ be a large integer. Choose an integer matrix with four rows $(u_i,v_i)$ independently from boxes
~~~math
 10T\le u_i\lt 11T,\qquad 30iT\le v_i\lt (30i+1)T,\qquad 1\le i\le4.
~~~
The slopes $v_i/u_i$ strictly increase with $i$. All six row minors $d_{ij}=u_i v_j-u_j v_i$ are positive and of order $T^2$ with absolute constants; in particular the top determinant $D=d_{12}$ is bounded below by a positive constant times $T^2$. The $T^8$ matrices give minor vectors satisfying
~~~math
 d_{12}d_{34}+d_{14}d_{23}=d_{13}d_{24}.
~~~

A positive proportion of these matrices have primitive minor vector. First require $\gcd(u_1,v_1)=1$. For a prime $p$ the proportion of first rows with both coordinates divisible by $p$ is at most $(1/p+1/T)^2$. The union bound over $p\le121T$ is at most $\sum_{n\ge2}n^{-2}+O((\log T)/T)$, strictly below one for large $T$. Now fix such a first row and any second row. Any prime dividing all six minors divides $D$. For each prime $p\mid D$ and either $i=3$ or $4$, the condition $p\mid d_{1i}$ cuts out one class in one coordinate once the other is fixed, since at least one of $u_1,v_1$ is invertible modulo $p$. Its probability is at most $1/p+1/T$. The rows are independent, so the chance that both $d_{13}$ and $d_{14}$ vanish modulo that prime is at most $(1/p+1/T)^2$. The sum over divisors of $D$ is bounded by $\sum_{n\ge2}n^{-2}+O((\log T)/T)$, using that $D=O(T^2)$ has $O(\log T)$ distinct prime divisors. Thus a fixed positive proportion of choices for rows three and four have no common prime divisor of all the minors, uniformly in the top two rows.

For any such matrix its two columns generate the full integer lattice of their real span. Indeed, by Smith normal form the index of the generated lattice in the saturated one is the greatest common divisor of its maximal minors, which is one. If two counted matrices have the same minor vector then their column exterior products coincide, fixing the oriented plane; their bases differ by right multiplication by an integer matrix of determinant one. The entries of this change-of-basis matrix are bounded by an absolute constant: invert the top two rows of the first matrix and multiply by the top two rows of the second. Each numerator in this formula is $O(T^2)$ and the determinant of the inverted matrix is $\gg T^2$. Thus each minor vector has $O(1)$ counted matrices. There are $\gg T^8$ distinct positive primitive vectors with each entry $O(T^2)$, and choosing $T$ a sufficiently small constant times $\sqrt Y$ proves the claim.

## Implication for the square sieve

This excludes a saving from just recounting all positive solutions of the Plücker equation, even if one restricts to primitive vectors. It gives no lower bound on the number of bad prime-square clusters: our lattice planes are not required to contain a vector of four distinct prime squares. A saving would need to count planes with that arithmetic condition, to retain spacing without first counting every bad cluster, or to use other information in the original sumset. The result leaves the subpolynomial conjecture open.

## Small exact check

~~~python
from collections import Counter
from itertools import combinations, product
from math import gcd

for T in (2, 3, 4):
    options = [
        tuple(product(range(10*T, 11*T), range(30*i*T, (30*i+1)*T)))
        for i in range(1, 5)
    ]
    seen = Counter()
    for rows in product(*options):
        d = tuple(rows[i][0]*rows[j][1]-rows[j][0]*rows[i][1]
                  for i, j in combinations(range(4), 2))
        assert min(d) >= 199*T*T and max(d) <= 1400*T*T
        assert d[0]*d[5]+d[2]*d[3] == d[1]*d[4]
        if gcd(*d) == 1:
            seen[d] += 1
    assert seen
    assert max(seen.values()) <= 100
    print(T, sum(seen.values()), len(seen), max(seen.values()))
~~~

These checks illustrate the box construction and do not test prime-square clusters.
