# Obstructions removable on one set of positive logarithmic density

For each odd prime $p$, the bad leading digits are the integers $1\le d<p$ for which $p\mid u_d$. The following removals take place **simultaneously** on a set of positive logarithmic density, at every exponent of every prime base. They can also be combined with avoiding all bad digits at any prescribed finite set of primes.

Fix a positive function $h$ with $\sum_{j\ge1}h(j)^{-2}<\infty$ and a constant $0<\epsilon<1$. On the indicated set, any prime divisor $p$ of $q_n$ has a leading digit $d$ subject to all three restrictions below.

1. The digit differs from $p-1$.
2. With $j=\min(d,p-1-d)\ge1$, one has $\log p\le h(j)$.
3. The prime's total weight satisfies $p\sum_{v\in B_p}1/v>(\log p)^{1-\epsilon}$.

For example, the second restriction holds with $h(j)=\sqrt j\log(2+j)$. The third removes *all* bad digits in a prime base whenever the displayed weighted count is sufficiently small.

**Proof.** For the first removal, the logarithmic weight at $p$ is $\log(p/(p-1))/\log p\ll1/(p\log p)$. This is summable over primes, by partial summation with Chebyshev's upper bound for the prime-counting function. Guan's question about this single removal had already been answered directly on MathOverflow. [Earlier argument](https://mathoverflow.net/a/372455)

For the second, the reflection identity $H_{p-1-d}\equiv H_d\pmod p$ for $d<p$ follows by pairing $i$ and $p-i$. Hence the indexed prime divides $u_j$. For fixed $j$, there are at most $O(j/h(j))$ prime divisors of $u_j$ whose logarithms exceed $h(j)$: their logarithms sum to at most $\log u_j=O(j)$. For each such prime there are at most two corresponding digits, each at least $j$, contributing a total logarithmic weight at most $2/(j h(j))$. Summing first in $p$ gives $O(h(j)^{-2})$ for this $j$.

Finally, for a prime failing restriction 3 the total weight of all its true bad digits is at most $1/(p(\log p)^\epsilon)$, which is again summable over primes by partial summation. The union of these three families has finite logarithmic weight. The [positive-density criterion for subfamilies](positive-density.md) proves their simultaneous removal, including any finite additional list. Primes with intermediate digits and larger weights are still possible.
