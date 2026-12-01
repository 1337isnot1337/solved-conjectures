# Removing the exponents of two primes in an edge length

**Partial theorem.** Let $B$ be the complementary face to a direction $h$ of a square-valued presentation of dimension $d\ge2$. Fix distinct rational primes $p,q$ and let $m$ be the largest divisor of $h$ coprime to $pq$. Then

```math
\lvert B\rvert\le 16\tau(m).
```

In particular, if any edge is supported on two primes, the dimension is at most five, including presentations with repeated vertices. This bound is uniform in the two primes and both exponents. The argument uses one absolute-value estimate and one valuation, and applies to every edge.

Write $F(t)=\sqrt{t+h}+\sqrt t$ as in the [first divisor bound](README.md). If $j=v_p(F(t))$ and $e=v_p(h)$, the factorization gives

```math
4t=(F(t)-h/F(t))^2.
```

Consequently any fixed finite valuation $v_p(t)$ allows at most two possible exponents $j$. In detail, if $v_p(4t)$ is less than $e$, it equals $2\min(j,e-j)$. If it is at least $e$, necessarily $2j=e$. This includes $p=2$.

Orient the directions of $B$ positively and write $b=\min B$. Let $g$ be the least $p$-adic valuation among $b$ and these directions, with $v_p(0)=\infty$. If a direction $c$ attains $g$, remove it to form the face $A$, so that $B=A\cup(A+c)$. For each $t\in A$, both $t$ and $t+c$ are divisible by $p^g$, but they cannot both be divisible by $p^{g+1}$. For at least half the distinct $t\in A$ one also has $t\ge(\min A+\max A)/2$, by reflection. Pair each such upper-half value with $t+c$ and assign the pair to a side on which its endpoint has valuation $g$.

On each side all chosen endpoints lie in the upper half of that side's range. The associated divisors $F$ lie in one interval of endpoint ratio at most $\sqrt2$. There are at most two possible $p$-exponents and at most $\tau(m)$ values of the part coprime to $pq$. For fixed choices, distinct divisors differ by a power of $q$, so at most one lies in that interval. Each side receives at most $2\tau(m)$ pairs, giving $\lvert A\rvert\le8\tau(m)$ and the claimed bound for $B$.

If no direction attains $g$, then $g=v_p(b)$ is finite and every point of $B$ has valuation $g$. Apply the interval argument directly to its upper half, giving $\lvert B\rvert\le4\tau(m)$.

For $m=1$, a proper face has $2^{d-1}$ values. The same dimension bound holds for arbitrary presentations. Every three-dimensional square face has at least six distinct vertices. If its directions are all distinct, two give a four-element face and the third grows it by a factor of at least $3/2$. If two equal $u$, the first two give the progression of length three at spacing $u$. A third positive direction that overlaps this progression with its translate is either $u$ or $2u$, and both would give four squares in progression. Thus the two translates are disjoint. It follows that any four-dimensional face contains at least nine vertices by another growth step. At $d\ge6$, the pivot case would give a face $A$ of dimension at least four with at most eight vertices. The case with no pivot already has $\lvert B\rvert\le4$. Both are impossible. [Related face-size estimates and examples](https://arxiv.org/abs/2604.05459).
