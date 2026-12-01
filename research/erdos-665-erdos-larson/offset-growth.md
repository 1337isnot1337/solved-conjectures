# Three possible growth laws at fixed offsets

Write $Q(t)=t^2+t+1$, let $b(v)$ be the best minimum block size, and set $e(v)=\max(0,\sqrt v-b(v))$. For each positive integer $u$ define
```math
F(u)=\limsup_{t\to\infty}e(Q(t)+u).
```
The offset is fixed **before** taking this limit. Exactly one of the following alternatives holds.

1. If the Erdős–Larson conjecture is true, $F(u)$ is bounded uniformly in $u$.
2. If it is false but ordinary plane orders have bounded gaps, then $F(u)=\sqrt u+O(1)$.
3. If ordinary plane orders have unbounded gaps, $F(u)=\infty$ for every $u$.

Under the second alternative, let $D$ be the limsup of the wait from an integer to the next ordinary plane order, including a wait of zero at an order itself. Then
```math
\lceil\sqrt u\rceil+\tfrac32\ \le F(u)\le\lceil\sqrt u\rceil+D-\tfrac12.
```

In particular, a proof of $\liminf_{u\to\infty}F(u)/\sqrt u<1$ would prove the original conjecture. The second alternative also gives exact optima simultaneously at any prescribed finite set of offsets on arbitrarily long runs of consecutive $t$.

## A construction using exceptional lines only

Fix integers $1\le u\le i^2$. In **every** sufficiently large plane of order $q=t+i$, one can retain $Q(t)+u$ points with minimum block size $t+1-i$. Here the required size threshold may depend on $i,u$.

Put $\delta=i^2-u$. Choose the largest $m$ from $2$ through $2i$ for which $T=\binom{m-1}{2}\le\delta$. The remainder $E=\delta-T$ lies between zero and $2i$. Indeed the next triangular number exceeds $T$ by $m-1$ when $m<2i$. If $m=2i$, use $\delta\le i^2-1\le\binom{2i-1}{2}$ (also valid at $i=1$).

Choose $2i$ lines, of which $m$ pass through a common point, with no other triple intersection. This can be done by adding each remaining line away from the previous intersection points and the chosen center. Only finitely many pencils are forbidden at each step. Make $E$ selected lines empty and retain one private point on each of the other selected lines. Delete all other points on their union and retain everything outside it. The [exact hole count](exceptional-lines.md#an-exact-count) gives the desired displacement: the only contributions are $E$ empty lines and the concurrency contribution $T$. Every unselected line loses at most $2i$ points. A line avoiding all selected intersections and private points loses exactly $2i$, so the claimed minimum is attained.

Let $`i_*(t,u)`$ be the first $i\ge\lceil\sqrt u\rceil$ for which $t+i$ is a plane order. If ordinary gaps are bounded, then eventually
```math
\lceil\sqrt u\rceil\le i_*(t,u)\le\lceil\sqrt u\rceil+D.
```
In particular the construction gives $`b(Q(t)+u)\ge t+1-i_*(t,u)`$ for all sufficiently large $t$, uniformly over any fixed finite collection of $u$.

## Exactness on arbitrarily long runs under the middle alternative

Assume the conjecture is false and $D$ finite. Fix a nonempty finite set of positive offsets $U$. There are arbitrarily long intervals of consecutive $t$, as late as desired, on which
```math
b(Q(t)+u)=t+1-i_*(t,u)\qquad(u\in U).
```

To see this, the preceding construction gives all optimal witnesses in this problem a deficit bounded in terms of $U,D$. Shrikhande and Singhi embed each witness into a plane of some order $q'=t+j$ with $1\le j\le J$ for one constant $J$ independent of $t$. There are at most $2j$ exceptional lines (lines containing at most one design point) for all large $t$: $2j+1$ such lines require at least $(2j+1)q'-\binom{2j+1}{2}$ holes whereas only $2jq'+j-j^2-u$ are available. [Embedding theorem](https://doi.org/10.1007/BF02579251)

If there are fewer than $2j$ exceptional lines, removing them from the holes leaves at least $q'-u-j^2-j+1$ holes, meeting every line in a bounded number of points. This follows from the minimum block size on every ordinary line. The shortfall from $q'$ is bounded in terms of $U,D$; the [general-position augmentation](README.md#recovering-the-point-set) gives a set of exactly $q'$ points meeting each line at most $K$ times, for one $K$ depending only on $U,D$. Since the conjecture is false, orders supporting such a set do not have bounded gaps, by the [equivalent conditions](README.md#equivalent-conditions). Take an interval missing those orders and shorten its right end by $J$. Its remaining consecutive values of $t$ all rule out this case. Such intervals can be arbitrarily long.

There must therefore be $2j$ exceptional lines. Their union bound gives $u\le j^2$. An ordinary line avoiding their pairwise intersections and their retained points meets $2j$ distinct holes. Such a line exists since $j$ is bounded and hence only finitely many pencils and selected lines are excluded. Its trace has at most $q'+1-2j=t+1-j$ points. As $`j\ge i_*(t,u)`$, this matches the constructive lower bound throughout the stated run.

## Deducing the alternatives

The true-conjecture case follows directly from the uniform constant. Conversely bounded $F(u)$ at even one positive offset forces bounded ordinary gaps by the embedding theorem, which proves the unbounded-gap case.

In the middle case, the construction gives the upper bound on $F(u)$ since $\sqrt{Q(t)+u}-t\to1/2$. For the lower bound fix $u$ and use the arbitrarily long runs of exactness. In each sufficiently long run take $t$ for which $n=t+\lceil\sqrt u\rceil$ is $741$ modulo $1764$. Neither $n$ nor $n+1$ is a plane order by the [double Bruck–Ryser obstruction](below-squares.md#an-unconditional-lower-bound-for-the-conjectured-constant). Thus $`i_*(t,u)\ge\lceil\sqrt u\rceil+2`$ at arbitrarily large such $t$. Substitution in the exact optimum gives the lower bound. In particular, if $D=2$ under this alternative, $F(u)=\lceil\sqrt u\rceil+3/2$ for every positive integer $u$.

The deductions leave open which of the three alternatives describes the actual plane orders and designs.
