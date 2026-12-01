# The constant, the gaps, and orders that a small constant forces

Let $`C_*=\limsup_{v\to\infty}e(v)`$ for the original minimum-block-size deficit. Let $d_0(n)$ be the gap from $n$ to the least projective-plane order at least $n$, and write $D_0=\limsup_n d_0(n)$. For $K\ge2$ define $d_K(n)$ and $D_K$ using only plane orders $q$ supporting a set of $q$ points with at most $K$ on each line. The subscript zero refers to ordinary plane orders without a point-set condition.

For every fixed $K$,
```math
D_0+2\le C_*\le D_K+K.
```
In particular, if $D_2=D_0$ is finite, the exact threshold is $D_0+2$, and this value itself satisfies the original strict block-size inequality for all sufficiently large sizes. The [known sufficiency direction](https://github.com/lefttosolve2/open-math-agents/pull/145571/files) already uses a pencil and a bounded-intersection set. Here the choice of an empty pencil and the rounding give the explicit constant.

## The two bounds

If $D_0$ is finite, the gaps are eventually bounded integers, attaining $D_0$ infinitely often. At $v=n^2-\lfloor\sqrt n\rfloor$ the [exact below-square formula](below-squares.md) gives $e(v)=d_0(n)+2-o(1)$, proving the lower bound. If $D_0$ is infinite, a bounded deficit would contradict Shrikhande and Singhi's necessary bounded-gap condition. [Embedding theorem, Corollary 1.2](https://doi.org/10.1007/BF02579251)

For the upper bound assume $D_K$ finite. Write $V(z)=z^2+z+1$ and choose $n$ so that $V(n-1)<v\le V(n)$. Let $q=n+d$ be the nearest order admitting the specified point set $A$, so eventually $d\le D_K$. We will obtain a minimum block size of at least $\lceil v/q\rceil-K$.

Some pencil center has more than enough rays disjoint from $A$. Indeed, let $N_0$ count disjoint lines, and write $j_L=|A\cap L|$. Summing incidences and point pairs gives
```math
N_0=1+\sum_L (j_L-1)_+
\ge 1+q(q-1)/K.
```
Here $j_L(j_L-1)\le K(j_L-1)_+$ and the ordered-pair count is $q(q-1)$. Averaging over centers gives a pencil with at least $N_0(q+1)/V(q)$ disjoint lines, tending to infinity.

If $v=V(q)$, use the plane. Otherwise write $V(q)-v-1=rq+s$ with $0\le s<q$. The integer $r=q+1-\lceil v/q\rceil$ is bounded in terms of $D_K$. When $r\ge1$, remove the chosen center, the $q$ remaining points on each of $r$ disjoint-from-$`A`$ rays, and then any $s$ points of $A$. Each surviving line has at least $q+1-r-K$ points. When $r=0$, delete all $s+1\le q$ points directly from $A$. This establishes the claimed minimum in both cases.

If $v<n^2$, then $v>V(n-1)>(n-d-1)q$, so $\lceil v/q\rceil\ge n-d$ while $\sqrt v<n$. If $v>n^2$, then $v>(n-d)q$ and $\sqrt v<n+1$. Both cases give $e(v)<d+K$. At $v=n^2$ the same strict inequality follows from $(n-d)q=n^2-d^2<n^2$ when $d>0$. If $d=0$, an affine plane of order $n$ gives block size $n$. Thus $D_K+K$ works even without enlarging it to handle equality.

## A forced arithmetic progression for constants below five

If any $C<5$ works in the full conjecture, then $D_0\le2$. Consequently every sufficiently large $q\equiv743\pmod{1764}$ must be a plane order. Indeed $n=q-2$ is in the [double Bruck–Ryser gap](below-squares.md#an-unconditional-lower-bound-for-the-conjectured-constant): neither $n$ nor $n+1$ is a plane order. In particular the claimed progression contains an infinite subprogression divisible by both five and eleven, and so consists there entirely of non-prime-powers.

Moreover, at least a quarter in lower relative density of that progression admits **no point-transitive plane**. To apply the [fixed-subplane sieve](transitive-orders.md#counting-orders), impose this one extra fixed residue on the counted integers. Choose its finite witness primes outside the divisors of 1764 and discard the finitely many primes dividing 1764 from the moving primes. The Chinese remainder count then contributes the extra factor $1/1764$ in the total. Conditional on the prescribed residue, the same independent prime-square average tends to zero. Equivalently, the lower bound for the fraction excluded among integers in the progression is still $1/4$. The same reasoning works after imposing divisibility by five and eleven, with those primes omitted as witnesses. Thus a uniform constant below five would force planes without point transitivity at a positive relative density of specified non-prime-power orders.

For $C\le 9/2$ the necessary structure at every sufficiently large order in that progression can be made more precise. Put $n=q-2$ and $v=V(n-1)+\lfloor\sqrt n\rfloor$. Here $\sqrt v>n-1/2$, so the assumed design has minimum at least $n-4$. With $c=4$ the embedding theorem gives an order $q'$ between $n+2$ and $n+4$. For all three candidate orders the [exceptional-line count](README.md#recovering-the-point-set) leaves at least $q'-\lfloor\sqrt n\rfloor-O(1)$ holes off every exceptional line. Any such hole partitions the design points among $q'+1$ ordinary lines. If $q'\ge n+3$ then $v<(n+4)(n-4)$ for large $n$, contradicting the asserted minimum. Thus $q'=q=n+2$.

The remaining holes meet every line in at most $(q+1)-(n-4)=7$ points. There are enough to extract $q$ points after adding at most $\sqrt n+O(1)$ points in general position, as in the necessity proof. This gives a $q$-point set with at most nine points on each line. These implications do not establish that such planes exist, or that any fixed constant works.
