# An upper bound in arbitrary order

Let $`A`$ be a primitive nonnegative matrix of order $`n\ge3`$ with
real nonnegative eigenvalues. Write $`\gamma`$ for its primitivity index.
Diagonalizability is unnecessary in this argument.

**Theorem.** With $`K=2n-2-\gamma`$ we have
```math
n\le 4K^2+10K+8,\qquad
\gamma\le 2n-2-\left\lceil\frac{\sqrt{4n-7}-5}{4}\right\rceil .
```
In particular the deficit from $`2n-3`$ grows at least as
$`\sqrt n/2-O(1)`$. This leaves a gap to the
[triangle-chain lower bound](README.md#sources).

The argument uses two facts about a missing walk length. First, it
restricts the length of **every** simple cycle. Second, it forces
cycles with small greatest common divisor near the start. We will
visit those cycles and use sums of their lengths to fill the gap.

## A missing entry restricts all cycles

Set $`N=n-1`$ and $`m=\gamma-1=2N-K-1`$. Fix $`u,v`$ such that
$`(A^m)_{uv}=0`$. If $`\gamma=1`$, take any distinct vertices.
For every walk $`W`$ from $`u`$ to $`v`$ of length $`d`$ with $`r`$
repeated visits, [the general walk bound (1)](walks.md) gives
```math
m\lt d+2(n-(d+1-r))=2N-(d-2r).
```
Consequently
```math
d-2r\le K.
\tag{1}
```
In particular $`K\ge0`$. Write $`a_i=\mathrm{dist}(u,i)`$ and
$`b_i=\mathrm{dist}(i,v)`$. Concatenating the two shortest paths via
$`i`$ uses at most $`\min(a_i,b_i)`$ repeated visits. Hence
```math
|a_i-b_i|\le K .
\tag{2}
```
When $`K=0`$, the presence of any loop forces $`a_i=b_i=N`$ at its
vertex by loop padding. At most one vertex can have $`a_i=N`$.
A primitive matrix has positive spectral radius and therefore has a
loop by the trace. A shortest path of length $`N`$ then exists, from
$`u`$ to the unique loop. All vertices occur on it. Since $`u=v`$
by (1), the reverse distance labels equal the forward labels by (2).
The shortest return path of length $`N`$ must visit those vertices
in reverse order. In particular $`u`$ is on a two-cycle, contradicting
a missing entry at $`m=2N-1`$ by the [two-cycle bound](walks.md).
Thus $`K\ge1`$.

**Cycle bound.** Every simple cycle has length at most $`M=2K+2`$.
On a cycle of length $`g`$ take a vertex $`x`$ minimizing $`a`$ there
and a vertex $`y`$ minimizing $`b`$ there. Use the segment of the
cycle from $`x`$ to $`y`$, of length $`\ell`$ (zero if they agree).
Precede it with a shortest path to $`x`$ from $`u`$ and follow it with
a shortest path from $`y`$ to $`v`$. Neither outer path visits any
other cycle vertex, by the minima. The two outer paths together cause
at most $`\min(a_x,b_y)`$ repeated visits. Thus $`d-2r\ge\ell`$
and (1) gives $`\ell\le K`$. Insert one full turn of the cycle at
$`x`$. This adds $`g`$ to the length and $`\ell+1`$ to the number of
repeated visits, since it introduces $`g-(\ell+1)`$ new vertices.
Applying (1) again yields $`K\ge g-\ell-2`$, as claimed.

## Two distance balls

For $`t\ge0`$ let $`U_t=\{i:a_i\le t\}`$. We use the radii
```math
t_0=\left\lceil\frac{\lfloor N(1+1/(K+1))\rfloor+K}{2}\right\rceil,
\qquad
t_1=\left\lceil\frac{\lfloor 3N/2\rfloor+K}{2}\right\rceil .
```
Here $`t_0\le t_1`$. Let $`E_i`$ be the set of lengths of all simple
cycles wholly in $`U_{t_i}`$ for $`i=0,1`$. We claim
```math
E_0\ne\varnothing,\qquad
\gcd E_0\le K+1,\qquad \gcd E_1=1.
\tag{3}
```

To see this, take a shortest path from $`u`$ to $`v`$, of length
$`d\le K`$. Use its detour monoid $`H`$ from the
[walk proof](walks.md#closed-walks-and-the-determinant-quotient).
The rounded gap charge of $`H`$ is at most $`N-d`$. For either radius
$`t`$ put $`T=2t+1-K-d`$. Every element of $`H`$ through $`T`$ is a
sum of lengths of simple cycles in $`U_t`$. Indeed, inserting the closed
walks realizing that element gives a walk of length at most $`d+T`$.
If it visits a vertex $`i`$ outside the ball, then (2) forces length
at least $`a_i+b_i\ge 2t+2-K`$. Thus all inserted walks are inside,
and we may decompose them into simple cycles.

At radius $`t_0`$ we have $`T>N(1+1/(K+1))-d`$. If all cycle lengths
there were divisible by some $`q\ge K+2`$, at least
$`T(1-1/q)>N-d`$ indices through $`T`$ would be missing. This also
rules out an empty set. At radius $`t_1`$ we have $`T>3N/2-d`$.
Divisibility by any $`q\ge3`$ leads to the same contradiction.
If all lengths were even, every odd index through $`T`$ would be
missing. A zero run containing $`j`$ such indices has length at
least $`2j-1`$ and is charged at least $`2j`$. The total charge would
be at least $`T`$, again impossible. This proves (3).

## Reaching the cycles and padding the walk

By transposing and reversing the endpoints at the outset, suppose
$`\max a_i\ge\max b_i`$. Loop padding gives $`\max a_i\ge
\lceil(m+1)/2\rceil=N-\lfloor K/2\rfloor`$. Take one shortest path
from $`u`$ to a vertex at this maximum distance. Let $`P_i`$ be its
prefix through distance $`t_i`$, or the whole path if shorter.
It visits all but at most $`s=\lfloor K/2\rfloor`$ vertices of
$`U_{t_i}`$, since one vertex at each level lies on the full path.
Completing $`P_i`$ by a shortest route to $`v`$ gives a walk $`W_i`$
of length at most $`2t_i+K`$ by (2).

We use the following elementary padding bound. For a set of positive
integer lengths with greatest common divisor one, maximum at most $`B`$
and a member $`g`$, all integers at least $`(g-1)(B-1)`$ are sums of
the lengths. Modulo $`g`$ every residue is reached by addition, since
in a finite group the generated monoid is the generated subgroup.
A shortest sum to each residue uses at most $`g-1`$ summands, by
distinct partial sums including zero. It is at most $`(g-1)B`$.
An integer of the same residue at least $`(g-1)(B-1)`$ cannot be
strictly smaller than this representative. Add copies of $`g`$.
In particular with $`B\ge2`$ one may use $`(B-2)(B-1)`$, since some
member is less than $`B`$.

**Case 1.** A cycle in $`U_{t_1}`$ misses $`P_1`$. Its length
$`g`$ is at most $`s`$. Starting with $`W_1`$, insert at most $`s`$
cycles of length at most $`M`$ to visit the entire ball. To justify
this step, follow a shortest path from $`u`$ to any unvisited vertex
in the ball. The first edge leaving the set already visited lies
on a simple cycle by strong connectivity. Inserting this cycle visits
at least one new ball vertex. Intermediate vertices outside the ball
are allowed. Now all lengths in $`E_1`$ are available for padding.
The length beyond that of $`W_1`$ sufficient to allow arbitrary padding
is at most
```math
sM+(s-1)(M-1)\le 2K^2+2K.
```

**Case 2.** Every cycle in $`U_{t_1}`$ meets $`P_1`$. Then every cycle
in $`U_{t_0}`$ also meets $`P_0`$, since all later vertices of the path
are outside $`U_{t_0}`$. Put $`q=\gcd E_0`$.

If $`q=1`$, use $`W_0`$ with all the lengths in $`E_0`$. The padding
threshold is at most
$`(M-2)(M-1)=4K^2+2K`$.

If $`2\le q\le K+1`$, use $`W_1`$. Representatives modulo $`q`$
formed from $`E_1`$ cost at most $`(q-1)M`$ by the same shortest-sum
argument. The lengths in $`E_0`$ divided by $`q`$ have greatest common
divisor one and are at most $`\lfloor M/q\rfloor\ge2`$. Thus a
sufficient threshold is
```math
(q-1)M+q(M/q-2)(M/q-1)\le 2K^2+2K .
```
Indeed the expression on the left equals
$`q(M+2)+M^2/q-4M`$ and is convex in $`q`$. At the endpoints
$`2,K+1`$ its values are $`2K^2+2`$ and $`2K^2+2K`$.

## Finishing the bound

A walk visits a cycle for padding as soon as it visits one of that
cycle's vertices. The preceding cases give positivity at every length
from one of the following two thresholds onward,
```math
2t_0+K+4K^2+2K,\qquad 2t_1+K+2K^2+2K .
```
If $`N\ge4K^2+10K+8`$, both are at most $`m=2N-K-1`$.
For the first, use $`2t_0\le N+N/(K+1)+K+1`$ and
```math
NK/(K+1)\ge4K^2+5K+2,
```
which follows after multiplication by $`K+1`$ from
$`K^2+K-2\ge0`$. For the second, use $`2t_1\le3N/2+K+1`$ and
$`N/2\ge2K^2+5K+2`$. This contradicts the missing entry at $`m`$.
Hence $`n\le4K^2+10K+8`$, proving the theorem.
