# Avoiding the small marked sets

We use the notation and estimates of [the half-range proof](half.md). For any set T of size $`b+1`$ in input i define its cost as $`w_i(T)-M_i(b)`$. Adjoining T to a set missing any of its positions increases weight by at least its cost, by supermodularity. A failure of (4) there on b columns with row y requires a set $`T=S+y`$ of cost at least $`q+D_b`$.

## Marking rule

For $`3\le b\le q-1`$ in all inputs mark T if its cost is at least $`q+D_b`$. For $`b=2`$ the usual rule will be to mark all triples of cost at least
```math
 A_0=C+q-F/2\ge6q-1 .
```
This suffices when $`v+\sum_R x_i\le C+F/2`$, since $`D_2\ge C-F/2`$ then.

The only remaining case has $`v=u>F/2`$, $`e=0`$ and just one positive pair maximum x in an R system J, with $`x>F/2`$. We call this the exceptional pair case. The heaviest singleton in A will be in column one. We will put a position of J outside a fixed maximizing pair P in column one.

* In J itself mark all triples of weight at least $`C+q`$, since the other inputs supply at most $`u\le C`$.
* Use the usual triple rule in the other inputs. For two columns including the first, the weight of the J pair there is at most $`F-x\lt F/2`$. Indeed it differs from P and their intersection has weight zero. Thus the usual rule suffices for a failure in A or another R.
* For two columns excluding the first, even a set enlarged by the row in A has weight at most $`F-u\lt F/2`$ by supermodularity. This prevents failure in A, since the J pair weighs at most C. In any R other than J the other inputs together supply at most $`C+F/2`$, so the usual rule again suffices.

At $`b=1`$ we make marks only when $`u\le F/2`$, and then only in R systems. Mark pairs of weight at least $`C+q-u\ge A_0`$. The remaining one-column conditions will be handled separately.

## Cost per position

Call marks with $`b\lt 7q/15`$ small and the rest large. Apart from the special triples in J, every small mark costs at least
```math
 (q+5/2)(b+1) .
 \tag{1}
```
For $`b\le4`$ the cost is at least $`A_0\ge5(q+5/2)`$ by the rules and (2) in the half-range proof. For $`5\le b\le 7q/15`$ the lower bound from (2) is at least
```math
 F/2+6q-1-2F/b .
```
Subtract $`(q+5/2)(b+1)`$. The difference is concave in b, and at the endpoints it equals $`F/10-16`$ and $`F/30-19q/42-7/2`$, both positive for $`q\ge20`$.

For q from 16 through 19 the short integer ranges give the same claim directly. The minima over $`1\le b\lt 7q/15`$ of
```math
 \frac{F/2+6q-1-F/\max(2,\lceil b/2\rceil)}{b+1}
```
are respectively $`19,101/5,188/9,271/12`$, by substitution through b equal to eight at most.

In any ordinary system the union U of the small marks therefore has at most $`F/(q+5/2)\lt q-2`$ positions and weight at least $`(q+5/2)|U|`$. Indeed start with the empty set and adjoin small marks adding a new position, using (1).

In J in the exceptional pair case, all marked triples contain P, since adjoining a missing part of P gains at least $`x>F/2`$. Start with P and adjoin these triples first, paying at least $`C+q-x\ge q`$ per extra position, then the other small marks using (1). Thus the union U, even including P, has at most $`2+(F-x)/q\lt 2+q/2\lt q-2`$ positions.

## Taking rows

In A choose a row outside U of singleton weight less than q. Otherwise adjoining all remaining singletons to U would give total at least $`q(q+1)>F`$. This handles zero columns and leaves a heaviest singleton in the columns. In A at one column, the row singleton plus an increment at most C always gives strict inequality.

In each R choose a row outside U with positive terminal increment $`F-w_i(V\setminus\{y\})`$ if possible, and any row outside U otherwise. This increment can be positive whenever $`w_i(U)\lt F`$, by adjoining the complement. At least two R systems have this option. Otherwise at least $`k-2`$ systems have a set of weight F on at most $`q-3`$ positions, giving
```math
 D_{q-3}\le (q-3)C-(k-2)F=2F-3C-q\lt F/2 .
```
But for every $`7q/15\le b\le q`$, (2) of the half-range proof gives
```math
 D_b\ge C-30q/7\ge F/2+5q/7-1>F/2 .
 \tag{2}
```
These two positive terminal increments settle (4) at b equal to q, since $`qC+q=kF`$. All R singletons vanish. The [column construction](half-large.md) handles the one-column requirements and the large marks.
