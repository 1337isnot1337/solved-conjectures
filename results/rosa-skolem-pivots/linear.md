# A linear bound for Rosa's conjecture at a hub

## Theorem

Fix a vertex of a triangular cactus of order $`n`$. Let $`m\ge1`$ be the
number of triangles missing that vertex. **All configurations admit
Rosa's predicted labelling if $`n\ge 50m+49`$.** The chosen vertex
gets label zero. More precisely, put

```math
 h=\min\{j\ge\max(2m+1,3m-2):j\equiv 1,3\pmod 8\},
 \qquad s=(h-1)/2,\qquad t=5h+s .
```

The construction works whenever $`n\ge3t+1`$. Indeed
$`h\le3m+3`$ (check $`m=1,2`$ directly and use the gaps between
admissible residues thereafter), so $`3t+1=(33h-1)/2\le 50m+49`$.
It gives a graceful labelling for $`n\equiv0,1\pmod4`$ and a
near-graceful one for $`n\equiv2,3\pmod4`$. See the
[definitions and the pivot obstruction](proof.md).

The number of triangles away from the hub may grow linearly with
the total order. There is no bound on the depth of the attachments.
In particular any fixed cactus can be extended by adding triangles
at **any** one of its vertices, for every sufficiently large final
order. The case $`m=0`$ is the classical windmill construction.

## 1. The pairs

Use a Skolem or hooked Skolem sequence of order $`n`$. Each pair of
positions $`a<b`$ of difference $`i=b-a`$ supplies a triangle with either
of the following two triples of vertex labels.

```math
 \{0,n+a,n+b\},\qquad \{0,i,n+b\}.
\tag{1}
```

The differences are always $`i,n+a,n+b`$, even after translating the
whole triple. Both forms and the use of general translations are
known. See [Dyer et al., pp. 158–160](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=8)
and [Alkasasbeh et al., p. 23](https://arxiv.org/pdf/2006.16396v2#page=23).
We arrange many translations at every step by building a particular
prefix and trading two labels on empty vanes when necessary.

Here is the full sequence. Positions start at one.

**Step 1.** For the first $`10h`$ positions use offsets $`r=10h-\text{position}`$.
Split $`0,\ldots,10h-1`$ into ten consecutive blocks of length
$`h`$ numbered from zero. Pair the blocks by

```math
 (0,3),\quad(1,5),\quad(4,6),\quad(8,9),\quad(2,7).
```

For each block pair $`(b_0,a_0)`$ use the $`h`$ offset pairs

```math
   \beta=b_0h+u,\qquad \alpha=a_0h+(2u\bmod h),
        \qquad 0\le u\lt h .
\tag{2}
```

Thus $`\beta<\alpha`$ and the actual positions are $`10h-\alpha`$
and $`10h-\beta`$. Doubling permutes the residues since $`h`$ is odd.
The values $`(2u\bmod h)-u`$ run from $`-s`$ to $`s`$ once, being
$`u`$ for $`u\le s`$ and $`u-h`$ otherwise. The block gaps run from
one through five once. Hence the indices of these pairs are
precisely $`s+1,\ldots,5h+s=t`$.

**Step 2.** Append an ordinary Skolem sequence of order $`s`$ on positions
$`10h+1,\ldots,2t`$. This supplies indices $`1,\ldots,s`$. We have
$`s\equiv0,1\pmod4`$ and $`t\equiv1,0\pmod4`$, respectively.

**Step 3.** Append a Langford sequence of defect $`t+1`$ with $`n-t`$ pairs.
Its indices are $`t+1,\ldots,n`$. We have $`n-t\ge2t+1`$. For
$`t\equiv0\pmod4`$ the defect is odd and $`n-t\equiv n\pmod4`$.
For $`t\equiv1\pmod4`$ the defect is even and $`n-t\equiv n-1\pmod4`$.
In both cases [Simpson's theorem](https://doi.org/10.1016/0012-365X(83)90008-0),
as stated in [Dyer et al., Theorem 2.2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=7),
supplies the ordinary version for $`n\equiv0,1`$ and the hooked
version for $`n\equiv2,3`$ modulo four. The hooked size inequality
follows also from $`n-t\ge 2t+1`$. In the hooked case the final
position set omits $`2n`$ and includes $`2n+1`$.

Some pairs from step 1 will supply all $`m`$ triangles away from the
hub. Call them the working pairs. The pairs in steps 2 and 3
supply vanes at the hub.

## 2. Two sets of labels

Write

```math
 H(x)=n+2t+x,\qquad V(y)=h-1+y .
```

We will attach triangles at high labels $`H(x)`$ with
$`2-h\le x\le5h`$, or low labels $`V(y)`$ with $`4h\le y\le13h`$.
The first set lies above $`n`$, and the second lies in $`1,\ldots,n`$
since $`14h-1\le 3t+1`$.

Initially give the hub label zero. Root the incidence tree there.
There are at most $`m`$ vanes that have descendants. Give each of
these a distinct pair from step 2, using the first form in (1).
This is possible since $`s\ge m`$. Their non-hub labels are $`H(x)`$
with $`2-h\le x\le0`$. Defer the empty vanes.

For each $`1\le x\le5h`$, position $`2t+x`$ is the **smaller**
position of a pair in step 3. It cannot be the larger one since
the minimum difference in that suffix is $`t+1`$, greater than $`5h`$.
Denote its index by $`f(x)`$. The $`f(x)`$ are distinct. To free
$`H(x)`$ for a new vertex, use the second form in (1) for this
pair on an empty vane. That vane keeps the high label of the
larger position and takes the low label $`f(x)`$ in place of $`H(x)`$.
Thus using $`H(x)`$ in an attachment costs exactly one low label.

## 3. Attachments

Process the $`m`$ triangles in any order with parents before children.
Every triangle meets what is already built at its parent vertex
and brings two new vertices. We show that there are at least $`h`$
candidate working pairs before checking collisions.

**Parent $`H(x)`$.** Translate the second triple in (1) by
$`V(x+\beta)`$. The new triangle is

```math
 \{H(x),V(x+\beta),V(x+\alpha)\}.
```

For $`x\le0`$ take all pairs from $`(8,9)`$. For $`x>0`$ take those
from $`(4,6)`$. Both new coordinates are in $`[4h,13h]`$ in either
case. For fixed $`x`$ the two new low labels from one candidate are
disjoint from those from every other candidate since the offsets
form a matching.

**Parent $`V(y)`$.** Translate the first triple in (1) by $`V(y)`$.
The result is

```math
 \{V(y),H(y-\alpha),H(y-\beta)\}.
```

Use pairs with **both** offsets in $`[y-5h,y-1]`$. This places both
new high coordinates in $`[1,5h]`$. Free the two labels as in
section 2, using low labels $`f(y-\alpha)`$ and $`f(y-\beta)`$ on
two empty vanes. Again these two low labels are disjoint across
candidates because the offsets form a matching and $`f`$ is injective.

To count these candidates, use the first four block pairs from
step 1. For a block pair $`(b_0,a_0)`$ all $`h`$ pairs work for

```math
 (a_0+1)h\le y\le (b_0+5)h .
```

This gives the intervals $`[4h,5h]`$, $`[6h,6h]`$, $`[7h,9h]`$
and $`[10h,13h]`$. In each gap, write $`y=(b_0+5)h+r`$ for the
preceding block pair, $`0\le r\le h`$. Of its pairs, $`h-r`$ still
work, since only the bottom $`r`$ offsets in its smaller block are
excluded. The next block pair has larger block numbered $`b_0+5`$,
so $`r`$ of its pairs already work. Its smaller block is entirely
above or at the lower cutoff. This gives at least $`h`$ throughout.

## 4. Why the choices do not run out

After $`j`$ attachments exactly $`j`$ working pairs have been used.
Exactly $`2j`$ positive low labels have been assigned, including
those on empty vanes. Indeed each step uses two, either on the new
triangle or on two vanes. The initial occupied vanes used none.

For the next parent, at most $`j`$ candidates have already been
used. At most $`2j`$ candidates request a previously used low label,
by the disjointness proved above. Since $`h>3(m-1)`$, for every
$`j<m`$ an unused candidate with two fresh low labels exists.
Freshness also ensures that any requested high slots are available.
Every previous use of a positive high coordinate $`x`$ required
assigning $`f(x)`$. The larger positions of the corresponding
suffix pairs are distinct and outside the high coordinates being
requested. The initial vanes use different positions again.

After the last step, every unused pair supplies an empty vane
in the first form of (1). Its high labels are free. Indeed any
high position taken so far belongs to a pair already used, and
every non-hub triangle has consumed one working pair. There are
exactly $`n-m`$ vanes, including the initial and auxiliary ones, so
we have built precisely the given cactus.

The indices give differences $`1,\ldots,n`$, and the positions
give $`n+1,\ldots,3n`$ with $`3n`$ replaced by $`3n+1`$ in the hooked
case. All vertices have distinct permitted labels. This proves the
theorem. The [finite checker](check_linear.py) reconstructs complete
labellings and their incidence trees for sample orders.
