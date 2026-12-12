# Exactly which pendant configurations can be pivoted?

Fix a configuration of $`m\ge1`$ pendant triangles and allow any number
of extra empty vanes at its hub. The [linear bound](linear.md) works
for **all** configurations with general translations. This page
characterizes configurations that work with the narrower
[pivot rules](proof.md).

## The two criteria

Call a corner private if it belongs to just one triangle. Test the
pendant triangles by the following rule.

> Partition them into paths. Consecutive triangles on each path
> must meet at a corner belonging to exactly those two triangles.
> An end triangle of each path must have a private corner.
> A singleton is allowed if it has a private corner.

The paths partition triangles. Other corners may be shared between
paths. The test only uses the graph.

**Theorem.** The test is necessary and sufficient for pivot labellings
using both base forms at all sufficiently large orders. It is also
equivalent to existence at arbitrarily large orders. With the standard
first form alone, the criterion is that each pendant triangle has a
private corner. In both cases the chosen pivots can be made pairwise
compatible in the sense of [Dyer et al., Definition 2.9](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=6).

Necessity holds at any order with zero at the hub. In particular
the [large hub argument](proof.md) applies for $`n\ge\max(4m,12)`$.
For sufficiency take $`h_0`$ to be the least power of nine at least
$`2m+1`$. Put

```math
 K=(h_0\,9^m-1)/2 .
```

The method works at $`n=K`$ and at every $`n\ge3K+1`$.

## 1. Why a path is necessary

When the hub gets zero, the vanes are exactly the unshifted triples.
Every pendant triple of index $`i`$ uses the small label $`i`$. If this
is shared, the other occurrence can only be $`2j`$ on a second-form
pivot with $`j=i/2`$. It cannot be on a vane. Draw an arrow to that
pivot. Each triangle has at most one outgoing and at most one
incoming arrow. Indices strictly decrease along arrows, so the
components are paths. The last index on each path gives a private
corner. With the first form alone there are no arrows.

## 2. A supply of pairs

For sufficiency, orient the paths toward a chosen private corner
at the last triangle. We will use indices that halve along the path.
The main difficulty is that the attachment to the previously
labelled graph can be anywhere on a path.

Build an ordinary Skolem prefix of order $`K`$. Measure positions
from its right end using distances $`1,\ldots,2K`$. Distance $`d`$
stands for position $`2K+1-d`$ and high label

```math
 H(d)=n+2K+1-d .
```

A pair of distances $`A>B`$ has index $`i=A-B`$. Its two unshifted
triples and corresponding pivots are

```math
\begin{array}{c|c}
 \text{unshifted} & \text{pivoted}
 \\ \{0,H(A),H(B)\} & \{i,H(B),H(B-i)\}
 \\ \{0,i,H(B)\} & \{i,2i,H(B-i)\}.
\end{array}
```

Every entry in this table has the same three edge differences.
We only pivot when $`B-i\ge1`$.

Take one segment for each power of three $`\ell`$ from 1 through
$`(2K+1)/3`$. The segments can be placed in **any order** in the
distance numbering. A segment starting after $`c`$ distances uses

```math
 B=c+1+v,\qquad A=c+1+\ell+u,\qquad i=\ell+u-v,
 \qquad 0\le v\lt\ell.
\tag{1}
```

Here $`u`$ is a permutation of $`v`$ whose displacements $`u-v`$ run
through the centred interval of radius $`(\ell-1)/2`$ once. The segment
then uses all distances from $`c+1`$ to $`c+2\ell`$ and all indices from
$`(\ell+1)/2`$ to $`(3\ell-1)/2`$. The index intervals fit together
because the segment lengths are successive powers of three.

The default permutation is $`u=(2v+1)\bmod\ell`$. At $`v<(\ell-1)/2`$
it gives $`i=\ell+v+1`$, and from $`v=(\ell-1)/2`$ onward it gives
$`i=v+1`$. Thus the shifted endpoint has distance

```math
 B-i=\begin{cases}
    c-\ell & i>\ell,
    \\ c & i\le\ell .
 \end{cases}
\tag{2}
```

## 3. One prescribed position

We will also need a permutation with centred displacements fixing
one specified point $`d`$ on $`0,\ldots,h-1`$, where $`h`$ is a power
of nine. For length nine the rows below give the images in order.
For the other four fixed points conjugate by $`x\mapsto8-x`$.

| Fixed point | Images |
| --- | --- |
| 0 | 0, 2, 1, 6, 8, 7, 3, 5, 4 |
| 1 | 2, 1, 0, 6, 8, 4, 7, 3, 5 |
| 2 | 1, 0, 2, 6, 8, 7, 4, 3, 5 |
| 3 | 1, 0, 5, 3, 8, 7, 2, 4, 6 |
| 4 | 1, 3, 0, 7, 4, 8, 2, 6, 5 |

Apply a separate row to each base-nine digit, fixing the corresponding
digit of $`d`$. The displacements have balanced digits $`-4,\ldots,4`$.
Reduction modulo nine and induction show that they fill the centred
interval once. Denote this permutation by $`\pi`$.

Suppose a segment of size $`hL`$, with $`L`$ a power of three
possibly equal to 1, starts at $`c=h-1`$. Use

```math
 v=hV+x,\qquad
 u=h((2V+1)\bmod L)+\pi(x).
\tag{3}
```

Here $`0\le V\lt L`$ and $`0\le x\lt h`$. This product permutation
has centred displacements, by the same argument with the two
digit ranges. If $`3L/4<w\le L`$, put $`V=w-1`$ and $`x=d`$.
The high digit of $`u`$ is $`2w-1-L`$. Consequently

```math
 i=wh,\qquad B=wh+d,\qquad B-i=d .
\tag{4}
```

This puts the shifted endpoint at the old vertex $`H(d)`$.

## 4. Build one whole path at a time

Initially label the hub zero. Give each occupied vane a first-form
unshifted triple from the segments smaller than $`h_0`$. There are
$`(h_0-1)/2\ge m`$ pairs available and at most $`m`$ such vanes.
Keep the empty vanes for later use.

In the incidence tree, contract each path together with its joining
corners. Each such connected part has a unique connection toward
the hub. Process these parts in outward order. At the time we add
one path, precisely one of its corners is old. All old corners
available for future attachments have high labels, since small
labels on earlier paths are private or reserved for their two
consecutive triangles.

Suppose the path has $`r`$ triangles, the old corner has label $`H(d)`$,
and the next unused segment size is $`h`$, a power of nine. So far
$`h-1`$ distances have been used and $`1\le d\le h-1`$. Use the next
$`2r`$ sizes

```math
 h,3h,\ldots,3^{2r-1}h
```

in an order to be specified. The next stage will begin with
$`9^r h`$, as required by the formula for $`K`$.

Let $`s`$ be the number of triangles **after** the one with the old
corner, in the directed path. Set

```math
 L=\begin{cases}9 & s=1,\\3^s & s\ne1,\end{cases}
 \qquad w=2^s\lfloor L/2^s\rfloor.
```

Then $`3L/4<w\le L`$. For $`s=0,1,2,3`$ this follows directly,
and for $`s\ge4`$ use $`2^s<L/4`$. Assign index $`wh`$ to the triangle
at the old corner, doubling backwards and halving forwards. All
indices are integral multiples of $`h`$. Put the segment of size
$`hL`$ first, with (3). Formula (4) supplies the required attachment.
This is the only assigned index in this segment. Its double is
above the segment's range, while a half, if needed, is below it.

**Placing the other segments.** All assigned indices fit within
the first $`r+1`$ sizes. Indeed the target segment has exponent
$`s`$ relative to $`h`$, or exponent two if $`s=1`$. Each doubling can
increase the exponent by at most one, and there are $`r-1-s`$
doublings. The smallest assigned index is at least $`h`$.
There are at most $`r-1`$ other sizes containing assigned indices.
Precede each of them by a distinct one of the last $`r-1`$ sizes,
larger than every size containing an assigned index. Place these
two-segment units after the first segment, then place all remaining
sizes. Use the default permutation throughout these other segments.

If a segment of size $`\ell`$ starts after $`c`$ distances, preceded
as above by size $`D>\ell`$, (2) puts every required shifted endpoint
in the interval $`[c-D+1,c]`$ of larger distances $`A`$ of that preceding
segment. At most two assigned indices can occur in size $`\ell`$,
since they grow by factors of two in an interval of ratio less than
three. If there are two, they lie on opposite sides of the split
$`i\le\ell`$ and $`i>\ell`$, so the endpoints are different. Across
segments the preceding intervals are disjoint.

For each such endpoint, take the unique pair in the preceding
segment with that larger distance. Use the second **unshifted** form
on an empty vane. This releases the requested high label and uses
the pair's own small index, disjoint from all path indices.

**Gluing the path.** Give the first triangle the first pivoted form
and every subsequent triangle the second pivoted form. Consecutive
triangles then share exactly the prescribed small label, since the
next index is half the previous one. Put the final small label at
the chosen private corner. The old corner gets the high label from
(4), whether the attaching triangle is first, internal or last.
The first triangle has one additional high label $`H(B)`$ from its
own pair. All other new high labels have just been released. Assign
the remaining high labels to the remaining corners in their triangles.
No joining corner is used again.

This preserves injectivity. A new high position always belongs to
a pair used at that stage. No shifted endpoint uses the larger
distance $`A`$ of another pivoted pair, establishing compatibility
also across stages. For the first form alone, take singleton paths.
Then no other segments contain assigned indices and no second-form
triples are needed.

## 5. Complete the labelling

Exactly $`m`$ pairs have supplied pendants. Every unused pair gives
an empty vane by the first unshifted form. All high positions on it
are free, so this operation uses exactly the available vanes,
including those already set aside for the second unshifted form.

At $`n=K`$ this finishes an ordinary Skolem sequence, with
$`K\equiv0\pmod4`$. For $`n\ge3K+1`$, append a Langford sequence with
$`n-K`$ pairs and defect $`K+1`$. The [same extension theorem and
residue check](linear.md) apply with $`t=K`$. Each appended pair
contributes a first-form empty vane with high positions beyond the
prefix. All shifted positions were within the prefix, hence valid
also in the hooked case. The differences are exactly those in
[Rosa's prediction](proof.md). This proves both criteria.
