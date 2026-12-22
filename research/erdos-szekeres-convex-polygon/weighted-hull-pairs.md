# Two hull vertices in a weighted Erdős–Szekeres obstruction

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · 22 December 2026

**Partial result.** In a smallest weighted obstruction to the convex heptagon bound, at least 15 points are interior. If there are exactly 15, the hull is a triangle and each vertex has weight two. The argument below works for all polygon sizes at least seven. It leaves the unrestricted conjecture open.

Use the [weighted formulation](weighted-obstructions.md). Fix # Two hull vertices in a weighted Erdős–Szekeres obstruction

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · 22 December 2026

**Partial result.** In a smallest weighted obstruction to the convex heptagon bound, at least 15 points are interior. If there are exactly 15, the hull is a triangle and each vertex has weight two. The argument below works for all polygon sizes at least seven. It leaves the unrestricted conjecture open.

Use the [weighted formulation](weighted-obstructions.md). s\ge3`$ and a finite planar set $P$ with no three points on a line. An anchor is a designated hull vertex of positive integer weight $`h\le s`$. Its mass is $`T(h)`$, where

```math
 B=2^{s-1}, \qquad T(h)=\sum_{j=0}^{h-1}\binom{s-1}{j},\qquad T(h)+T(s-h)=B.
```

All other points have weight and mass one. Feasibility means every subset in convex position has total weight at most $s$. An obstruction has mass greater than $B$. Minimize the number $k$ of ordinary points among obstructions with the same $s$. The [minimality argument](weighted-obstructions.md) gives mass $`B+1`$ and makes every hull vertex an anchor.

## Two anchors

Let $p,q$ be anchors of weights $h,g$ in any feasible configuration. Its mass is at most $B$ in either of the following cases.

* $`h+g\ge s-1`$.
* $`h+g=s-2`$ and there are points on both sides of the line $pq$.

**Proof.** Put $`R=P\setminus\{p,q\}`$. If $`h+g=s`$, then $R$ is empty since every triple is convex. Suppose first that $`h+g=s-1`$. Every point in $R$ has weight one and no two of them form a convex quadrilateral with $p,q$.

For $`h+g=s-2`$, choose one point on each side. The two points and $p,q$ form a convex quadrilateral. Indeed, the hull meets the line $pq$ in exactly the segment $`[p,q]`$ since $p,q$ are extreme. Thus every point in $R$ has weight one. No two points on the same side can form a convex quadrilateral with $p,q$, since adjoining any point on the other side would give a convex pentagon of weight $`s+1`$. To see this, intersect the new hull with the original closed half-plane. Its section on the cutting line is exactly $`[p,q]`$, so the intersection is the original quadrilateral. Both vertices off the cutting line remain extreme.

In both cases **every line through two points of $R$ separates $p$ and $q$**. For points on opposite sides of $pq$, the segment joining them crosses the open segment $pq$. For two points on the same side, one lies inside the triangle made by the other and $p,q$. The line through the two points exits that triangle across the open segment $pq$.

Take coordinates with $`p=(0,0)`$ and all other points in $`y>0`$, using a strict supporting line at $p$. Map each remaining point to

```math
 (X,Y)=(-x/y,1/y).
```

This preserves all triple orientations away from $p$ since the homogeneous transformation has determinant one and all denominators are positive. For $`u,v\in R`$ the sign of $`X(v)-X(u)`$ is the orientation of $`(p,u,v)`$. The abscissae are distinct. In increasing $X$ order the triples $`(p,u,v)`$ are positive and $`(q,u,v)`$ are negative by separation.

A cup in that order has all triples positive. Prepending $p$ gives a convex polygon in the original plane. A cap has all triples negative and we can prepend $q$. Thus cups have length at most $`a=s-h`$ and caps at most $`b=s-g`$. The [classical cup–cap theorem](https://www.numdam.org/item/CM_1935__2__463_0/) gives

```math
 |R|\le\binom{a+b-2}{a-1}.
```

This binomial coefficient equals $`\binom{s-1}{h}`$ when $`h+g=s-1`$ and $`\binom{s}{h+1}`$ when $`h+g=s-2`$. In either case it equals $`T(s-g)-T(h)`$, by Pascal's identity in the second case. Adding the two anchor masses gives the claim.

## One anchor and the four-cap theorem

For $`s\ge6`$, every anchor in a smallest obstruction has weight at most $`s-4`$. The [earlier bound](weighted-obstructions.md) gives $`h\le s-3`$. Suppose $`h=s-3`$ at $p$. Expand all other anchors using the outward-chain construction in that note. The construction preserves feasibility with $p$ still a single point of weight $`s-3`$. In particular $p$ stays extreme, by taking the clusters sufficiently small.

Use the same coordinates as above. The images of the points other than $p$ have distinct abscissae and contain no convex $`(s+1)`$-gon. There is no four-cup, since such a cup together with $p$ would have weight $`s+1`$. Reflect vertically to turn cups into caps. By [Jineon Baek's four-cap theorem](https://arxiv.org/abs/2206.04260) with $`n=s+1`$, the number of these points is at most

```math
 \binom{s}{2}+1=T(3).
```

They account for exactly the mass outside $p$. Adding $`T(s-3)`$ gives at most $B$, a contradiction.

## Counting interior points

Let $`s\ge6`$. The two-anchor bound gives $`h+g\le s-2`$ for every pair of anchors and $`h+g\le s-3`$ for nonadjacent anchors. Their total weight is at most $s$ because the hull vertices are in convex position.

The anchor mass is at most $`T(s-4)+2T(2)`$. Here is a direct calculation. Let $h$ be a largest weight. In the list of weights transfer all units above two from every other entry to this one. If just one entry exceeds two among the others, the pair bound gives $`h+(g-2)\le s-4`$. If at least two do, at least four units remain in the other entries, so the total weight bound gives the same conclusion. A transfer from $i$ to $`j\ge i`$ cannot lower the mass, since

```math
 T(j+1)-T(j)=\binom{s-1}{j}\ge\binom{s-1}{i-1}=T(i)-T(i-1)
```

by $`i-1\le j\le s-i`$ and symmetry of the binomial row. Now use any unused weight budget, then transfer units from the remaining entries as needed, until the largest entry is $`s-4`$. The others have total at most four and each is at most two, so their combined mass is at most $`2T(2)=2s`$. These transfers concern only the numerical upper bound.

Consequently

```math
 k\ge B+1-T(s-4)-2s=T(4)+1-2s=\binom{s}{3}-s+1.
```

For $`s=6`$ any two weight-two anchors are adjacent, so there are at most three. If there are three, they exhaust the weight budget and $`k=15`$. With two, one or zero such anchors, the respective lower bounds on $k$ are 19, 23 and 27. The argument does not exclude any of these four possibilities.

## Scope and checks

Claude Opus 5.6 suggested the two-anchor argument, the use of Baek's theorem and the counting bound. Codex checked the geometric steps, recast the angular argument in coordinates and supplied the weight transfer calculation above. The four-cap theorem is external. The argument has no Lean verification or external referee report. No priority claim is made.

The open boundary of the two-anchor argument is already visible when adjacent hull vertices have weights summing to $`s-2`$. Two further vertices on the same side of their line can form a quadrilateral with them. The separation step can then fail.
