# A four-cycle with another distinguished point

Apply the diameter part of [the four-point argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/cycle.md) for $`c>c_0`$ to any four-cycle $`A,B,C,D'`$ of unit edges or shorter and diagonals at least $`c`$. Suppose $`O`$ is another point with $`OB,OD'\le1`$. Then there is a winning packing in the five-point arrangement. This includes an origin coinciding with $`A`$ or $`C`$.

Indeed, if $`OA\ge c`$ or $`OC\ge c`$, then $`O,B,A,D'`$ or $`O,B,C,D'`$ is already a four-cycle through the origin. So suppose $`OA,OC<c`$. As before, set $`b=AB,\ y=BC,\ a=CD',\ x=D'A`$, interchanging $`B,D'`$ to give $`s=a+b\le x+y`$. If the diameter test has not won, the earlier bounds imply

```math
32/49\le a,b<49/50<x,y,\qquad c\le d,e<4/3,\qquad ks\le d+e.
```

The cubic argument also gives

```math
ks+\min(a,b)>2+c.
```

In fact a failure of this last inequality would give both reduced inequalities for $`f`$ with $`b`$ replaced by $`\min(a,b)`$, strictly, since $`2+c\le2+e`$. This is impossible.

Put $`m=\max(a,b)`$ and $`t=(m+1-c)/2`$. Take

```math
r_A=r_C=t,\qquad r_B=b-t,\qquad r_{D'}=a-t .
```

We have $`0<t<1/2<\min(a,b)`$. The two sums across $`x,y`$ are $`a,b`$ respectively. The sums along the diagonals are $`m+1-c<c`$ and $`\min(a,b)+c-1<c`$. Thus all four radii are admissible. Moreover

```math
R\le \max(c+t,1+m-t)=(1+m+c)/2.
```

The lower bound on $`ks+\min(a,b)`$ is exactly $`cs>(2+m+c)/2`$. This proves the claim.

Equivalently, for any pair in the closed unit ball about $`O`$ with separation at least $`c`$, all points of the configuration in the intersection of the two closed unit balls about that pair must have pairwise distances below $`c`$ if no packing wins.

## Five vertices

On a one-stable set with five vertices, put an edge in a graph $`H`$ for each distance strictly greater than one. Mark an edge if its length is at least $`c`$. Each vertex has at least two non-neighbours and therefore $`H`$ has maximum degree two. Among the non-neighbours of every vertex there must be a marked edge.

If there are two components with marked edges, take the endpoints of one marked edge in each. They are the diagonals of a four-cycle. If the origin is not one of these four points, its witness pair is some marked edge in one component. The other component supplies a second marked edge with all four cross distances at most one. The preceding argument applies.

It remains to consider a single component containing all marked edges. This component is a path or cycle. A component with at most four vertices has a vertex with fewer than two non-neighbours within it, except for the two-vertex path, where the same conclusion holds directly. A path with five vertices fails at its middle vertex, since the two endpoints do not form an edge. Thus only a five-cycle remains. Each vertex has exactly two non-neighbours and their edge must be marked, so all five edges of this cycle are marked. The complementary cycle has all five side lengths at most one, and its five diagonals have length at least $`c`$.

This is a reduction for sets of at most five vertices. It leaves the pentagon and arbitrary larger systems.
