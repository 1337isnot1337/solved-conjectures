# Spatial concentration and metric bands forced by the crescent histogram

Partial work for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). This is a constraint on a single realization, without any deformation or nested-crescent hypothesis. It uses the rank histogram and the maximum degree three of any fixed-distance graph.

## Tail inequality

Let $P$ be a planar crescent on $n$ points. Take any nonempty subset $S$ of size $s$, let $t=n-s$, and put $d=\mathrm{diam}(S)$. Every length strictly greater than $d$ has all its edges incident to the $t$ outside vertices. A single such length can have at most $3t$ edges, because each vertex has at most three neighbors at any fixed distance. By the distinct multiplicities, the *total* number of edges of all lengths above $d$ is therefore at most
~~~math
 1+2+\cdots+3t=3t(3t+1)/2.
~~~
In particular, if $h$ vertices are farther than $d$ from every point in $S$, then $hs\le 3t(3t+1)/2$. Here each edge from those $h$ vertices to $S$ is counted once.

For any center $o$, put $t(r)=|P\setminus B(o,r)|$, with a closed ball. Taking $S=P\cap B(o,r)$ gives $d\le2r$. Every outside point of $B(o,3r)$ is farther than $2r$ from all of $S$. Hence whenever $t(r)<n$,
~~~math
 t(3r)\,(n-t(r))\le3t(r)(3t(r)+1)/2 .
~~~
If $t(r)\le n/100$, the bound simplifies to $t(3r)\le 7t(r)^2/n$, including $t(r)=0$. Inductively, starting from such a ball,
~~~math
 t(3^k r)\le (n/7)(7/100)^{2^k}.
~~~
Thus all points are inside a concentric ball of radius $O(r(\log n)^{\log_2 3})$, taking $k=\log_2\log n+O(1)$ rounded up so the upper bound is less than one. In particular this controls the diameter relative to the radius of any ball containing at least $99$ percent of the points. It does not control the ratio of diameter to the smallest pair distance.

As another corollary, suppose there is a gap in the numerically sorted lengths: no length belongs to $(d,2d]$. Pairs at distance at most $d$ form equivalence classes (transitivity follows by the triangle inequality and the gap). If the largest class has size $s<n$ then every outside vertex is farther than $d$ from every vertex in it. Thus $ts\le3t(3t+1)/2$ with $t=n-s>0$, which gives $s\le (9n+3)/11$. A gap larger than a factor of two cannot separate a large cluster above that size from a small rest.

## A metric band with many popular lengths

Let $R$ be the smallest radius of a ball containing at least $99$ percent of $P$. It is attained, by taking the least enclosing ball over finitely many candidate subsets. Take $n\ge48$. A ball of radius $R/2$ about any vertex has fewer than $99$ percent of the points, so there are more than $n^2/200$ unordered pairs at distance greater than $R/2$. On the other hand, the tail inequality at a center attaining $R$ gives $t(3R)\le7n/10000$. Edges of length greater than $6R$ must touch this outside set and number at most $7n^2/10000$. Therefore more than $n^2/250$ edges lie in the single factor-twelve band $(R/2,6R]$.

All classes of multiplicity at most $\lfloor n/20\rfloor$ together have at most $`n^2/800+n/40<n^2/500`$ edges for $n\ge48$. The band thus contains more than $n^2/500$ edges belonging to classes of multiplicity above $n/20$, and hence more than $n/500$ such classes since each has fewer than $n$ edges. Subdividing the band gives the same class count linear in $n$, with a smaller constant depending on the chosen fixed ratio, in a band of any prescribed ratio greater than one.

The companion check verifies the underlying subset inequality on all nonempty subsets of [Palásti's eight points](https://arxiv.org/abs/1509.07220). What is missing is an upper bound excluding a linear number of popular lengths even in one bounded-ratio band. Neither the diameter estimate nor the band concentration implies that upper bound.
