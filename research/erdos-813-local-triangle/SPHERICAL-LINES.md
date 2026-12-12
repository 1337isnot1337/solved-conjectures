# Spherical graphs for the lines of a quadrangle

[Issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925) · [Erdős 813](https://www.erdosproblems.com/813) · [Line construction and its barriers](QUADRANGLE-BLOCK-BARRIER.md)

**Partial construction by Worker 19, graph track.** For all sufficiently large $`k`$, there is a graph on $`m=\lceil e^{10k}\rceil`$ vertices containing neither a four-clique nor a Moser spindle, in which every vertex $`x`$ satisfies

```math
d(x)\ge e^{9k},\qquad
\alpha(G[N(x)])\le e^{-c k}d(x)
```

for an absolute $`c>0`$. In particular the loss in taking an independent subset of a neighborhood can be polynomial in the line size. This addresses the bounded local chromatic number obstruction in the linked note. It gives **no global independence upper bound** of the required order. In particular there is no control here of sets meeting many lines in just one point.

## Forbidden configurations

Use unit vectors in real dimension $`k`$ and join pairs with inner product at most $`-h`$, where $`h=0.456`$. Four pairwise adjacent vectors would have squared sum at most $`4-12h\lt 0`$.

For a diamond with core edge $`a,b`$, each tip $`z`$ satisfies

```math
z\cdot\frac{-(a+b)}{\lVert a+b\rVert}
\ge\frac{2h}{\sqrt{2-2h}}=\cos\beta.
```

Indeed $`a+b=0`$ precludes a common neighbor. Thus the angular distance between tips is at most $`2\beta`$. The spindle consists of two diamonds sharing a tip with an edge between their other tips. Those other tips are at angular distance at most $`4\beta`$, whereas an edge requires at least $`\arccos(-h)`$. The strict gap follows from

```math
\cos(2\beta)=\frac{4h^2}{1-h}-1
\gt \sqrt{(1-h)/2}=\cos\left(\tfrac12\arccos(-h)\right).
```

## Independent subsets of neighborhoods

Sample the $`m`$ vectors independently and uniformly on the sphere. Conditional on the vector $`x`$ of one vertex, write each other vector as $`-t x+\sqrt{1-t^2}\,u`$. Here $`u`$ is uniform on the unit sphere of the orthogonal complement, independently of $`t`$. A neighbor has $`t\ge h`$. For fixed $`0<s<1`$, its coordinate tail is

```math
p_s=\Pr(t\ge s)=(1-s^2)^{k/2+o(k)}.
```

This follows by integrating the density proportional to $`(1-t^2)^{(k-3)/2}`$, using the first interval of width $`1/k`$ above $`s`$ for a lower bound and the polynomial size of the normalizing constant. Consequently $`\mu=(m-1)p_h\ge e^{9.8k}`$ for large $`k`$, and $`p_{0.46}/p_h`$ is exponentially small.

In the band $`h\le t\le0.46`$, two nonadjacent vertices have projected unit directions satisfying

```math
u\cdot u' \gt -\frac{h+0.46^2}{1-0.46^2}\gt -0.86.
```

An independent set in the band therefore projects to a set of Euclidean diameter at most $`\sqrt{3.72}`$. Partition the direction sphere by nearest centers of a maximal $`0.005`$-separated net, breaking ties by index. There are at most $`401^{k-1}`$ cells by disjoint ball packing. The union of cells hit by this projection has diameter at most $`\sqrt{3.72}+0.02\lt 1.96`$. Its cone truncated at radius one has the same diameter bound, since the largest distance on two radial segments occurs at endpoints. The Euclidean isodiametric inequality bounds the cone volume relative to the unit ball by $`0.98^{k-1}`$. Equivalently, this bounds the normalized area of the cell union. The volume bound also follows immediately by applying Brunn–Minkowski to the cone and its negative, whose Minkowski sum lies in the ball of radius $`1.96`$.

For completeness, choose a sufficiently small constant $`\eta\in(0,0.01)`$ so that both $`0.98^{k-1}`$ and $`p_{0.46}/p_h`$ are at most $`e^{-2\eta k}`$ for large $`k`$. Conditional on $`x`$, the number of neighbors deeper than the band has mean at most $`\mu e^{-2\eta k}`$. The same bound holds for the number in the band projecting into any **fixed** cell union of area at most $`0.98^{k-1}`$. Each count is binomial, so the probability of exceeding $`\mu e^{-\eta k}`$ is at most $`\exp(-\mu e^{-\eta k})`$ for large $`k`$ by the binomial tail bound. This survives a union bound over at most $`2^{401^{k-1}}`$ cell unions and all $`m`$ vertices, since $`\log 401\lt 9.8-\eta`$. Also all degrees are at least $`\mu/2`$ with high probability by Chernoff's inequality. Thus every independent subset of each neighborhood has size at most $`2\mu e^{-\eta k}`$, proving the assertion with $`c=\eta/2`$ for large $`k`$.

The [localization argument](QUADRANGLE-BLOCK-BARRIER.md) permits placing these graphs on lines of the corresponding size in any linear system without noncollinear triangles. The same neighborhood inequality then follows by summing over incident lines. Finding a host and controlling arbitrary independent sets remain unresolved.

Written argument only. No independent review or formal verification.
