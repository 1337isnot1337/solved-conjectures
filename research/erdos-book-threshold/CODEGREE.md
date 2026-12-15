# Positive codegrees can jump at near-quadratic density

**Research result for [Erdős 600](https://www.erdosproblems.com/600), 12 December 2026.** Write $`c(x,y)=|N(x)\cap N(y)|`$ for distinct vertices of a simple graph. For a fixed integer $`r\ge2`$, let $`F_r(n)`$ be the maximum number of edges with $`1\le c(x,y)\le r-1`$ on every edge. [Erdős, Problem 11, pp. 226–227](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=4) asks about the difference and ratio of consecutive thresholds $`F_r(n)+1`$. Both questions remain open here.

The [earlier insertion argument](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos600/sparse-insertion-gap.md) leaves a possible route. An infinite sequence of bounded gaps would require connected extremizers with comparable degrees, near-quadratic size, and very few nonedges of codegree between $`1`$ and $`r`$. The Kneser examples there have a fixed loss in the edge exponent. We remove that loss. In fact one can have no such nonedges even when all edges have the maximum allowed booksize, at every sufficiently large order.

**Theorem.** For every fixed $`r\ge2`$ and all sufficiently large $`n`$, there is a connected $`n`$-vertex graph $`G`$ with

```math
|E(G)|\ge n^2\exp(-C_r\sqrt{\log n}),\qquad
\Delta(G)/\delta(G)=1+o(1)
```

in which

- every edge is in exactly $`r-1`$ triangles, and
- every nonedge has codegree zero or at least $`\tfrac12\sqrt{\log n}`$.

The graphs can be regular for infinitely many orders. Logs are natural. With a constant depending on the requested gap in codegrees, $`\tfrac12`$ can be replaced by any positive constant.

In particular even the combination of connectedness, near regularity, the classical Behrend scale and the upper booksize constraint with equality everywhere cannot force **one** admissible single-edge addition at the next threshold. These properties also cannot yield a fixed power saving in the size of a graph with no useful nonedges. The construction does not assert extremality. Zero-codegree pairs could participate in simultaneous insertions, and the comparison of the two maxima allows changing the whole graph.

## A lift with a different labeling at each triangle

Let $`b=r-1`$. A graph is *locally linear* when every edge is in exactly one triangle. Start with a regular locally linear graph $`H`$ on $`N`$ vertices, of degree $`2d`$. At each vertex its $`d`$ incident triangles partition its incident edges into pairs.

Put

```math
k=\lceil A\sqrt{\log n}\rceil,\qquad
L=\binom{3k}{k},\qquad D=\binom{2k}{k}
```

for a fixed $`A>0`$. Replace each vertex of $`H`$ by an independent set, called its fiber, of size $`bL`$ or $`bL+1`$. Take $`N`$ and the fiber sizes to give order $`n`$ as specified below. At each base triangle use $`bL`$ active vertices of each of its fibers. In a larger fiber mark one vertex inactive for that triangle, rotating the exception as evenly as possible over the $`d`$ triangles. No vertex misses more than $`\lceil d/(bL+1)\rceil`$ triangles.

For every incidence of a base vertex and base triangle, independently label the active vertices by a uniform random permutation of the list of all $`k`$-subsets of a $`3k`$-element set, each repeated $`b`$ times. In the block corresponding to that triangle, join exactly the active pairs in different fibers whose labels are disjoint. Each base edge is handled in exactly one block. A lifted vertex has $`bD`$ neighbors in each adjacent fiber for which it is active. In particular its degree is between

```math
2bD\left(d-\left\lceil\frac{d}{bL+1}\right\rceil\right)
\quad\text{and}\quad 2bDd .
```

Any triangle projects to a triangle of $`H`$, hence lies inside a single block. Every adjacent pair has exactly $`b`$ common neighbors, the copies in the third fiber labeled by the complement of the two labels' union. For a nonedge above a base edge, an inactive endpoint gives zero common neighbors. Otherwise the two labels meet in $`j\ge1`$ points, giving

```math
b\binom{k+j}{k}\ge b(k+1)
```

common neighbors. The same count holds in **each** of the two neighboring fibers for two vertices of one fiber active in the same triangle, now with $`0\le j\le k`$. Thus pairs in the same fiber have at least $`2b(d-2\lceil d/(bL+1)\rceil)`$ common neighbors.

## Nonadjacent base vertices

Take nonadjacent distinct base vertices $`u,v`$ with a common neighbor $`w`$. The edges $`uw,vw`$ lie in **different** triangles. Fix two lifted vertices above $`u,v`$. If either is inactive in the corresponding triangle there are zero common neighbors above $`w`$. Otherwise their two neighbor sets there are independent uniform $`bD`$-subsets of the two active sets of size $`bL`$ above $`w`$. The independence uses fresh labelings in the two triangles. Using the same labels everywhere need not work.

After exposing the first set, at least $`bD-1`$ of its elements are active in the second block. The probability that the intersection has size at most $`k`$ is at most

```math
\binom{bD}{k}
 \left(1-\frac{bD-1-k}{bL}\right)^{bD}
 \le \exp\!\left(k\log(bD)-\frac{D(bD-1-k)}{L}\right).
```

Indeed, the intersection would lie inside some $`k`$-subset of the first neighborhood. Sampling the second neighborhood without replacement must then avoid at least $`bD-1-k`$ elements.

There are at most $`n^3`$ choices to test, counting the two vertices and the middle base vertex. Since

```math
4^k/(2k+1)\le D\le 4^k,\qquad L\le 8^k,
\qquad D^2/L\ge 2^k/(2k+1)^2 ,
```

the negative term dominates both $`k\log(bD)`$ and $`3\log n`$ as $`n`$ tends to infinity. Fix a choice for which every tested intersection with active endpoints has size at least $`k+1`$. For pairs over distinct nonadjacent vertices each common-neighbor fiber now contributes either zero or at least $`k+1`$. This proves the codegree assertion once $`d`$ grows faster than $`k`$, with $`A=1`$ sufficient for the displayed theorem.

## Orders, degrees and connectedness

Take $`m=\lfloor n/(3bL)\rfloor`$ and $`N=3m`$. We have $`L=\exp(O_A(\sqrt{\log n}))`$, so the remainder $`n-NbL\lt 3bL`$ is smaller than $`N`$ for large $`n`$. Give exactly that many fibers one extra vertex.

Use the Ruzsa–Szemerédi construction with three copies of $`\mathbb Z/m\mathbb Z`$. Choose a progression-free set in the integer interval $`[m/8,m/6]`$ of size at least $`m\exp(-C\sqrt{\log m})`$ by the [Behrend bound](https://arxiv.org/abs/0801.4310). Adjoin $`0,1`$ to get $`S`$. No mixed nonconstant progression occurs for large $`m`$, since twice an interval element minus another is at least $`m/12`$ and twice a small element minus another is at most two. All sums in a progression test are less than $`m`$, so the same holds modulo $`m`$.

For each $`x`$ and $`s\in S`$ take the triangle

```math
(x,0),\quad (x+s,1),\quad (x+2s,2).
```

Each pair in two parts belongs to at most one designated triangle since the differences are $`s`$ or $`2s`$ and doubling is injective on $`S`$. An extra triangle would give $`s+t=2u`$ for members of $`S`$ not all equal, which was excluded. The base is regular of degree $`2d`$ with $`d=|S|`$, and connected using just $`0,1`$.

Consequently $`d/k\to\infty`$. Every two vertices in one fiber have a common neighbor, and each adjacent pair of fibers has an edge between them. Hence the lift is connected. The degree bounds give near regularity and the promised size, since $`d\ge n\exp(-C'\sqrt{\log n})`$ after increasing the constant. For regular examples one may instead take $`m\to\infty`$, $`k=\lceil A\sqrt{\log m}\rceil`$ and $`n=3mbL`$ with no extra vertices. Here $`\log n=(1+o(1))\log m`$ and the same probability estimate applies. Taking $`A`$ larger than any prescribed coefficient proves the last assertion.

## What the obstruction excludes

In a graph in the theorem, any newly added edge whose endpoints already have a common neighbor would have too many common neighbors even if the booksize cap were relaxed to $`r`$. Thus an addition-only improvement would have to use zero-codegree pairs and give each one a triangle using at least two new edges. The examples above actually allow such improvements. For instance take a base edge between $`(0,0)`$ and $`(0,1)`$ and a vertex above $`(\lfloor m/2\rfloor,2)`$. No old common neighbor with either endpoint is possible, because a path of length two between different parts would need a difference in $`S+S`$ or $`2S-S`$, which misses that value. Join the vertex to both ends of a lifted copy of the edge. The two new edges are in one triangle each, and only the chosen old edge gains a triangle. This illustrates why an obstruction to single-edge insertion still falls short of a counterexample to the gap question.

The proof uses the Kneser count from the [earlier example](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos600/sparse-insertion-gap.md) inside independent relabelings of a triangle system. The [finite checks](check_codegree_lift.py) verify the local counts and an explicit small lift. They do not verify the asymptotic estimates or compare extremal values. No Lean verification.
