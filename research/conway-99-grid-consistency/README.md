# Consistency of intersecting grids in Conway's 99-graph problem

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Evidence and attribution](SOURCES.md) · [Two-agreement exclusion](TWO.md) · [Integer score check](corner_scores.py)

**Research checkpoint, 12 December 2026.** Suppose a strongly regular graph with parameters $`(99,14,1,2)`$ exists. A line is a triangle, and a grid is an induced three by three rook graph. The [two-agreement test](TWO.md) uses the graph parameters alone. The consequences below also use cited research computations. The existence problem is open in this audit.

## At most nine grids through each point

At a point $p$ the neighbors form seven edges. The corresponding seven lines are called axes. Join two axes in $D_p$ when a grid contains both. Two axes determine at most one grid. Indeed the four other corners are forced as second common neighbors of pairs of neighbors of $p$. Thus the edges of $D_p$ are in bijection with grids through $p$. The degree of a line is the number of grids containing it, the same at all three of its points.

Combine [Davis's ten-grid classification](https://github.com/1337isnot1337/conway-99/blob/142736721631af16126eda0ad5b97322f12685f9/research/grids-and-triangles/ten-grid-bound.md#four-patterns-at-the-upper-bound) with [Zhang's four-clique exclusion](https://github.com/mxym/math/blob/f3c75aaec08c6c1f43c3d064af69a3bad85809c6/research/conway-99/unpublished-neighbor-sieve/grid-bound-12.md) and his exclusion of two triangles with exactly one common axis in [the 90-grid archive](https://github.com/mxym/math/tree/4be45914022af7ec9a9ad31e3bc66e0665ae4d09/research/conway-99/grid-bound-90) (`bowtie.md`). Both exclusions concern subgraphs, so extra edges cause no problem.

Davis gives an upper bound of ten and four possible edge sets at equality. In the order of his table, the first two contain all six pairs on $`0,1,2,3`$. The last two contain all three pairs on $`0,1,2`$ and all three on $`2,3,4`$. Thus none survives. Alternatively, [Wu and Peng](https://doi.org/10.5281/zenodo.24834120) exclude the first and third via their degree-six axis. This deduction needs no assumption about automorphisms or lattice minima.

## No marks on a grid with two private lines

A line of a grid is private when it has degree one. At a corner of a grid $G$ select an extra grid through its row and an extra grid through its column, if available. The choices **agree** if they contain the same third axis through that corner. A **mark** means such choices are possible, equivalently the edge of $D_p$ for $G$ belongs to a triangle there. A selection on two rows and two columns chooses one extra grid on each of these four lines. It has four possible agreements.

### Inputs for the count

* [Wu and Peng](https://doi.org/10.5281/zenodo.24834120) exclude six grids on a line. Five imply six. In each of the three fibers of twelve neighbors of a line, the five grids use ten sites in five independent prism components. The remaining two per fiber are matched internally and across each pair of fibers. The cross matchings either give two triangles or a six-cycle. In the latter case the internal edges are diameters, producing a forbidden complete bipartite graph with parts of size three. Thus every line has degree at most four.
* Use [Zhang's four-line exclusions](https://github.com/mxym/math/tree/90c12b533fd07b10e99a6eed1fcd008b43d963d9/research/conway-99/grid-bound-66). The `69` packet forbids extending three rows and one column and forbids two diagonal marks in a two-by-two array. The `67` packet rules out exactly one agreement in a selection on two rows and two columns.

Consequently a grid either has at least three private lines, or has one private line of each direction. In the second case there is just one set of four lines to extend. Every selection on these lines has zero agreements. Indeed, two diagonal agreements are impossible, so there are at most two agreements, on a single line. One agreement is impossible by Zhang. [The remaining two-agreement case is impossible as well](TWO.md). A mark could always be realized by choosing witnesses there and making arbitrary choices on the other two lines. Thus there are no marks anywhere on this grid.

In particular suppose two distinct grids $G,H$ share a line $L$ and at two points of $L$ their perpendiculars lie together in a grid. Then **each** of $G,H$ has just three nonprivate lines, namely $L$ and the two specified perpendiculars. Indeed those three are nonprivate, and both grids have marks, so neither can have a fourth nonprivate line.

## Counting the remaining selections

Write $g$ for the total number of grids and $b$ for the number with exactly two private lines. This is now also the number admitting a selection on two rows and two columns with zero agreements, counting each base grid once. Then

```math
b\ge 6g-363.
```

At a point $p$ let $e$ be the number of edges of $D_p$ and $h$ its number of degree-one vertices. Then $e+h\le 11$. For $h\le 2$ this follows from $e\le 9$. The leaves account for at most $h$ edges. For $h=3,4,5$ the other vertices span at most $5,3,1$ edges respectively by the four-clique exclusion and simplicity. For $h=6$ the sum of degrees is at most ten. Seven leaves are impossible.

Let $n_1$ be the number of private lines. Summing over points counts each grid nine times and each private line three times. Counting private lines by grids gives $n_1\ge 3g-b$. Hence

```math
99\cdot11\ge9g+3n_1\ge18g-3b.
```

Thus $g=66$ would require at least 33 such grids. Excluding the zero-agreement selection would give $g\le60$. The count gives no positive lower bound for $g$.

### An earlier count without the two-agreement test

The following variant uses the bound of ten at a point and omits the new test. Let $b_0$ count base grids admitting a zero-agreement selection. In this variant $b_0$ need not yet equal $b$. The estimate is

```math
234g - 39b_0 \le 99\cdot 144,
\qquad b_0\ge 6g-365.
```

For a grid with two private lines outside $b_0$, every selection gives at least two agreements. No two marks can be diagonal, so the possible marks are exactly two corners on a common line $L$, and every selection agrees at both. Each of the three lines through these two corners has degree two. Indeed, keeping one extra grid fixed at an agreement, it determines the perpendicular of the other extra grid there. Two intersecting lines determine at most one grid, so varying either grid destroys that agreement.

For each corner, sort the two line degrees into $`i\le j`$. Use the following scores.

| Degrees | Score |
| --- | --- |
| Both one | 39 |
| One and two | 33 |
| One and at least three | 26 |
| Both two, marked | 22 |
| Both two, unmarked | 12 |
| All other cases | 13 |

At a point sum over edges of $D_p$. The [integer checker](corner_scores.py) enumerates labeled simple graphs on seven vertices up to ten edges, retaining nondecreasing degrees at most four. Each isomorphism class has such a labeling. It discards four-cliques and pairs of triangles meeting in exactly one vertex. For edge counts from zero through ten the maxima are

```math
0,\ 39,\ 78,\ 117,\ 144,\ 144,\ 144,\ 143,\ 143,\ 143,\ 143 .
```

For a grid sum over all nine pairs of one row and one column. Ignoring marks can only decrease the score. For sorted private counts $`(0,3),(1,2),(1,3),(2,2),(2,3),(3,3)`$ the respective lower bounds are $`234,234,273,273,312,351`$ by trying all degree triples. For $`(1,1)`$ the unrestricted lower bound is 195. Outside $b_0$ we can put the marks in the first row and use row degrees $`(2,d,1)`$ and column degrees $`(2,2,1)`$. For $`d=2,3,4`$ the bounds are $`239,234,234`$. This proves the inequality. The rounded form follows from integrality since $`99\cdot144/39=365+7/13`$.

The point score only needs the bound of ten at a point. Run `python3 -B -S corner_scores.py` from this directory to check the two local enumerations. No full graph is supplied and these checks do not certify the cited computations.
