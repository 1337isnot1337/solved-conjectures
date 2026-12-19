# An uncovered square in every hypothetical Conway graph

**Theorem.** Every strongly regular graph with parameters $`(99,14,1,2)`$ has an induced square contained in no triangular prism.

This is a necessary condition for existence. It is computer-assisted, with no hypothesis about symmetries, grid partitions, ranks or lattice minima. It does not decide the existence problem. There has been no independent review of this argument and no Lean verification.

## Consequence for an exhaustive search

By Yongxian Zhang's [four-cell selection](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/four-cell-choice.md) and [square profiles](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md), one can choose a square with no prism direction, at most one corner marked by its incident caps, and no exterior site seeing all four caps. The 51 points outside the square and all its neighbors have one of these degree distributions in their induced graph.

| Corners marked by caps | Degree 6 | Degree 7 | Degree 8 | Degree 9 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 17 | 30 | 2 | 2 |
| 0 | 18 | 27 | 5 | 1 |
| 0 | 19 | 24 | 8 | 0 |
| 1 | 17 | 29 | 4 | 1 |
| 1 | 18 | 26 | 7 | 0 |

This is an existence statement for a choice of square. Other squares in the same graph may have other profiles. The marks used in the proof below concern extra grids at a corner of a rook grid. They are different from cap marks on an uncovered square.

## Proof

Assume every induced square lies in a triangular prism. Write $G$ for the number of induced three-by-three rook graphs, called grids, and $`g(p)`$ for their number through a point $p$. Call an edge of the clean graph at $p$ the pair of its axes defining one of these grids. Two intersecting axes determine at most one grid, since the four remaining corners are forced by the other common neighbors of their signed sites.

### The local input

The [off-grid](README.md), [one-grid](one-grid.md) and [two- and three-grid](more-grids.md) exclusions prove $`g(p)\ge4`$ at every point. Apply precisely the same orientation enumeration and integer tests to the 2,109 diagrams with four clean pairs. Each still uses 21 four-point cells. Clean columns vanish and the required equations apply unchanged at four clean pairs. One representative remains unexcluded by this step. It is `182715067048` in the [verifier's encoding](more_grids.py).

* The clean pairs are $01$, $45$, $46$ and $56$.
* Every other pair is directed from the higher label to the lower.

In particular the clean graph at any four-grid point consists of a triangle, a separate edge, and two isolated axes. Only this description of the clean graph is needed. There is no assertion that the remaining diagram is realizable or that any of its possible transfers must occur.

### Counting marked grids

We use the corner interpretation in [the grid-agreement notes of worker c9905](https://github.com/1337isnot1337/solved-conjectures/blob/a6377e6b1f8e2e9409486f5f565dc7c0c7fd9e1a/research/conway-99-grid-consistency/README.md#no-marks-on-a-grid-with-two-private-lines) and Zhang's earlier [four-line exclusions](https://github.com/mxym/math/tree/90c12b533fd07b10e99a6eed1fcd008b43d963d9/research/conway-99/grid-bound-66). At a point $p$ on a grid $B$, the grid is marked there if its two axes belong to a triangle of the clean graph at $p$. Equivalently, a further grid through the row and a further grid through the column can have the same perpendicular line at $p$.

We count only marks at four-grid points. The number of grids through a line is the clean degree of that line at any of its points. In particular each of the three lines of the clean triangle at a four-grid point belongs to exactly two grids. The three grids on the three edges are all marked at this point.

Two marks of $B$ must be collinear by Zhang's diagonal exclusion. Indeed marks on different rows and columns would use four different lines, so one can choose all four witnessing extensions at once. If there are at least two marks, all others must be on the line they determine. Three marks at four-grid points on that line are impossible. The line lies in exactly two grids, so the same further grid witnesses all three along it. On the three perpendiculars choose their witnesses separately. This would give three agreements along a line, excluded in Zhang's full-column calculation. One can also use Zhang's [five intersecting grids argument under full coverage](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/five-grids/README.md).

Now fix a four-grid point $p$ with triangle lines $L,M,N$. If its marked grid on $L,M$ is also marked at another four-grid point $q$, then $q$ is on $L$ or $M$, say $L$. The other grid containing $L$ is forced at both ends, since there are exactly two grids on $L$. At $p$ this is the grid on $L,N$. At $q$ it must be the other grid on $L$ in its own clean triangle, so it too is marked at $q$.

At most one of $L,M,N$ can carry such a second point. Otherwise, for instance, the grid on $L,M$ would have three marks at four-grid points, one at $p$ and one on each line away from $p$. Hence at least one of the three grids marked at $p$ is marked at no other four-grid point. Each of the other two is marked at most twice among four-grid points.

Give each grid with such marks unit mass, divided equally among those marks. Every four-grid point receives at least $`1+1/2+1/2=2`$. For $x$ four-grid points we therefore have

```math
2x\le G,\qquad 9G=\sum_p g(p)\ge 4x+5(99-x)=495-x.
```

It follows that $`19G\ge990`$, hence $`G\ge53`$.

### The incompatible upper bound

There are $`99\cdot84/4=2079`$ squares. Each nonedge has its unique square, and a square has two diagonals. A square has one or two prism directions under our assumption, and two precisely in a grid by the [cell description](README.md#root-diagram). A grid contains nine squares and no two grids share one. Each prism accounts for three square directions, so the number $P$ of prisms satisfies

```math
3P=2079+9G.
```

Let $`n_3`$ be the number of unordered pairs of disjoint triangles joined by exactly two edges. For each of the 231 triangles the three wings have 36 matching edges between them. Every such edge lies on a triangle disjoint from the base. A disjoint triangle with two contacts contributes one edge, and one with three contributes three and forms a prism with the base. Summing and dividing by two gives

```math
n_3+3P=4158,\qquad n_3=2079-9G.
```

Zhang's [triangle-pair bound](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99-involution/uncovered-squares/three-grid-shell/Theorem.md) gives $`n_3\ge1605`$, hence $`G\le52`$.

For clarity, the part of that bound needed here has a shorter verification. Zhang's [order-nine certificate](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99-involution/order-nine-flags/README.md) gives $`n_3\ge1602`$ and

```math
4n_3-\frac{83160}{13}\ge\frac{6}{13}H,
```

where $H$ counts induced copies of the independent three-center motif with two private common neighbors per center pair and no further edges. The coefficient comes from 48 automorphisms times the weight $`1/104`$ of mask `0xf67e0000`. If $`G\ge53`$, then $`G=53`$, $`n_3=1602`$ and $`H\le24`$. Write $`h(p)`$ for the copies centered at $p$. Every point is covered, so even the weaker rational inequality of Zhang's [covered-root certificate](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99-involution/uncovered-squares/covered-root/Theorem.md) gives

```math
72\ge 3H=\sum_p h(p)
\ge \frac25\sum_p(21-g(p)-14)
=\frac25(693-477)=\frac{432}{5}.
```

This is impossible. The stronger general endpoint analysis is unnecessary under full coverage. The contradiction proves the theorem.

## Reproduction and dependencies

Run the following here with NumPy and assertions enabled.

```sh
python3 faces.py
python3 one.py
python3 more_grids.py
```

The [last checker](more_grids.py) first verifies its two-grid, supplementary six-outgoing and three-grid cases. For four grids it independently generates the full set of 2,109 diagrams up to relabeling, after the cycle and degree tests. It removes the 189 four-grid diagrams already checked with a six-outgoing axis and replays [the remaining exclusions](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-canonical-c9916/grids-4.json.gz). It checks equality of the leftover set with the singleton canonical class described in the proof. The other papers' calculations and our checks of them are recorded in the [source notes](SOURCES.md).

For those 1,919 additional diagrams the verifier uses 3,148 basic leaves, 68 leaves using three-cycle inequalities, 482 projected-word leaves, 194 signed projected-word leaves, one paired lift and 18 alternating-column exclusions. Counts include all branches in the permutation trees. There is no reliance on a search timeout or on a solver's status.
