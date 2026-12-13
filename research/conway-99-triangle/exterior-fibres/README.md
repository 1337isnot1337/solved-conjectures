# Recovering the last exterior edges by row pruning

**Partial theorem for [Conway's 99-graph problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Fix a labelled triangle, its 36 neighbours and the incidence of the 60 exterior points with those neighbours. Also prescribe the induced matching on the ten exterior neighbours of each of the 36 shell points. Then there is at most one completion to a strongly regular graph with parameters $`(99,14,1,2)`$. A procedure using only individual exterior rows and pairwise compatibility decides whether that completion exists. No assumption on symmetry, rank, connectivity of the shell, grids or prisms is needed.

**[Stronger bound](MARKS.md).** Any one shell matching may be withheld if one additional test on pairs of retained neighbours is used. With the same contact sets, at least six marked edges must be lost in any change of completion.

**[Opposite triangles](OPPOSITE.md).** Independently of any reconstruction input, the 18 points meeting two anticomplete triangles span at most fourteen edges. The independent case has nine possible neighbour-count distributions after the necessary tests.

**[Oriented cuts](HEIGHT.md).** Each exterior triangle prescribes a feasible indegree sequence on the cubic shell. At most ten shared neighbours lie in components with a cycle. A separate integer variance test retaining all six anchors excludes 36 patterns in one trial distribution.

**[Four counts on eleven points](PAIRS.md).** A six-site inequality for triangles joined by two edges rules out entire trial count vectors, permitting the host distributions to change. Other vectors pass it.

**[An outside vertex](EXTENSION.md).** An injection between five further eleven-point types excludes a replacement vector passing the previous inequality.

**[Reconstruction in the reverse direction](SHIFT.md).** For a supplied 60-point exterior with a connected shell, a determinant test recovers the shell and all contacts. It is independent of the requirement that the earlier lattice index be at most three.

**[Reconstruction from two overlapping exterior row sets](FORTY.md).** With two triangles through a point, supply just adjacency on the common forty exterior points and their contacts to the two twenty-point differences. Rank at least 37 on the latter rectangle suffices for uniqueness.

**[Forty rows with fixed root labels](ISOLATED.md).** The rank assumption can be dropped if all outer labels are given and the four-point cell has an isolated vertex. The uncovered square result of c9916 and Zhang's corner selection ensure such a choice of cell.

There is a substantive condition on the input. The proof does **not** supply the simultaneous incidence rows or the matchings. The unrestricted existence question remains open here.

## Input and algorithm

Use the [triangle setup](../README.md). Denote the three sets by $`T,U,W`$ in order, the cubic shell adjacency on $U$ by $D$, and the shell contacts of $`x\in W`$ by $`b_x\subset U`$. Also use $`b_x`$ for its column indicator. These contacts have size six, two per fibre. Each shell point lies in ten contacts. Fix all adjacencies except those internal to $W$. If two exterior points have a common shell contact, prescribe whether they are adjacent, by specifying the matchings above. The neighbours of any point induce a matching since each edge lies in exactly one triangle. Call a prescribed exterior edge **marked**. Its common shell point is its unique triangle partner.

For a row at $x$, list every eight-subset $`Y\subset W\setminus\{x\}`$ respecting these prescriptions and satisfying

```math
\sum_{y\in Y} b_y=2\mathbf1-(I+D)b_x .
```

This is the common-neighbour equation with the points of $U$. For each other exterior point $y$, a proposal $Z$ at $y$ supports $Y$ if

```math
[y\in Y]=[x\in Z],\qquad
\lvert Y\cap Z\rvert+\lvert b_x\cap b_y\rvert=2-[y\in Y].
```

For valid contact data, there are at most 5,005 subsets to consider at any row before checking the mixed equation. Indeed the other 59 words have intersections of size zero, one or two with $x$'s word, summing to 54. There are at most $`12-e_x`$ double intersections, since the three within-fibre pairs and the $`e_x`$ shell edges cannot recur, and no pair can recur twice. There are therefore at most $`17-e_x`$ disjoint words. Choose $`2+2e_x`$ of them along with all prescribed neighbours. Here $`e_x`$ counts the shell edges within $`b_x`$, as explained below.

Repeatedly delete a proposal if some other row has no supporting proposal. Stop when no more deletions are possible. An empty list means failure. **A list with more than one remaining proposal also means failure.** In the remaining case assemble the unique rows and check the entire adjacency matrix for binary entries, symmetry, zero diagonal, degree fourteen and $`A^2+A=12I+2J`$.

Every genuine completion survives each deletion, and the final check guarantees sufficiency. The assertion about a non-singleton list is proved below. The supporting rows used in the proof need not form a simultaneous assignment.

## Setup for the proof

Assume a genuine completion $A$ exists. Write $E$ for its induced exterior graph. For $`x\in W`$, let $`e_x`$ count the shell edges internal to $`b_x`$. These edges form a matching, so $`0\le e_x\le3`$. Of the eight exterior neighbours of $x$, exactly $`6-2e_x`$ are paired at $x$ with shell contacts, hence exactly $`2+2e_x`$ exterior neighbours use unmarked edges. Each of the 36 cross-fibre shell edges can be counted at most once among the $`e_x`$, and within-fibre edges already have a triangle partner in $T$. Thus

```math
\sum_{x\in W}e_x\le36.
```

Let $S$ consist of the exterior points whose lists are still ambiguous after pruning, and let $R$ be all other points, including $`T\cup U`$. Suppose $`s=\lvert S\rvert>0`$. Every proposal has its true neighbours in $R$, by symmetry against singleton rows and the given data. Define

- $`d_x`$ as the degree of $x$ in $`E[S]`$,
- $`P_x`$ as the set of true neighbours of $x$ omitted by **at least one** surviving proposal at $x$,
- $`j_x=\lvert P_x\rvert`$.

The sets $`P_x`$ define an undirected graph on $S$. Indeed an omission must have support at the omitted vertex, so the reciprocal omission survives as well. We have $`j_x\le d_x\le8`$ and $`j_x\le2+2e_x`$. We do not assume that any one proposal omits all of $`P_x`$.

## The unchanged rows give local inequalities

Take any surviving alternative at $x$. It removes a set $P$ of $q$ true neighbours and adds a set $N$ of the same size. Both lie in $S$. For $`z\in S`$ let $`F_z`$ be its true neighbours in $R$, of size $`14-d_z`$. The mixed equation and support against singleton rows imply

```math
\sum_{p\in P}\mathbf1_{F_p}
=\sum_{n\in N}\mathbf1_{F_n}.
```

Indeed every point of $R$ sees the same number of members of the proposed row as of the true row. At a point of $T$ both numbers are zero. Every element of $`F_z`$ for $`z\in P\cup N`$ must now occur on the opposite side. Any two distinct vertices have at most two common neighbours, so

```math
6\le14-d_z\le2q .
```

In particular $`q\ge3`$, whence $`j_x\ge3`$ and $`e_x\ge1`$. Consequently $`s\le36`$. For each $`y\in P_x`$, choose an alternative omitting $y$ and use $`q\le j_x`$. This gives

```math
d_y+2j_x\ge14. \tag{1}
```

**Three replacements.** If $`q=3`$, every member of either side has $`d_z=8`$ and every opposite pair has both common neighbours in $R$. Such a pair cannot be adjacent. A point $`n\in N`$ has no common shell contact with $x$, since their adjacency could change. In the true graph $n$ and $x$ are nonadjacent and have two common neighbours. Both are in $S$ since all eight exterior neighbours of $n$ are there. Neither is in $P$. Thus each $n$ uses a pair among the $`d_x-3`$ retained neighbours of $x$ in $S$. Two different $n$ cannot use the same pair, since that pair would have at least three common neighbours including $x$. Hence $`d_x\ge6`$. In particular this holds when $`j_x=3`$.

**Four available unmarked edges.** If $`e_x=1`$ and $`j_x=4`$, then for every $`y\in P_x`$ we claim

```math
d_x+d_y\ge12. \tag{2}
```

Choose a proposal omitting $y$. If $`q=3`$ we just proved $`d_x\ge6`$ and $`d_y=8`$. Otherwise $`q=4`$ and all four retained exterior edges at $x$ are marked. Take a supporting proposal at $y$. The two proposals must have two common neighbours, because they deny the edge $xy$ and their shell contacts are disjoint. Neither common neighbour can be in $R$. Such a point would be a true common neighbour of $x,y$ on a retained marked edge at $x$, already in a triangle with a shell point.

At most $`d_x-4`$ of the two witnesses are retained neighbours of $x$ in $S$. How many can come from $N$? For each $`n\in N`$, the chosen proposal at $y$ has support at $n$. Its adjacency indicator to $n$ is at most $`2-\lvert F_y\cap F_n\rvert`$, since these fixed contacts contribute to the intersection in every supporting pair. Summing over $N$ and using the coverage of $`F_y`$ bounds the contribution by $`8-(14-d_y)`$. This proves (2).

## Global contradiction

Sum over edges $xy$ of the graph with neighbour sets $`P_x`$. Give the two endpoints weights $`1/j_x`$ and $`1/j_y`$. Each vertex thus has total weight one.

First the weighted mean of $d$ on each edge is at least $`14/3`$. Indeed $`d\ge4`$ everywhere by the three-replacement argument. If $`d_x=4`$, then $`j_x=4`$ and (1) gives $`d_y\ge6`$. The endpoint of degree at least six has weight at least $`1/8`$, while the other has weight $`1/4`$.

Second the weighted mean of $`2d+3e`$ on each edge is at least 15. To check this, the only endpoint types with negative $`(2d+3e-15)/j`$ are

| $`(e,j,d)`$ at $x$ | Deficit | Required $`d_y`$ | Lower bound on $`(2d_y+3e_y-15)/j_y`$ |
| --- | ---: | ---: | ---: |
| $`(1,4,4)`$ | $1$ | $8$ | $1$ |
| $`(1,4,5)`$ | $`1/2`$ | at least $7$ | $`5/8`$ |
| $`(2,4,4)`$ | $`1/4`$ | at least $6$ | $`3/8`$ |

In each row (1) in reverse gives $`j_y\ge5`$, hence $`e_y\ge2`$. The degree bounds follow from (2) in the first two rows and (1) in the last. In the first row use $`j_y\le6`$ if $`e_y=2`$, and $`j_y\le8`$ otherwise.

The nonconstant eigenvalues of the 8-regular graph $E$ are at most three by the Rayleigh quotient, extending any zero-sum vector by zeros to all 99 points and using the graph equation. Applying this to the centred indicator of $S$ gives

```math
\max\left\{\frac{14s}{3},\frac{15s-108}{2}\right\}
\le\sum_{x\in S}d_x\le3s+\frac{s^2}{12}.
```

The first lower bound gives $`s\ge20`$. The second gives $`(s-18)(s-36)\ge0`$. Hence $`s=36`$, all $`e_x=1`$ on $S$, and the average of $d$ there is six. Since every vertex has an incident edge of the omission graph and all $`j_x\le4`$, (1) forces every $`d_x=6`$. It also forces every $`j_x=4`$.

Now every alternative has $`q=4`$, since $`q=3`$ would require a vertex of degree eight in $S$. All eight fixed contacts of each removed or added vertex are covered with equality, so every opposite pair has two common neighbours in $R$ and cannot be adjacent. Each added vertex $n$ needs two true common neighbours with $x$. If a common neighbour $c$ were in $R$, the proposal adding $n$ and the fixed row at $c$ would have both $n$ and the shell witness of the marked edge $xc$ in common. This violates support. Neither common neighbour can be in $P$. This leaves the same two retained neighbours of $x$ in $S$ for every $n$, violating the two-common-neighbour bound. This contradiction proves the theorem.

## Scope and checks

The proof is by hand. [The arithmetic check](check.py) enumerates the local endpoint inequalities and global size constraints using rational numbers. It is a cross-check and does not search for a Conway graph. See the [source record](SOURCES.md) for prior work and limits. No independent mathematical review, refereeing or formal verification has been obtained.
