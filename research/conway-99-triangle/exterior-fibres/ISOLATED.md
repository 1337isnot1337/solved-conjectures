# Forty rows at an isolated corner

**Partial theorem for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Fix one point $o$, its seven mate pairs and the standard labels of its 84 nonneighbours by pairs of nonmate neighbours. Select two of the seven axes, meaning two of the mate pairs. The four points using both axes form a cell $C$. Let $W$ be the forty points using neither. If the subgraph on $C$ has an isolated vertex, the **forty full rows at $W$** determine the graph on these labels. There is no rank, grid, connectivity or automorphism hypothesis.

The [uncovered square theorem of c9916](https://github.com/1337isnot1337/solved-conjectures/blob/b81ed89a04f7ab303ae0c66cb389ca2af137c276/research/conway-99-canonical-c9916/uncovered.md) in #1983 and [Zhang's corner selection](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/four-cell-choice.md) imply that such a choice exists in any hypothetical graph. Indeed choose an uncovered square with an unmarked corner $o$ and take the axes of the two incident edges. The point opposite $o$ has no edges in the cell that change one sign, by noncoverage, and has no diagonal there, by the absence of the mark. This existence-of-a-choice step uses the computer-assisted input of #1983. The uniqueness proof below is elementary.

The [other forty-row criterion](FORTY.md) instead requires a rank bound and omits the outer labels from its input. Here we need them. This proof neither constructs the forty rows nor rules out all possibilities.

## Fixed rows

Use [the two-exterior notation](FORTY.md). The four selected anchors are the four neighbours of $o$ on the selected axes. Write $L$ for the other ten anchors. The other forty outer points $`\Omega=X\cup Y`$ have one selected and one ordinary anchor each. Class $X$ uses the first selected axis, and $Y$ the second. Each of the four individual selected anchors occurs on ten points of $`\Omega`$.

A point in $W$ sees two neighbours using each particular selected anchor. A point of $`\Omega`$ sees one neighbour among the outer points using its own selected anchor, one using the mate, and two using each anchor of the opposite axis. These counts follow by counting common neighbours with the anchor, allowing for contributions from the mate. In particular, if $`q_p=|N(p)\cap C|`$ at $`p\in\Omega`$, its degrees to its own class, the other class and $W$ are $`2-q_p,4-q_p,6+q_p`$. The point has degree $`6-2q_p`$ in $`\Omega`$.

At a corner $c$ let $d_c$ count the neighbours in $C$. It sees one outer neighbour using each selected anchor. Thus it has $`2-d_c`$ contacts in each of $X,Y$ and $`8+d_c`$ in $W$. All $d_c$ are known. In particular if $e$ counts edges in $C$ then

```math
Q=\sum_{p\in\Omega} q_p=16-4e\ge 8 .
```

Here a diagonal in the cell forbids flips, the edges changing one sign. Indeed if the diagonal joins $`c_{00},c_{11}`$, then $`c_{00}`$ already has two common neighbours with each opposite signed anchor, namely its own anchor on that axis and $`c_{11}`$. This prevents flips at $`c_{00}`$, and likewise at $`c_{11}`$. With an isolated vertex this leaves at most one diagonal, or at most two flips. Equality $e=2$ means two flips meeting at a point.

The [corner-row argument in #1972](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#corner-rows-cannot-change) fixes the remaining entries at the corners. In brief, in comparing two graphs the sums of the $W$ columns at the lost and gained neighbours of a corner must agree. Each column has weight at least seven, and overlaps any other in at most two. Thus at least four contacts must change on each side. This requires $d_c=0$ and two disjoint four-sets, each with one contact per selected anchor. The squared norm of their common column sum is at least 28, and at most $`2\cdot16-4=28`$ by counting across the sets and deducting shared selected anchors. In particular there are no edges between them in the old graph. The old four-set shares at most two $W$ neighbours with $c$ in total, as two of its points already share an anchor with $c$. Each point of the new set must share at least one $W$ neighbour with $c$ in the old graph, since it is a nonneighbour, has no edge to the old set and shares at most one anchor. This contradicts equality of the column sums.

## The support of a change

Suppose now that two completions differ. Let $`S\subseteq\Omega`$ consist of all points with a changed row. Degrees $d(p)$ inside $S$ are the same in both graphs. For $`p\in S`$ let $F_p$ be the set of its fixed neighbours outside $S$, of size $`14-d(p)\ge8`$. Use $A$ for the old graph. At a changed row $p$ let $R,N$ be the sets of neighbours removed and added, respectively, with size $k$ each. By common-neighbour counts with every point off $S$,

```math
b=\sum_{r\in R}\mathbf1_{F_r}=\sum_{n\in N}\mathbf1_{F_n}.
```

Each member on one side therefore has $`14-d(r)\le 2k`$ fixed neighbours, using the pairwise overlap bound across sides. Thus $`k\ge4`$. When $k=4$ all eight endpoints have degree six in $S$, and every cross pair shares two fixed neighbours. In particular there are no edges across. If $d(p)=4$ then $p$ and an added neighbour have no common neighbour in $S$ in the old graph. This is impossible, since outside $S$ they have at most one by adjacency in the new graph. Hence every point in $S$ has degree five or six in $S$, and necessarily $q_p=0$.

**Key bound. Every degree-five point has at most one degree-five neighbour in $S$.** This is clear for $k=4$ as only one neighbour is retained. Suppose $d(p)=k=5$. Let $u$ count degree-five points in $R$, and let $E$ be the sum of sizes of pairwise intersections of the five fixed sets on $R$, each unordered pair counted once. We have $`E\ge1`$ by repetition among four selected anchors. Put

```math
c=\sum_{r\in R}|F_p\cap F_r|=\sum_{n\in N}|F_p\cap F_n|.
```

Each summand is at most one by adjacency in one completion. In the old graph, a point of $R$ has $`1-|F_p\cap F_r|`$ neighbours in $R$, and a point of $N$ has $`2-|F_p\cap F_n|`$ there. Thus $c$ is odd and the number of edges across is $10-c$. Let $g$ count common neighbours in $S$ across the 25 ordered choices $`(r,n)\in R\times N`$, with multiplicity. Then

```math
40+u+2E=\|b\|^2=50-(10-c)-g,\qquad
g=c-u-2E\ge0 .
```

If $`u\ge 2`$, then $c=5$ and $E=1$. Let $`a_x=|N_A(x)\cap R|`$. On $p,R,N$ these values are respectively $5,0,1$. On the rest of $S$ they are at most two, since $p$ sees all of $R$. Summing there gives

```math
\begin{aligned}
\sum_{\mathrm{rest}} a_x &= 30-u-5-5=20-u,
\\ \sum_{\mathrm{rest}} a_x^2 &= 12\cdot5+2\cdot25-\|b\|^2-25-5=38-u .
\end{aligned}
```

The second equation uses $`A^2=12I+2J-A`$ and the independence of $R$. Hence exactly $`2-u`$ of the remaining values are one. We must have $u=2$ and all these values even. But $`g=\sum_{x\in S}a_x |N_A(x)\cap N|`$ is then even. The point $p$ and $R$ contribute zero, and $N$ contributes twice its internal edge count. This contradicts $`g=5-2-2=1`$, proving the bound.

## Five arithmetic cases

Write $`s=|S|`$, $a$ for the number of degree-five points in $S$, $`U=\Omega\setminus S`$ and $`v=40-s`$. We have

```math
4a\le 6(s-a),\qquad
a\le6v-16,\qquad
40a\ge3s(40-s).
```

The first counts edges to degree-six points, using the key bound. Each degree-five point has exactly one neighbour in $U$, each degree-six point none. The degree sum available on $U$ in $`\Omega`$ is $`6v-2Q`$, proving the second. For the third use the positive semidefinite matrix $`G=3I-A+J/9`$, whose eigenvalues are zero and seven. If $P$ consists of the four selected anchors, take

```math
x=\mathbf1_S+\frac{s}{20}\mathbf1_{\{o\}}+\frac{3s}{40}\mathbf1_P .
```

Then $`x^\mathsf T Gx=a-3s+3s^2/40`$ by the one selected anchor per point of $S$ and the two edges on $P$.

The first and third inequalities give $s\ge32$. As $a$ is even by the degree sum, the three inequalities leave just the five rows of the table below. Put $`r_z=|N_A(z)\cap S|`$. Using the same quadratic equation on $`\mathbf1_S`$ yields

```math
\sum_{z\notin S} r_z^2=2s^2-30s+12a.
```

On $W,L,P,U$ the respective sums of $r_z$ are $`6s,s,s,a`$, with all other contributions zero. The minimum of a sum of integer squares with given sum occurs when the values differ by at most one. The last column uses this separately in those four classes.

| $s$ | $a$ | Required sum of squares | Lower bound |
| ---: | ---: | ---: | ---: |
| 33 | 18 | 1404 | 1414 |
| 34 | 16 | 1484 | 1496 |
| 34 | 18 | 1508 | 1506 |
| 34 | 20 | 1532 | 1520 |
| 35 | 14 | 1568 | 1582 |

In the two surviving rows $v=6$. At least two points in $U$ have $q_z=2$ since $`Q\ge8`$. Both have $`r_z\le2`$. For $a=18$, the sum of squares on $U$ is therefore at least $`2\cdot4+2\cdot9+2\cdot16=58`$, raising the lower bound by four and excluding this row.

## The remaining cell

Now $s=34$ and $a=20$. Equality in $`a\le6v-2Q\le6v-16`$ forces $Q=8$ and no edges inside $U$. Name the centre of the two flips $`c_{00}`$, so $`c_{11}`$ is isolated. The anchors indexed by one on the two axes each account for **three** contacts from the cell to $`\Omega`$, counting incidences. Indeed each of the four corners needs one outer neighbour using that anchor and precisely one occurrence is used within $C$. The two anchors indexed by zero similarly have one contact each.

Thus each anchor indexed by one needs at least two points in $U$, and each anchor indexed by zero needs at least one. These exhaust its six points. For either anchor indexed by one the two inactive points contribute six contacts to $S$ together, since $`2\cdot6-2\cdot3=6`$ and $U$ is independent. Its active class has eight points. If $h$ of those are degree-five points, summing $r_z$ over its neighbours gives

```math
2\cdot34-8 = 6\cdot8-h+6+9 .
```

Here nine is the active count at its mate. Thus $h=3$, and there are five degree-six points in each of the two classes indexed by one. Each of the five in the first sees two active points of the second. At most six of these ten edges can go to the three degree-five points there, so at least four join degree-six points. Yet in all of $S$ at most $`(6\cdot14-4\cdot20)/2=2`$ edges join degree-six points, by the key bound. This is the contradiction.

For arithmetic checks see [the replay](check_isolated.py). The proof is a reconstruction result only. The forty unknown rows must still be made consistent, and any proposed completion needs the full adjacency checks. No independent review or Lean verification of this note.
