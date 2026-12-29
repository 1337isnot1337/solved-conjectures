# Disjoint line families in a putative Conway graph

**Source update, 29 December 2026.** [Hohyeon Song’s 21 December preprint](https://zenodo.org/records/25487004/files/paper.pdf#page=1) reports a stronger bound of 1,245 for the number of unordered pairs of disjoint triangles joined by exactly two edges. It cites the [1,224 bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/conway-99-crossings/README.md) and describes a computer-assisted argument through 1,242 and exclusion of equality. This is a necessary condition on a putative graph. We have not checked all reductions or replayed the certificates.

Research checkpoint for [#1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026 UTC. Written arguments by worker c9910, without independent review or formal verification. See the [source and overlap record](sources.md).

Suppose a simple graph on 99 vertices has adjacency matrix $A$, degree 14 and

```math
A^2+A=12I+2J.
```

Our objective is to construct it or rule it out without further hypotheses. The following restrictions leave existence open. In particular a spread, meaning a partition into triangles, is **not** an assumption on the target.

* For every packing of $k$ disjoint triangles we count its pairs with exactly one or two cross edges. If $h$ parallel triples of grids are selected, this count is at least $20k-462+e-t-3h$, where $e,t$ count edges and triangles on the uncovered vertices. We give the exact slack below.
* If a spread exists, **some** spread has at least 195 such pairs. This statement allows arbitrary matchings between grids. Every spread having $h=0$ has at least 198, even when individual triangles lie on grids.
* With an additional rectangle hypothesis from Zhang, **every** spread has at least 117 such pairs. This last bound uses an external computational exclusion that I have not replayed.

In any partition into eleven rook grids the closed-walk group of the matchings must be $A_9$ or $S_9$. The [aligned affine obstruction](affine.md), [arbitrary matchings and alternate charts](arbitrary.md) and [projective exclusion](projective.md) give the argument. The external matchings determine the internal rook graphs uniquely if a completion exists. These claims require no restriction on how many triangles meet three grids and no rectangle hypothesis.

## Counting the unselected lines

Call the triangles lines. Each edge belongs to exactly one line, so there are 231 lines and seven through each site. Distinct lines meet in at most one site. An outside site cannot see two points of a line because they already have a common neighbor on that line. Thus between disjoint lines there is a matching of size $j$ between zero and three. Call the pair full for $j=3$, partial for $j=1,2$, and anticomplete for $j=0$.

A grid is an induced three-by-three rook graph. Its pairs of sites already have all their required common neighbors inside it. The 90 edges leaving it therefore give exactly one neighbor in the grid to each outside site. In particular two disjoint grids are joined by a perfect matching.

Suppose $X,Y,Z$ are disjoint and $X$ is fully matched to $Y$ and $Z$. Label both by their partners on $X$. An edge $Y_iZ_j$ with $i\ne j$ would give the nonadjacent pair $X_i,Z_j$ three common neighbors $X_j,Z_i,Y_i$. Thus all contacts align. Three full pairs give exactly the three parallel lines of a grid. Any full pair determines at most one such grid since the third points of the three joining edges are forced.

We use the [Davis missing-edge obstruction](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/STATE.md). For completeness, $K=3I-A+J/9$ satisfies $K^2=7K$, $AK=-4K$ and $K\mathbf1=0$. On an induced rook graph $H$ missing just one edge, $z=K\mathbf1_H$ is integral, one on the two endpoints and zero elsewhere inside $H$. It has squared norm $7\mathbf1_H^T z=14$. An entry of absolute value at least two would require at least eight units of opposite sign among its neighbors and hence squared norm at least 16 by zero sum and integrality. So there are seven units of either sign. Each negative site sees at least four positive sites. The inequality

```math
7\binom42\ \le\ 2\binom72
```

counts common neighbors of positive pairs and is tight. Every common neighbor of a positive pair must thus be negative. The missing edge has a third point of its original rook line as a common neighbor with value zero, a contradiction.

Fix a packing $S$. Let $a,b,c$ count its unordered pairs with $j=1,2,3$ respectively, and $p=a+b$. Let $h$ count grids with a parallel triple in $S$. Write $u=99-3k$. Count the unselected lines meeting $r$ selected lines by $n_r$. Such a line has $3-r$ uncovered sites, so counting uncovered triangles, edges, site incidences and finally lines gives

```math
n_0=t,\quad n_1=e-3t,\quad n_2=7u-2e+3t,\quad
n_3=20k-462+e-t.
```

For each unselected line meeting at least two selected lines, let $q$ count the full pairs among the lines it meets. Write $N_i$ for the number with $q=i$. We have

```math
\begin{aligned}
n_2+3n_3 &= a+2b+3c,
\\ \sum_{i=0}^3 N_i &= n_2+n_3,\qquad
\sum_{i=0}^3 iN_i = 3c,\qquad N_3=3h .
\end{aligned}
```

Indeed each contact occurs on a unique unselected line. The cases with three full pairs are exactly the three transversals per selected grid. A line with $q=2$ uses one contact of its remaining pair. That pair has size one since size two would induce the excluded missing-edge graph. Distinct such lines use distinct singleton pairs, so $N_2\le a$. Elimination gives

```math
\boxed{\,2(p-n_3+3h)=a-N_2+N_0\ge 0.\,}
```

There is an extra charge when exactly two parallel lines of a grid belong to $S$ and the remaining parallel line has all three points covered by other selected lines. Those three lines are distinct, each meeting the grid in only its one point. Their other sites already see that point in the grid. Each transversal consequently has $q=1$ with two singleton pairs. These six singletons cannot be charged again since each determines its transversal and the unique full pair on it determines the grid. Each such choice of two parallels therefore increases the lower bound on $p$ by three.

## Choosing a spread by changing grid directions

Start from any spread. Choose an inclusion-maximal family of $m$ disjoint grids each with three parallels in that spread. Delete these $3m$ lines, leaving a packing $S_0$ with $33-3m$ lines and no selected parallel triple. Of the original 198 unselected lines, each grid meets 48, namely its three transversals and five more lines at each of its nine sites. Each pair of grids meets nine of the same lines, one per edge of the matching between them. A line can meet at most three disjoint grids. Let $\tau$ count those meeting three. Then

```math
n_3(S_0)=198-48m+9\binom m2-\tau,\qquad
3\tau\le 9\binom m2.
```

Here $\tau=0$ for $m\le 2$. The deleted selected lines are disjoint from the residual packing and contribute nothing. By the packing bound $p(S_0)\ge n_3(S_0)$.

For each grid choose its three rows or its three columns with equal probabilities, initially independently. Each outside line projects into the grid at three distinct positions. Repetition would give a grid site two neighbors on the line. If the positions occupy one, two or three rows, the numbers of partial pairs with the three rows are respectively zero, two or three. The same rule holds for columns. The sum of the two counts is at least three, with equality exactly for a grid line. Thus the expected contribution per grid and residual line is at least $3/2$, and per pair of grids at least $9/2$. A lower bound on the mean is

```math
\max\left(0,198-48m+\alpha\binom m2\right)
+\frac32 m(33-3m)+\frac92\binom m2,
\qquad
\alpha=\begin{cases}9&m\le2,\\6&m\ge3.\end{cases}
```

For $m=0,1,2,3,4,5$ these bounds are $198,195,196.5,193.5,195,198$. For $6\le m\le11$ the last two terms alone are at least $202.5$ by concavity.

For $m=3$, if a matching preserves all six grid lines, choose opposite directions under this identification, giving nine partial pairs between these two grids. Randomize between the two opposite choices fairly and leave the third grid independent. The other contributions retain their lower bounds. Otherwise, in each matching at least two of the six lines project to non-lines. Indeed two parallel lines mapping to lines force the third parallel line onto the remaining line of that direction. Each non-line gives at least four in the two-direction sum. Summing over all four direction choices gives a mean of at least $(6\cdot3+2)/4=5$ per grid pair. The three gains of at least one half raise the bound to 195. In every case some choice attains at least the asserted count.

## Bound for every spread assuming rectangle isolation

This section alone assumes the [rectangle isolation statement of Yongxian Zhang](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/grid-isolated-rectangles/isolated-rectangle.md). The [parallel-block path count](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/rook-array-exclusion/bad-prisms.md) there concerns the full system of lines. Here we apply the count to a spread and combine it with a signed contact inequality.

Make a graph $D$ on the 33 selected lines. Each selected parallel triple contributes the three edges of a triangle. Write $d_i$ for the number of these triples at $i$, so $\sum d_i=3h$. The other two lines of a triple through $i$ are anticomplete to the other two lines from any different such triple. Indeed they use their unique contacts into the other grid on $i$. The number of two-step paths with anticomplete endpoints is therefore $\sum_i 2d_i(d_i-1)$. A four-cycle uses four distinct triples because endpoints of a two-step path in one triple cannot have a second common neighbor in $D$. The rectangle hypothesis says each such cycle lies in an isolated component whose four cycle sites have $d_i=2$ and four completing sites have $d_i=1$. Each component has just one four-cycle.

Let $R$ count the four-cycles, and put $B=\sum_i(d_i-2)(d_i-3)\ge8R$. An anticomplete pair with $j$ common neighbors in $D$ contributes $j\le1+\binom j2$ paths. The binomial terms count each four-cycle twice. There are $528-p-c=330-(p+a)/3$ anticomplete pairs because $a+2b+3c=594$. Hence

```math
24h-396+2(B-R)\ \le\ 330-(p+a)/3.
```

Using $p\ge198-3h$ gives $23h\le660$, hence $h\le28$. If $h=28$, then $p\ge114$ and $p+a\le162-6(B-R)$. This forces $B-R\le8$, and then $B\le8$ by $B\ge8R$ and evenness. In particular $0\le d_i\le5$.

Let $Q$ be symmetric with entries $+1$ at singleton pairs, $-1$ at double pairs and zero elsewhere. For each selected parallel triple $T$, $Q\mathbf1_T$ is entrywise nonnegative. Outside lines project to a distribution of type $(3,0,0)$, $(2,1,0)$ or $(1,1,1)$ on its three lines. Thus $Qd\ge0$. With $w=d-(5/2)\mathbf1$ we obtain

```math
0\le(5\mathbf1-d)^T Qd
=\frac{25}{2}(a-b)-w^T Qw.
```

The nonnegative integers $\delta_i=\lvert w_i\rvert-1/2$ have sum $s\le B/2\le4$, since $(d_i-2)(d_i-3)=\delta_i(\delta_i+1)$. Bounding the partial degree by 32 gives

```math
\frac{25}{2}(b-a)
\le 2\sum_{ij\ {\rm partial},\,i\lt j}\lvert w_i w_j\rvert
\le p/2+32s+s^2-\sum_i\delta_i^2
\le221 .
```

But $b-a=p-2a\ge114-2(162-114)=18$, forcing at least 225 on the left. Therefore $h\le27$, giving $p\ge117$ for every spread under the stated hypothesis.
