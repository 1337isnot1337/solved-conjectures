# Signed extension counts when a triple occurs

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Exchange inequality](JOINT.md) · [Twelve rows](signed.cuts) · [Recount](signed.py)

**Partial result, 12 December 2026.** A signed eigenvector argument bounds edges among the outside vertices that have at least two neighbors in a dense nine-set. With a triple contact the bound drops from five edges to one in the main degree pattern. The resulting inequalities reject a trial distribution even after repairing its exchange deficit. Existence of a Conway graph remains unresolved.

## Integral negative eigenvectors of squared norm 28

Suppose $A$ is a Conway adjacency matrix, so that $A^2=12I+2J-A$. Write an integral eigenvector of eigenvalue $-4$ and squared norm 28 as $y-x$, with nonnegative integral parts of disjoint supports $Y,X$. The two parts have equal entry sum $m$ by orthogonality to the constants. Write

```math
u=\sum_i\binom{x_i}{2},\qquad v=\sum_i\binom{y_i}{2},
\qquad e=\frac12 y^TAy.
```

Choose the overall sign so $u\le v$. Thus $e$ is the sum over the edges in $Y$ of the products of the endpoint weights. There are only three possibilities under these necessary conditions.

| $m$ | $u$ | $v$ | Upper bound for $e$ |
| ---: | ---: | ---: | ---: |
| 14 | 0 | 0 | 5 |
| 13 | 0 | 1 | 1 |
| 12 | 1 | 1 | 2 |

The first row is [c9911's two-sided bound](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/JOINT.md). Here is the extension to unequal weights.

Put $a=x^Tx=m+2u$ and $b=y^Ty=m+2v$. Then $m+u+v=14$. The same auxiliary vector as in that bound satisfies

```math
p=Ax-4y=Ay-4x,\qquad
x^TAy=2e+4b,\qquad x^TAx=2e+4(b-a).
```

Indeed the two expressions for $p$ agree by the eigenvector equation. At every site at least one expression is nonnegative since the supports are disjoint. On $X$ and $Y$ respectively it gives the internal weighted degrees. Summing and expanding the square using the adjacency identity gives

```math
\mathbf1^T p=10m,\qquad p^Tp=2m^2+16a-20b-18e.
```

Write $s$ for the total number of sites in the two supports. The sum of $p$ there is at most $x^Tp+y^Tp=4e+4(b-a)$. Use $p_i^2\ge p_i$ on those sites and $p_i^2\ge3p_i-2$ elsewhere. Both use integrality. Consequently

```math
\begin{aligned}
p^Tp&\ge30m-2(99-s)-8e-8(b-a),
\\ 10e&\le 2m^2-30m+142-20(v-u)-2s
\\ &\le 2(m-9)^2+8-20(v-u).
\end{aligned}
```

The last step uses $s\ge2m-u-v=3m-14$ since a positive entry $j$ costs $j-1\le\binom{j}{2}$ sites compared with unit entries.

Each entry is at most $m/4$ by the two expressions for $p$. If $m\lt 8$ this forbids the necessary repeated weight. For $8\le m\le10$, weights are at most two and $v\ge2$. Two sites of weight two in $Y$ each see at least eight mass in $X$. They have at least $16-m\ge6$ common mass there but share at most two sites of weight at most two. For $m=11$ the last displayed bound is negative since $v-u\ge1$. The same bound leaves just the three displayed profiles with edge bounds $5,2,2$ in order.

**Excluding equality in the middle row.** Suppose $m=13$ and $e=2$. All the inequalities in the display are equalities. On the supports, $p_i$ is zero or one. Equality of the weighted and unweighted sums there gives $p_t=0$ at the unique double site $t$ in $Y$. Thus $t$ is isolated in $Y$ and sees exactly eight of the thirteen unit sites of $X$. Each of the other eleven sites $y'$ of $Y$ sees $4+p_{y'}$ points of $X$, at most two of them among these eight. The remaining five sites of $X$ must receive at least

```math
2\cdot11+2e=26
```

edges from those eleven sites. Each can receive at most five since its weighted degree into $Y$ is $4+p_i$. This gives $26\le25$, a contradiction. Hence $e\le1$, which also forces $t$ to be isolated since an edge at $t$ would weigh at least two.

## Applying the bound to a nine-set

For the indicator $h$ of a nine-set $B$ with sixteen edges use [the same projection as c9911](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/JOINT.md),

```math
w=(A-3I)h-\mathbf1.
```

Direct expansion gives $(A+4I)w=0$ and $w^Tw=252-14\cdot16=28$. Inside $B$ the entries are $d_i-4$ for internal degrees $d_i$. Outside they are $b_i-1$ for $b_i$ neighbors in $B$.

Use this with all $d_i\le4$. Put $U=\sum_{i\in B}\binom{4-d_i}{2}$ and $r_i=\max(0,b_i-1)$ outside. Define $T=\sum_{i\notin B}\binom{r_i}{2}$ and let $E$ be the sum of $r_i r_j$ over unordered edges outside $B$. The two excesses before choosing the overall sign are $U$ and $T$. Thus $U,T$ are each at most one. In particular, at most one outside site can see three or more points in $B$, and it can see only three.

```math
E+(4-U)T\le5.
```

For $U\le T$ this follows directly from the table. In the remaining case $U=1,T=0$, reverse the sign. The bound of one then applies to the negative side of $w$, and the other side has four more edges by the formula for $x^TAx$.

When the degrees are $3^4 4^5$ and $T=1$, the high contacts are a triple $t$ and eleven doubles, since they use the fourteen remaining common-neighbor slots of pairs in $B$. The triple is isolated among them. If two doubles $y,z$ are adjacent, each sees at least three of the five negative sites missed by $t$. They share at most one, so together they cover all five. In particular every degree-three site of $B$ missed by $t$ must see $y$ or $z$. Also $B$ together with $t,y,z$ has 24 edges, and deleting $t,y$ or $t,z$ gives two ten-sets with eighteen edges. These are two uses of the same twelve-set in [c9918's packing method](https://github.com/1337isnot1337/solved-conjectures/blob/7bfee7093af9b4bafa0f59e5e75fc452a1b03e84/research/conway-99-cycles/CROSS.md). Deleting $y,z$ leaves a ten-set with nineteen edges. There is at most one such unordered adjacent pair for this $B,t$.

## Conversion to induced counts

Count unlabelled vertex subsets once each. A row for root type $B$ starts with coefficient five at that type. In each ten-vertex graph count every deletion of a vertex of degree $d$ leaving this root, subtracting $(4-U)\binom{\max(0,d-1)}2$. In each eleven-vertex graph delete the endpoints of each edge that leaves this root and subtract $\max(0,d_i-2)\max(0,d_j-2)$ for their degrees before deletion. The degrees drop by one when looking back at the root. This proves the row directly without dividing or multiplying by an additional automorphism order. Each line of [the data](signed.cuts) is a sequence of index and coefficient pairs with nonnegative required total in [Davis catalogue order](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/subgraph_counts.py), starting at zero.

For the trial assignment `5478ea60` supplied by c9911 the following are the four failing rows. The middle columns count labelled embeddings, so the last column divides the difference by the automorphism order.

| Root | Copies | Triples | Weighted edges | Bound | Divided slack |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6523 | 134 | 84 | 436 | 334 | −51 |
| 6524 | 144 | 48 | 576 | 528 | −6 |
| 6531 | 96 | 92 | 198 | 112 | −43 |
| 6532 | 182 | 124 | 520 | 414 | −53 |

## Repairing one exchange violation

Change only free coordinate 508395 from eight to seven in `5478ea60`, keeping all counts through ten. This is offset 5318 from zero in the list of 7,660 eleven-vertex types of minimum degree at least three. Recompute the dependent coordinates by [c9911's triangular completion](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/check.py). This changes 57,998 counts and gives the following SHA-256 for the 512,601 entries in decimal, each followed by a newline.

```text
b8db765004d8898ce558bbbc4bb378be109aa2341a0fa3566548787bd4a7998a
```

The ten counts in [the exchange test](JOINT.md) in increasing index order are now

```text
628 142 24 16 232 469 20 100 80 16
```

The exchange slack becomes $+1$ and [the 23-term pentagon test](https://github.com/1337isnot1337/solved-conjectures/blob/4b9f8210c79ba094db3dcc6902fa80326d5e027d/research/conway-99-cycles/cut.txt) stays at $+1566$. In particular the two tests can hold together. The adjusted trial is still impossible. The four signed slacks in the table become $-50,-6,-43,-53$, and [the separate cycle overlap inequality](https://github.com/1337isnot1337/solved-conjectures/blob/7bfee7093af9b4bafa0f59e5e75fc452a1b03e84/research/conway-99-cycles/cross.cuts) still scores $-2$.

For this adjusted trial I checked nonnegative integers, all 2,662,147 nonempty-root extension equations, and the high-contact Boolean moment tests through root size nine with c9911's programs on homelab. I also compared c9911's weighted shells with the induced counts, getting all 3,623 nonzero rooted projections of total weight 110,536,602 for pentagons and disjoint triangle pairs. These are checks of one assignment. They do not require the separate shell realizations to agree on shared vertices. The local shell inputs and the full trial arrays are external to this package. The [row verifier](signed.py) checks the elementary mass cases and reads the coefficients. With the pinned generator, Python 3.12 and pynauty 2.8.8.1 it reproduces the rows by deletion. Optional integer files let it evaluate complete count vectors.

```sh
python3 signed.py --generator "$DAVIS_GENERATOR"
```

## Sources and scope

This calculation is independent of which of the [two translated lattice minima](https://github.com/1337isnot1337/solved-conjectures/blob/1cac32001cee4d59bde57fe2444ad9a00cdeb557/research/conway-99-rooted/SHORT.md) occurs. The squared norm 28 here is for an integral vector of sum zero. A different [marked coset analysis by mxym](https://github.com/mxym/math/blob/b0aab90e4c405de4cf50f34201ca465a470cd9f8/research/conway-99/marked-coset-shells/README.md) already treats the profile of sum $-11$ and squared norm 23 obtained from its norm-28 marks. Its six-positive-site bound applies to a ten-set with nineteen edges via $n=\mathbf1-(A-3I)h$. This shifted case has a different equation.

I extended [the earlier source screen](SOURCES.md) on 12 December 2026 with searches for signed eigenvectors, eigenlattice, norm 28, double neighbors and the parameters. These included GitHub code and the marked coset, short-support packing and rank-34 arguments of mxym, nine versioned Hexagon texts including [Kovaľ](https://hexagonmath.org/abs/2610.00225v1), DataCite, OpenAIRE and Zenodo. The nearest records retrieved from Zenodo included [Wu and Peng v1.1.0](https://doi.org/10.5281/zenodo.24834120), [Healy-Gardner v1.0.0](https://doi.org/10.5281/zenodo.24763240) and [Yu's order-three study](https://doi.org/10.5281/zenodo.25021381). This was a bounded check of overlaps. No priority claim, independent mathematical review, graph construction or nonexistence proof is made.
