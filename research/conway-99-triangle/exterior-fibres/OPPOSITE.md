# A cut forced by each exterior triangle

**Necessary conditions for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Let $T,L$ be disjoint triangles with no edges between them. The 18 points meeting both triangles span **at most 14 edges**. In particular, each such pair cuts both 36-point shells into equal parts with at least 26 crossing edges. No rank, symmetry or prism assumption is used.

Every triangle $T$ has such partners. In the [shell notation](README.md), let $f$ be the number of triangles in $U$. Every cross-fibre edge in $U$ has its third vertex either in $U$ or in $W$. Thus $`\sum_{x\in W} e_x=36-3f`$. Each $x$ is on $`1+e_x`$ triangles entirely in $W$. This gives $`32-f`$ partners, at least 20 since the triangles in the cubic shell are vertex-disjoint. Partners need not give distinct cuts.

## The defect identity

Outside the two triangles let $X,P,Q,C$ be the points meeting both, just $T$, just $L$, or neither. Each point outside a triangle meets it at most once. Each of the nine cross pairs has two common neighbours, giving $`\lvert X\rvert=18`$. The two shells are $`X\cup P`$ and $`X\cup Q`$, so $P,Q$ have size 18 and $C$ has size 39.

Write $`z=A\mathbf1_X`$ and let $m$ count edges in $X$. Here is the complete table of degrees into the parts. The letter $t$ stands for the value of $z$ on the row vertex.

| Vertex class | $T$ | $L$ | $X$ | $P$ | $Q$ | $C$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $T$ | 2 | 0 | 6 | 6 | 0 | 0 |
| $L$ | 0 | 2 | 6 | 0 | 6 | 0 |
| $X$ | 1 | 1 | $t$ | $`3-t`$ | $`3-t`$ | $`6+t`$ |
| $P$ | 1 | 0 | $t$ | $`3-t`$ | $`6-t`$ | $`4+t`$ |
| $Q$ | 0 | 1 | $t$ | $`6-t`$ | $`3-t`$ | $`4+t`$ |
| $C$ | 0 | 0 | $t$ | $`6-t`$ | $`6-t`$ | $`2+t`$ |

Indeed a shell point has three neighbours in that shell, and a point exterior to the triangle has six there. Each point on one triangle sees six common shell points by counting the three pairs with the other triangle. Each cut has size $`54-2m`$. In particular $P,Q$ each span $m$ edges. The sums of $z$ on $X,P,Q,C$ respectively are

```math
2m,\qquad 54-2m,\qquad 54-2m,\qquad 108+2m.
```

The equation $`A^2+A=12I+2J`$ gives $`\lVert z\rVert^2=864-2m`$. Subtract the six contributions of 36 on the two triangles and use the four sums to get

```math
\sum_{v\in X\cup P\cup Q}\frac{(z_v-1)(z_v-2)}2
+\sum_{v\in C}\frac{(z_v-3)(z_v-4)}2
=72-5m.
```

Every term is nonnegative by integrality. This proves the bound. At $`m=14`$ exactly two points have unit defect, with value zero or three in the first sum or two or five in the second. All other values in those sums are roots of the corresponding quadratic. The four sums then leave 24 candidate histograms up to interchanging $T,L$.

## The independent case

Suppose $`m=0`$. Then $X,P,Q$ are independent, $z$ is zero on $X$ and three on $`P\cup Q`$. Write $`h=z|_C`$, $`y=h-3\mathbf1`$, and $`C_i=\{v\in C:h_v=i\}`$. The degree table and $`Az=36\mathbf1+12\mathbf1_X-z`$ give

```math
\sum h_v=108,\quad \sum h_v^2=324,\quad
\sum y_v^2=27,\quad A_C h=5h,\quad A_C y=2y.
```

Here $A_C$ denotes induced adjacency on $C$. The sum of $y$ over neighbours in $C$ is zero at a point of $X$ and $-3$ at a point of $`P\cup Q`$.

If $C_0$ is nonempty it is 2-regular, since its vertices see only zeros inside $C$. The budget of 27 forces a single triangle of zeros and 36 threes. This third triangle meets neither $T$ nor $L$ and every point in $`P\cup Q`$ meets it once. Indeed each of its three vertices sees six points in each part and a point can meet a triangle at most once. The three triangles now form the binary kernel configuration [studied by Zhang](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/binary-nine-support.md). The argument here detects it starting from the two triangles and one zero in $C$.

The following are the only histograms left by the bounds below when $C_0$ is empty. The table entries are class sizes. Realizability is open here.

| $C_1$ | $C_2$ | $C_3$ | $C_4$ | $C_5$ | $C_6$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 15 | 21 | 0 | 3 | 0 |
| 0 | 16 | 18 | 3 | 2 | 0 |
| 0 | 17 | 15 | 6 | 1 | 0 |
| 0 | 18 | 12 | 9 | 0 | 0 |
| 2 | 11 | 21 | 4 | 1 | 0 |
| 2 | 12 | 18 | 7 | 0 | 0 |
| 3 | 9 | 21 | 6 | 0 | 0 |
| 4 | 6 | 24 | 5 | 0 | 0 |

To check the table, write the six sizes as $a,b,c,d,e,f'$ in order. The first two moments yield

```math
a+d+3e+6f'=9,\qquad b=9-2a+d+2e+3f'.
```

A vertex in $C_6$ needs a sum of six in neighbouring $y$ values but all remaining positive values together sum to at most three. Thus $`f'=0`$. A vertex in $C_5$ needs four, so if $e$ is positive then $`d+2(e-1)\ge4`$. Each vertex in $C_1$ has three neighbours in $C$ with $h$ summing to five. Their values are $1,2,2$ or $1,1,3$, excluding $`a=1`$.

It remains to treat $`a\ge4`$. Then the equations and the bound for $C_5$ force $`e=0`$, $`d=9-a`$, $`b=18-3a`$, and $`4\le a\le6`$. Let $F$ be the induced graph on $C_4$ and let $r_i$ be its degrees. Each $C_4$ vertex needs a neighbouring sum of two in $y$, so $`r_i\ge2`$. A point of $`X\cup C_3`$ with $k$ neighbours in $C_1$ needs at least $2k$ neighbours in $C_4$ and thus supplies at least $k$ common-neighbour occurrences for pairs in $C_4$. Each vertex of $C_1$ has one neighbour in $X$, and those of degree two inside $C_1$ also have a neighbour in $C_3$. Write $s$ for the number of these latter vertices. Counting the remaining occurrences after subtracting those internal to $F$ gives

```math
a+s\le 2\binom d2-\lvert E(F)\rvert-\sum_i\binom{r_i}2.
```

The right side is at most $`d(d-3)`$, so $a$ must be four.

**Additional structure at four.** In this last row $F$ is a five-cycle, $C_1$ induces a four-cycle and $C_2$ induces a six-cycle or two triangles. To see this, if $F$ has at least six edges, its five degrees are at least two with sum at least twelve. The right side above is then at most five, forcing $`s\le1`$. Since the degrees on $C_1$ are one or two, $s$ is even, so $`s=0`$. Seven edges of $F$ already violate the inequality. With six edges the number of edges from $C_4$ to $C_2$ is $`\sum_i(r_i-2)=2`$, since no $C_1$ point meets $C_4$. Yet eight edges run from $C_1$ into the six points of $C_2$. A $C_2$ vertex has four neighbours in $C$, with $y$ summing to $-2$. It can have at most two neighbours in $C_1$, and two require both other neighbours in $C_4$. At least two such vertices would require four edges into $C_4$, a contradiction.

Thus $F$ is a five-cycle and no $C_4$ point meets $C_2$. Each $C_2$ point now sees either one $C_1$ vertex and no $C_2$ vertex, or two $C_2$ vertices and no $C_1$ vertex. Exactly $`2(4-s)`$ points must have the first type. This excludes $`s=0`$ by size and $`s=2`$ because only two points would remain for a 2-regular graph. Thus $`s=4`$, proving the assertion.

[Integer replay](check_opposite.py) enumerates aggregate profiles and checks the small degree cases. It does not produce an adjacency matrix or reject every histogram. See the [source record](SOURCES.md) for overlap. No independent review or formal verification.
