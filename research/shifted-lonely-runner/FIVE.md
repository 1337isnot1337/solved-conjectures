# The five-speed shifted lonely runner problem

[Blanco, Criado and Santos, Proposition 5.11 and Figure 5](https://arxiv.org/abs/2603.24784v4) · [Zhang, Question 8.5](https://arxiv.org/abs/2608.13599v3) · [Integer verifier](check_five.cpp) · [Sources and checks](FIVE-AUDIT.md) · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

## Classification

Use $`\mathbb T=\mathbb R/\mathbb Z`$ and write $`\|x\|`$ for the distance from $x$ to an integer. Put

```math
 \gamma(v;s)=\max_{t\in\mathbb T}\min_i\|s_i+t v_i\|,
 \qquad G(v)=\min_{s\in\mathbb T^5}\gamma(v;s).
```

Normalize five distinct positive integer speeds by dividing out their common divisor and putting them in increasing order. Neither operation affects $G$. In particular, common dilation just reparametrizes the time circle.

**Theorem.** The unique normalized tuple with $G(v)\lt1/6$ is $(1,2,3,4,5)$. Consequently $\Gamma(5)=15/94$. For those speeds, the complete set of optimal shifts, up to time translation and simultaneous negation, is

```math
 s=\frac1{5640}(a,-2b,0,1660,-1360)\pmod 1,
 \qquad 680\le a\le1540,\quad 320\le b\le338 .
```

There are exactly 19 normalized tuples with $G(v)=1/6$. They are the following tuples in the [data of Blanco, Criado and Santos](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample/blob/fd0dbc5f2c7450ae8d7b784e855019507d5a8efd/output/n5_s100.out).

```text
1 2 3 4 6     1 2 3 4 7     1 2 3 5 6     1 2 3 4 8     1 3 4 5 6
2 3 4 5 6     1 2 3 5 10    1 3 4 5 8     1 2 4 5 10    1 3 4 5 9
1 3 4 6 8     1 3 4 5 10    2 3 5 6 7     1 4 5 7 8     1 3 4 8 10
2 3 5 6 10    1 4 5 8 10    1 3 4 7 14    2 3 5 8 16
```

Blanco, Criado and Santos proved the value for $(1,2,3,4,5)$ and the classification through speed sum 100. They suggested global uniqueness after Proposition 5.11. We use their proposition. The new steps are the proof that **every normalized tuple of sum greater than 100 has $G(v)>1/6$**, and the exact description of all minimizing shifts. The first uses a finite computation and the second has a short geometric proof.

## 1. Why an infinite search reduces to four levels

Let $v$ be a primitive integer column vector with no zero or repeated absolute coordinates. We allow signs because reflecting the same coordinates of the shift preserves $G$. The relation lattice

```math
 \Lambda=\{h\in\mathbb Z^5:h\cdot v=0\}
```

has rank four and is a direct summand of $\mathbb Z^5$. Indeed $h\mapsto h\cdot v$ maps onto $\mathbb Z$ by primitivity. Use a basis of $\Lambda$ as the rows of $H$. We can append an integer row to obtain a unimodular matrix. It follows on the torus that the kernel of $H$ is precisely the circle $tv$.

Center the good interval at $1/2$. A coordinate is strictly good at radius $1/6$ if and only if it is $1/2+x/2$ modulo one for some $`|x|\lt2/3`$. For any shift $s$, the line $s+tv$ therefore has a strictly good point in every coordinate if we can solve

```math
 Hx\equiv H(2s-\mathbf 1)\pmod{2},
 \qquad |x_i|\lt 2/3 .
```

We will certify solvability for **every** right-hand side modulo two. Strict goodness for each shift implies $G(v)>1/6$ because the maximum over time is continuous in the shift and attains its minimum.

### Choose the rows in order

Having chosen $r$ rows, write $S_r$ for their common real kernel and $\Pi_r$ for orthogonal projection onto it. Take $S_0=\mathbb R^5$. Choose the next row so that its projection is a shortest nonzero vector of $\Pi_r\Lambda$. This is a lattice since $\Pi_r$ is rational. These choices give extendible basis prefixes. Inductively the kernel of projection on $\Lambda$ is the span over the integers of the rows so far, and a shortest nonzero vector in the quotient is primitive. It extends to an integer basis of that free abelian quotient, for instance by the Euclidean algorithm.

Write $h_j^\perp=\Pi_{j-1}h_j$ and $`q_j=\lVert h_j^\perp\rVert_2^2`$, treating rows as vectors. Reduce each chosen row by the preceding rows, in reverse order, so that

```math
 |h_j\cdot h_i^\perp|\le q_i/2\qquad(i\lt j).
```

Subtracting a nearest integer multiple of $h_i$ enforces its bound without changing the bounds already enforced or the new orthogonal component. By shortest choice at step $i$, the projection of $h_{i+1}$ onto $S_{i-1}$ has squared length at least $q_i$. By the orthogonal decomposition it is at most $q_{i+1}+q_i/4$. Thus

```math
 q_{i+1}\ge 3q_i/4,\qquad
 \lVert h_j\rVert_2^2\le q_j+\frac14\sum_{i\lt j}q_i .
```

Let $H_r$ be the first $r$ rows, with Gram determinant $D_r$ and $D_0=1$. Then $D_r=q_1\cdots q_r$. The signed four-column minors of $H$ form a primitive kernel vector, since the rows extend to a unimodular matrix. By Cauchy–Binet,

```math
 D_4=\lVert v\rVert_2^2\ge 101^2/5,\qquad D_4\ge2041
```

whenever the absolute speed sum exceeds 100. Also $q_1\ge3$, because a relation of squared length one or two gives a zero or a repeated absolute speed.

### Reserve room for the remaining rows

Suppose we can already solve the first $r$ congruences. Add successive real multiples of $h^\perp_j$, for $j=r+1,\ldots,4$, to fix each further congruence without altering the earlier ones. Since the period is two, each discrepancy has a representative of absolute value at most one. The multiple needed has coefficient at most $1/q_j$ in absolute value. The sum $z$ of all corrections lies in $S_r$, and orthogonality gives

```math
 \lVert z\rVert_2^2\le\sum_{j=r+1}^4\frac1{q_j}
 \le \frac{A_r}{q_{r+1}},\qquad
 A_r=\sum_{j=0}^{3-r}(4/3)^j .
```

With $r=0$ we are done whenever $q_1\ge15$, since $A_0/15=175/405\lt4/9$. It remains to start the enumeration at $3\le q_1\lt15$.

For later levels use the integer matrix $P_r=D_r\Pi_r$. Given a lower bound $N$ on $D_{r+1}$, Cauchy–Schwarz applied to $\Pi_r e_i$ gives

```math
 |z_i|^2\le (\Pi_r)_{ii}\,\lVert z\rVert_2^2
 \le \frac{A_r(P_r)_{ii}}{N}.
```

This coordinate bound is important when an early relation uses only a few coordinates. The corresponding directions lose less to later corrections.

## 2. A finite covering certificate for a prefix

For $1\le r\le3$ and a trial $N$, set

```math
 w_i=\frac23-\frac1{3000}
 \left\lceil3000\sqrt{A_r(P_r)_{ii}/N}\right\rceil.
```

At $r=4$ simply use $w_i=2/3$. If all widths are positive and the open zonotope

```math
 Z=H_r\prod_{i=1}^5(-w_i,w_i)
```

covers $\mathbb R^r$ under translations by $2\mathbb Z^r$, then every completion with $D_{r+1}\ge N$ works. Indeed solve the prefix inside these widths and apply the correction bound. At rank four the covering itself suffices.

Let $c_i$ be the columns of $H_r$. For each independent set of $r-1$ columns take its nonzero vector $\nu$ of signed cofactors, normal to those columns. The open zonotope is described by

```math
 |\nu\cdot y|\lt\sum_i w_i|\nu\cdot c_i|
```

for all these normals. To see sufficiency, a face maximizing a linear form on the closed zonotope is a translate of the sum of the segments annihilated by the form. A facet therefore supplies $r-1$ independent such columns. We have all facet inequalities. The strict inequalities describe the interior, which is the image of the open box, as one sees by scaling a point of the interior slightly away from zero before taking a preimage.

Use the cube $[-1,1]^r$ as a fundamental domain. For a box centered at $y/d$ of sup radius $1/d$, with integral $y$, a translate by $2m$ lies strictly in $Z$ if for each normal

```math
 |\nu\cdot(y+2dm)|+\lVert\nu\rVert_1
 \lt d\sum_i w_i|\nu\cdot c_i|.
```

The verifier tries zero and one neighboring period shift toward zero in each coordinate. It subdivides an uncertified box into $2^r$ children, subject to the depth limit. At the first split central symmetry allows checking half. A rejected center, a failed preliminary width test or a depth limit is **inconclusive**. None permits excluding a tuple. A success certifies every real point of the box, including its boundary.

## 3. Exhaustive enumeration

The [verifier](check_five.cpp) uses integers throughout. Start with $P_0=I$. For a proposed next row $h$ put

```math
 u=P_r h,\qquad D_{r+1}=h\cdot u,\qquad
 P_{r+1}=(D_{r+1}P_r-uu^{\mathsf T})/D_r .
```

These identities follow by subtracting the orthogonal projection onto $\Pi_r h$. The last division is exact, also seen from the adjugate formula for the projection using $H_{r+1}H_{r+1}^{\mathsf T}$.

For each prefix of rank $r=1,2,3$, start the trial bound at

```math
 L=\left\lceil\frac{3D_r^2}{4D_{r-1}}\right\rceil ,
```

raised to at least 2041 for $r=3$. This is a necessary lower bound on the next determinant by Section 1. Starting with $N=L$, increase $N$ by $`\lceil N/4\rceil`$ until Section 2 certifies coverage. In this run the test always succeeds within the explicit safety bounds of the program. The only band left to examine is $L\le D_{r+1}\lt N$. A prefix extends only when that band is nonempty. At the final level every unresolved covering test would fail the verification.

The program lists all integer vectors in the necessary squared-length range. When the next determinant is below $N$, it suffices to use

```math
 \lVert h_{r+1}\rVert_2^2\le
 \left\lfloor\frac{N-1}{D_r}\right\rfloor+
 \sum_{i=1}^r\left\lceil\frac{D_i}{4D_{i-1}}\right\rceil .
```

Here the rounding is safe since the left side is integral. The following discards preserve a path for every hypothetical counterexample.

* **Symmetries.** Make the first nonzero entry in each column positive, then sort columns lexicographically. This can be done on the whole matrix by signed coordinate permutations, which preserve all lengths and the problem. The code enforces it progressively, comparing entries within previously tied columns.
* **Lengths.** Check the determinant band and the reduction bounds. At each earlier stage $i$ a later row projects nontrivially, so $`h\cdot P_{i-1}h\ge D_i`$ by the shortest choice. These necessary tests suffice. Extra surviving bases do no harm.
* **Primitivity and distinctness.** Every prefix has gcd of maximal minors one by unimodular extension. The slab coefficients give exactly the absolute maximal minors, with repetitions and zeros. Discard any kernel forcing $v_i=0$ or $v_i=\pm v_j$. This amounts to testing whether the projections of $e_i$ or $e_i\pm e_j$ vanish. At rank four take absolute maximal minors, sort, impose the speed conditions and speed sum, and test each tuple only once.

The following are the exact counts. At rank four the count is of distinct tuples tested after the speed filters. The row bounds are for squared lengths.

| Rank | Prefixes or tuples checked | Prefixes requiring descent | Largest row bound |
| --- | ---: | ---: | ---: |
| 1 | 18 | 15 | 14 |
| 2 | 1,949 | 562 | 25 |
| 3 | 74,898 | 196 | 47 |
| 4 | 347 | 0 | 62 |

All 347 final tests succeeded. Their largest speed sum was 164. This proves the strict tail theorem, including exclusion of further equality cases. The [audit](FIVE-AUDIT.md) gives commands, arithmetic checks and a second test directly on the shift coordinates.

## 4. The set of minimizing shifts

We now work at speeds $1,2,3,4,5$. The following argument uses the known value $15/94$ for this tuple but no search. Change to time $y=5640t$ on a circle of length 5640. At radius $15/94$, the closed intervals on which speed $i$ is within the radius of an integer have centers and half-lengths

```math
 c_i+\frac{5640}{i}\mathbb Z,\qquad
 c_i\equiv-\frac{5640s_i}{i}\pmod{5640/i},\qquad
 r_i=\frac{900}{i}.
```

The shifts minimize exactly when the intervals cover the circle.

### A forced cycle of contacts

At every right endpoint of a covering, choose an interval that contains the endpoint and continues strictly to its right, working with real lifts. Such an interval exists by finiteness in a period. Conversely, if every right endpoint has such a continuation there is no uncovered gap. The chosen interval is from a different speed because intervals of a single speed are disjoint.

Draw $i\to j$ whenever a chosen interval of speed $j$ **starts exactly** at a right endpoint of speed $i$. If this graph were acyclic, assign real displacements $d_i$ with $d_j\lt d_i$ along its arrows, using reverse topological order. Moving each $c_i$ by $\epsilon d_i$ for sufficiently small positive $\epsilon$ makes every chosen transition strict at both ends. Previously strict inequalities persist since the list is finite. Slightly decreasing the radius now preserves every continuation, contradicting the minimum. Hence there is a simple directed cycle $C$.

Sum the equalities of contacting endpoints around the cycle. Centers cancel. In particular $`2\sum_{i\in C}900/i`$ must be an integer combination of $5640/i$ for $i\in C$. Since $5640=94\cdot60$, we get

```math
 47\ \text{divides}\ \sum_{i\in C}60/i .
```

Among $60,30,20,15,12$ the only nonempty subset summing to a multiple of 47 is $20,15,12$. Indeed the three smaller entries total 47, the total of all five is 137, and neither 17 nor 34 nor 4 is a subset sum of the three smaller entries. Thus the cycle uses exactly $3,4,5$.

Reflect time and the centers if needed, so the orientation is $3\to4\to5\to3$. By translation take $c_3=0$. Contact from 3 to 4 gives $c_4\equiv525$ modulo $`\gcd(1880,1410)=470`$. By translating by a multiple of 1880 we can arrange $c_4=-415$. The other two contacts give

```math
 c_5\equiv -415+405\pmod{282},
 \qquad c_5\equiv-480\pmod{376}.
```

They determine $c_5=272$ modulo 1128.

### Cover the four gaps

With these centers, the intervals of speeds 3, 4 and 5 cover exactly the following closed intervals modulo 5640, obtained by merging the intervals with half-lengths 300, 225 and 180.

```math
 [-640,452],\qquad [770,2708],\qquad [3460,4060],\qquad [4604,4964].
```

The remaining gaps are

```math
 A=(452,770),\quad B=(2708,3460),\quad
 C=(4060,4604),\quad D=(4964,5000).
```

Speeds 1 and 2 must cover their closures since their intervals form a closed set. Speed 1 has one interval of length 1800. The circular separation of $A$ and $B$ exceeds 1800 in both directions, so speed 2 must cover at least one of them completely. Its intervals have length 900, with centers $b$ and $b+2820$, where $0\le b\lt2820$.

* Covering $B$ gives $190\le b\le338$. Then speed 2 misses $C,D$, so speed 1 must cover both. Its center has a representative between 4100 and 4960. That interval of speed 1 misses $A$, which forces $320\le b\le902$.
* Covering $A$ gives $320\le b\le902$. If $b>338$, speed 2 misses both 2708 and 4964. Their circular distance is 2256, too large for speed 1. Thus $b\le338$, bringing us back to the preceding case.

In either case $320\le b\le338$, and $c_1=-a$ modulo 5640 with $680\le a\le1540$. Conversely these bounds cover $A,B$ by speed 2 and $C,D$ by speed 1. Substitution of the five centers gives precisely the claimed shifts. This proves the classification.

[Source and verification details](FIVE-AUDIT.md) · [General minimizer recursion](MINIMIZERS.md) · [Two larger strict covers](ANCHORS.md)
