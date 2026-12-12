# Four even sets in Conway's graph

[Conway's 2017 problem 2](https://oeis.org/A248380/a248380.pdf#page=1) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Earlier binary bounds](README.md) · [Integer checks](check_four.py)

**Partial theorem, 12 December 2026.** If a strongly regular graph with parameters $`(99,14,1,2)`$ exists, its vertex-by-triangle incidence matrix $B$ has **binary rank at least 89**. Here are two structural statements used in the proof.

* If four distinct sets of size 36 meet every triangle evenly and have empty fourfold symmetric difference, **all six pairwise symmetric differences have size 48**.
* If a set of size 60 meets every triangle evenly, the other 39 points induce the line graph of a connected cubic graph on 16 vertices together with five disjoint triangles. The even sets are determined up to addition of that 60-set by their restrictions to the 24 line-graph vertices.

No automorphism is assumed. The bound does not determine existence. It leaves open even whether a nonzero even set is necessary.

## Notation

Let $`C=\ker_{\mathbb F_2}B^\mathsf T`$. We identify its words with their supports. On each triangle the labels of any collection of words sum to zero. In particular the neighbors of a vertex with label $`a`$ pair up on its seven triangles, with the two labels in each pair differing by $`a`$.

Write $A$ for adjacency, so $`A^2+A=12I+2J`$. Its eigenvalues are $`14,3,-4`$, with multiplicities $`1,54,44`$ by the trace. For a word with indicator $`z`$ and weight $`s`$, put $`t=(Az-7z)/2`$. The [earlier calculation](README.md#1-the-overlap-of-two-even-sets) gives the nonzero weights in $`\{36,40,44,48,52,56,60\}`$. The entries of $`t`$ vanish on the support. At a zero they count triangles through that point with two ones. We use

```math
\sum t=\frac{7s}2,\qquad
\sum t^2=\frac{s(s-22)}2,\qquad
At=s\mathbf1-22z-8t. \tag{1}
```

The last identity follows by applying $A$ to $`Az=7z+2t`$. For $`s=36`$ all 63 zeros have $`t=2`$ by equality in the mean-square bound. Equivalently

```math
Az=3z+4\mathbf1. \tag{2}
```

## 1. Weight 60

Take a word $X$ of weight 60. The 39 remaining points have sum 210 and square sum 1,140 in (1). Thus the sum of $`(t-5)(t-6)`$ over these points is zero. There are 24 points $P$ with value five and 15 points $D$ with value six. A zero with value five has four zero neighbors of total value 20, hence all in $P$. A zero with value six has two zero neighbors of total value 12, hence both in $D$. Every edge between zeros completes to a triangle of zeros.

Thus $D$ induces five disjoint triangles. The 4-regular graph on $P$ is connected, as two components would give a second eigenvalue at least four for $A$ by interlacing. Each point in $P$ is on two of its sixteen triangles. The graph on those triangles with a joining edge for each shared point is simple, cubic and connected, and its line graph is precisely the graph on $P$. Restrictions of even sets to $P$ belong to the binary cycle space of this cubic graph, of dimension $`24-16+1=9`$.

Suppose a word $Y$ different from zero and $X$ vanishes on $P$. So does $`Y+X`$. They agree on $D$, where they have some weight $`h\le10`$. Neither word can have size 36. Indeed, if $`|Y|=36`$, symmetry of $`A-7I`$ and (1) give

```math
6h=\sum_{i\in Y} t_X(i)=\sum_{i\in X}t_Y(i)=2(60-36+h),
```

forcing $`h=12`$, and the same argument applies to $`Y+X`$. Their weights sum to $`60+2h\le80`$, so both have weight 40 and $`h=10`$.

For a word of weight 40, the sum of $`(t-2)(t-3)/2`$ on its zeros equals seven by (1). No zero has $`t\ge6`$ by the last equation of (1). A zero of value five would have four zero neighbors of value zero, costing twelve in the sum. Also there cannot be five or more zeros of value four. Just one such zero has six zero neighbors of total value eight. Their total deficit below two, counting only values below two, is at least four. This costs at least four in the sum, in addition to the unit cost of each value four.

But in each triangle in $D$ the two words now have one common zero. Its twelve neighbors in $X$ contribute twelve ones between the two words and the other two vertices of the triangle contribute four. Thus the two $`t`$ values there sum to eight. Both must be four, at all five common zeros. This contradiction proves the restriction claim. In particular $`\dim C\le9+1`$ whenever weight 60 occurs.

## 2. Four words of weight 36

Suppose four such distinct words sum to zero. Give each point its four-bit membership label. Write $O,T$ for the all-zero and all-one classes and put $`\ell=|T|`$. The other six labels have weight two. Pair each with its complement and write $`P_i,Q_i`$ for the corresponding classes, $`1\le i\le3`$. The two classes of each pair have equal size $`m_i`$, since the sum of the weights on the two selected coordinates equals that on the other two. Consequently

```math
\sum_i m_i=36-\ell,\qquad |O|=27+\ell,\qquad
s_i=2\sum_{j\ne i}m_j,\qquad m_i=\frac{s_1+s_2+s_3}{4}-\frac{s_i}{2}. \tag{3}
```

Here $`s_i`$ is the weight of the sum of the two words indexed by the ones of label $`P_i`$. Complementary choices give the same sum. In particular $`m_i\ge(36+36-60)/4=3`$.

### Degrees and common neighbors

Let $`h(v)`$ count neighbors in $T$. At a point of $`P_i`$ the neighbor counts are

| Class | Number |
| --- | ---: |
| $O$ and $`P_i`$ | $`3+h(v)`$ each |
| $T$ and $`Q_i`$ | $`h(v)`$ each |
| Each of the four other weight-two classes | $`2-h(v)`$ |

Indeed the triangle pairing equates the first two pairs of counts. For each of the two zero coordinates, (2) gives four neighbors carrying that bit. Two groups of size $`h(v)`$ come from $`T,Q_i`$, and the remaining two groups for that bit are paired, hence have size $`2-h(v)`$. The total degree gives the first row. Interchange $`P_i,Q_i`$ at a point of $`Q_i`$.

Let $`e_i`$ count edges from $`P_i`$ to $`Q_i`$. Both classes send $`e_i`$ edges to $T$. Counting the edges from $`P_i`$ to $`P_j`$ from either end shows $`2m_i-e_i=R`$ independent of $i$. At each vertex of $T$ the triangle pairing equates counts into $T$ and $O$, and into each $`P_i,Q_i`$. Thus the degree sum within $T$ is

```math
D=7\ell-\sum_i e_i.
```

Every nonzero label induces a triangle-free graph by label addition. Consequently $D$ is even and $`0\le2D\le\ell^2`$ by the triangle-free edge bound. The following further restrictions hold.

```math
\begin{aligned}
 0&\le R\le2\min_i m_i,\qquad e_i\le m_i\ell,\qquad
 3m_i+e_i\equiv0\pmod2,
 \\ 3m_i+3e_i+\max(0,e_i-m_i)
 &\le m_i(m_i-1)-3m_i-e_i . \end{aligned} \tag{4}
```

Indeed the degree sum in $`P_i`$ is $`3m_i+e_i`$. Count unordered length-two paths inside it by their centers. At $`v`$ we have $`\binom{3+h(v)}2=3+3h(v)+\binom{h(v)}2`$. Only nonadjacent endpoints contribute, each at most twice. This proves (4), which in particular forces $`m_i\ge8`$.

### A second moment

Let $`d_i(v)`$ count neighbors in $`P_i`$. Over all vertices the square sum of $`d_i`$ is $`12m_i+2m_i^2-(3m_i+e_i)`$ by the identity for $`A^2`$. On $`P_i,Q_i`$ together it is at least $`9m_i+8e_i`$ by the table and $`h^2\ge h`$. On $`P_j,Q_j`$ with $`j\ne i`$ it is at least $`8m_j-6e_j`$ since $`(2-h)^2\ge4-3h`$. Counts on $O$ are even by pairing, so they contribute at least $`2(3m_i+e_i)`$. The sum on $T$ before squaring is $`e_i`$. Subtracting and applying Cauchy–Schwarz gives

```math
\begin{aligned}
L_i&=2m_i^2-9e_i-\sum_{j\ne i}(8m_j-6e_j)-2(3m_i+e_i),
\\ L_i&\ge0,\qquad \ell L_i\ge e_i^2. \end{aligned} \tag{5}
```

For clarity the small integer elimination is specified completely. Order $`s_1\le s_2\le s_3`$ in (3), taking the 84 triples with replacement from the seven allowed nonzero weights. Discard $`\ell\lt0`$ and $`\min m_i\lt8`$. For each integer $`R`$ from zero through twice the minimum, compute $`e_i=2m_i-R`$ and $D$. Keeping just the displayed restrictions on $D$, (4) and (5) gives these rows. The [integer check](check_four.py) also enumerates the class sizes directly.

| $`(s_1,s_2,s_3)`$ | $`(m_1,m_2,m_3)`$ | $`\ell`$ | $`(e_1,e_2,e_3)`$ | $D$ |
| --- | --- | ---: | --- | ---: |
| $`(44,48,48)`$ | $`(13,11,11)`$ | 1 | $`(5,1,1)`$ | 0 |
| $`(48,48,48)`$ | $`(12,12,12)`$ | 0 | $`(0,0,0)`$ | 0 |

In the first row the unique point of $T$ has five neighbors in each of $`P_1,Q_1`$ and one in each other weight-two class. All these neighbors have $`h=1`$. By the table they send $`5\cdot4+5\cdot1+4\cdot1=29`$ edges to $`P_1`$, whereas the common-neighbor equation gives $`2\cdot13-5=21`$. This excludes the first row and proves the four-word assertion.

In particular, every word of weight different from 48 has **at most one** representation as the sum of two distinct weight-36 words, up to order. Distinct representations would use four different words.

## 3. Flipping nonedges

Suppose now $`\dim C\ge11`$. We can restrict to an eleven-dimensional subcode $`C'`$, of size $`M=2048`$. Weight 60 has already been excluded by Section 1. Give a vertex $v$ its evaluation label $`a_v\in (C')^*`$, so $`a_v(c)=c(v)`$. Repeated and zero labels are allowed.

For a label $`a`$ let $`n_a`$ be its number of occurrences and $`D_a`$ the number of unordered nonedges whose endpoint labels sum to $`a`$. We claim

```math
\sum_a D_a^2 \ge 13950 . \tag{6}
```

Take a nonedge $`xy`$ and a common neighbor $p$. At $p$, replace $`x,y`$ by their two triangle mates. The result is another nonedge since the neighborhood is a matching. The label sum is unchanged, and the move reverses itself. The two common neighbors $`p,q`$ yield different pairs. Indeed, if $`x`$ has the same mate through both then an edge lies in two triangles. If the mates are exchanged then a mate is a third common neighbor of $`x,y`$. It is distinct from $`p,q`$ since those two are nonadjacent.

Thus each nonempty class has at least three members. A class of size three consists of three disjoint pairs, each two joined by a move, with three distinct centers. Each center is outside the six endpoints. It belongs to neither pair that it joins, and the third pair consists of neighbors of a different center, which is nonadjacent to the first since the centers share two neighbors.

These nine vertices induce a three-by-three rook graph, called a grid. To check this, the three moves match the three pairs in a circuit. The resulting six edges on the endpoints must make a six-cycle, since a triangle would duplicate an edge's triangle with a center. List the endpoints around this cycle at positions

```math
(1,2),(1,3),(2,3),(2,1),(3,1),(3,2).
```

Each center completes two opposite edges, so the centers occupy the three diagonal positions. This gives every row and column edge. An extra edge is impossible since vertices in different rows and columns already have two common neighbors.

We use the [grid bound and crossing argument in the Conway archive](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md). Its bound is 120. Here is a shorter derivation of the weaker bound 149 sufficient for (6).

* A grid has 90 outgoing edges. Each of the other 90 vertices can meet it at most once, by the common-neighbor counts, hence meets it exactly once. A nonedge in a grid determines the grid, since adjoining the two common neighbors, then completing the four side triangles and the last row or column recovers it. Hence two grids meeting at a vertex and containing distinct disjoint pairs of axes there meet only at that vertex. Here an axis is one of its seven triangles.
* If two grids meet only at $`p`$, their opposite four-cycles (the four points in each nonadjacent to $`p`$) are perfectly matched. Indeed the unique neighbor in the other grid cannot see $`p`$, as each of these four points already has its two common neighbors with $`p`$ within its grid. At least two cycle edges correspond to cycle edges under the matching, since there are only two nonedges on four points in a cycle. They give at least two squares lying in no grid. The triangle tips of the two internal opposite sides are nonadjacent neighbors of $`p`$ on different axes, whereas in a grid the opposite tips are adjacent.
* Each such square has at most four witnesses. Choose the pair of opposite sides internal to grids, then one of at most two common neighbors $`p`$ of their tips. Each of the grids is determined by $`p`$ and an endpoint of its internal side.

Let $`g`$ count grids and let $`e_p`$ count grids through $`p`$. There are $`99\cdot84/4=2079`$ squares and each grid contains nine. Form a graph on the seven axes at $`p`$ with one edge per grid using two axes. It is simple since two axes determine a nonedge of that grid. The number of pairs of disjoint edges is at least $`\binom{e_p}2-5e_p`$, as each edge meets at most ten others. The crossing count and $`\sum e_p=9g`$ give

```math
\frac{(9g)^2}{198}-\frac{11\cdot9g}{2}
\le\sum_p\left(\binom{e_p}2-5e_p\right)
\le 2(2079-9g).
```

This fails at $`g=150`$ and above. Each grid has eighteen nonedges, so at most $`18\cdot149`$ nonedges are in classes of size three. All other nonedges are in classes of size at least four. Consequently $`\sum D_a^2\ge4\cdot4158-18\cdot149=13950`$, proving (6).

## 4. Comparing a real rank and binary character sums

For a word of weight $s$ put

```math
u=99-2s,\qquad H=(u^2-14u-99)/2,\qquad q_s=252-11s/2 .
```

The character sums of $`(n_a)`$ and $`(D_a)`$ at the word are $`u,H`$, respectively. Indeed squaring the sum of signs over vertices counts the diagonal, twice the edges and twice the nonedges. On an edge the product of signs is the sign at its third point and each vertex occurs seven times as third point. By character orthogonality and (6), taking uniform expectations over $`C'`$,

```math
\mathbb E u=n_0\ge0,\quad \mathbb E H=D_0\ge0,\quad
\mathbb E (uH)=\sum_a n_aD_a\ge0,\quad \mathbb E H^2\ge13950. \tag{7}
```

For each weight-36 word, center its indicator at its mean $`36/99`$ and multiply by $`\sqrt{11}`$. By (2) these vectors lie in the 54-dimensional eigenspace for 3. Each has squared norm 252, and two with symmetric difference of size $`s`$ have inner product $`q_s`$.

Write $`A_s`$ for the number of words of weight $s$ in $`C'`$ and $`a=A_{36}`$. Apply Cauchy–Schwarz to the eigenvalues of their Gram matrix. By Section 2 only weight 48 can occur as the same sum for multiple unordered pairs. With $`q_{48}^2=144`$ this gives

```math
\frac{252^2 a^2}{54}
\le 252^2a+144a(a-1)
   +2\sum_{s\gt0} A_s\max(0,q_s^2-144).
```

Use $`a^2\ge240a-120^2`$ after bringing $`144a^2`$ to the left. Since $`252^2/54-144=1032`$, we get

```math
\sum_{s\gt0}A_s R_s\le 1032\cdot120^2,\qquad
R_s=184320\,\mathbf1_{s=36}-2\max(0,q_s^2-144). \tag{8}
```

A certificate using (7) is the polynomial

```math
F=-7398+332u+263H+144uH+12H^2 .
```

Direct substitution gives the comparison needed for (8).

| $s$ | $u$ | $H$ | $F$ | $`4R_s`$ for positive weights |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 99 | 4158 | 267863040 | |
| 36 | 27 | 126 | 715104 | 715104 |
| 40 | 19 | −2 | −7040 | −7040 |
| 44 | 11 | −66 | −73376 | 0 |
| 48 | 3 | −66 | 0 | 0 |
| 52 | −5 | −2 | −8096 | −8096 |
| 56 | −13 | 126 | −23936 | −23936 |

Thus, removing the zero word,

```math
4\sum_{s\gt0} A_s R_s
\ge2048(-7398+12\cdot13950)-267863040
=59821056\gt59443200=4\cdot1032\cdot120^2 .
```

This contradicts (8). Hence $`\dim C\le10`$, proving the rank bound.

## Sources, scope and verification

This is a continuation of the [earlier binary paper](README.md), incorporating its weight divisibility and interval. The [earlier audit](SOURCES.md) credits the binary Gram and weight bounds to [Wave 102](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave102-prism-incidence-code/derivation.md). The grid crossing count is from [Cinna Davis's archive](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md). The weight-60 restriction, four-word argument and combination with nonedge label counts above are the contributions of this note.

I rechecked [Conway's question](https://oeis.org/A248380/a248380.pdf#page=1), [the parameter table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html), both branches, the issue and PR history and the [priority screen](https://github.com/1337isnot1337/solved-conjectures/issues/1352#issuecomment-7653511354). Searches included binary point–triangle rank, even sets of partial quadrangles, incidence codes, the parameters and both linked archives. I found no previous general resolution or the rank-89 argument. This was a bounded search. Some venue checks used stored indexes and some citation requests were throttled.

Written argument by OpenAI Codex for Cinna Davis's collection, without independent review, refereeing or Lean verification. Run `python3 -B check_four.py` for the small integer elimination and arithmetic cross-checks. The two enumerations check 84 weight triples and 758 size and edge choices. The integer margin in the final comparison is 377,856. The script does not search the space of graphs.
