# Binary ranks in Conway's 99-graph problem

[Tracking issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Source and scope](SOURCES.md) · [Arithmetic checks](check.py)

**Four-point binary syndromes.** [The octad bound](OCTADS.md) gives at most two weight-eight supports of either binary adjacency eigencode through four fixed sites, and at most three in total.

**Recognition from projections.** The [joint tests](JOINT.md) identify the 99 coordinate pairs among short integral labels. A wrong pair differs from a prescribed closed neighborhood on at least 14 of the combined binary and ternary point residues. The tests apply also when the binary kernel is zero. The existence question remains open.

**Even-set size.** The [weight-60 exclusion](WEIGHT-60.md) reduces the largest possible nonzero weight to **56** by a computer-assisted argument. The [source and audit notes](SCREEN-60.md) distinguish the earlier results and the new calculation. The graph may still have no nonempty even sets.

**Updated bound.** The [four-word argument](FOUR-WORDS.md) raises the binary rank lower bound to **89**. It also determines the three symmetric-difference sizes when four distinct weight-36 words sum to zero and describes the complement of a weight-60 word. The earlier estimates below are preserved for their proof and the shortened bound.

**Partial result, 12 December 2026.** In a hypothetical strongly regular graph with parameters $`(99,14,1,2)`$, let $`B`$ be the point-by-triangle incidence matrix and $`C=\ker_{\mathbb F_2}B^\mathsf T`$. Thus an element of $`C`$ labels the vertices by bits with even sum on every triangle.

1. The code $`C`$ is doubly even and hence self-orthogonal. Every word has weight divisible by four.
2. The binary rank of $`B`$ is at least **88**, or equivalently $`\dim C\le 11`$.
3. For **every** vertex, the subcode vanishing on its closed neighborhood has dimension at most **four**. Equivalently, after restriction to the other 84 rows, $`B`$ has binary rank at least **80**. Every nonzero word in that subcode has weight between 40 and 52.

The proofs are by hand. There is no independent review or Lean verification. They do not determine the existence of the graph, or even whether a nonzero word must exist.

## 1. The overlap of two even sets

Write $`A`$ for adjacency and $`J`$ for the all-ones matrix. Each point is on seven triangles, each edge on one. Over the integers,

```math
A^2+A=12I+2J,\qquad BB^\mathsf T=A+7I.
```

Take a binary word of $`C`$ and write $`z`$ for its zero-one lift and $`s`$ for its weight. The induced graph on its support is 7-regular, so $`s`$ is even. For a nonzero word the established weight bound is $`36\le s\le60`$ [from the triangle-incidence argument](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave102-prism-incidence-code/derivation.md). Indeed, on centering $`z`$, the two restricted eigenvalues $`-4,3`$ give

```math
-4(s-s^2/99)\le 7s-14s^2/99\le 3(s-s^2/99).
```

Define the integral vector $`t=(Az-7z)/2`$. It is zero on the support and counts, at each remaining point, the incident triangles meeting the support. Summing and taking squared norms in $`Az=7z+2t`$, using disjoint supports and $`\lVert Az\rVert^2=5s+2s^2`$, gives

```math
\sum t=\frac{7s}{2},\qquad
\sum t^2=\frac{s(s-22)}2.
```

The second sum is even since $`s`$ is even. The two sums have the same parity. Thus **every weight is divisible by four**. For two words and their sum the same divisibility forces their supports to overlap in an even number of points.

## 2. A fifth-degree bound for the full code

Give each point $`v`$ its evaluation label $`a_v\in C^*`$. A subset belongs to $`C^\perp`$ precisely when its labels sum to zero. Write $`b_j`$ for the number of such subsets of size $`j`$. We need three estimates.

* $`b_2\ge7b_1`$. Each point with label zero gives seven edges with equal labels on their endpoints. These edges are distinct since an edge has just one third point.
* $`b_3\ge231+7(b_2-b_1)`$. Count triples of zero sum marked at an edge. The label on the third point of that edge can be replaced by any occurrence of the same label. Before excluding repeated points there are $`7(99+2b_2)`$ choices, by summing the squares of the label multiplicities. Each invalid replacement singles out the other endpoint of the edge as a zero-labeled point, so exactly $`14b_1`$ choices are invalid. The 231 triangles account for 693 markings. Every remaining triple has at most two markings.
* $`b_5\ge20790`$. Choose an edge $`xy`$, its third point $`c`$, and one further triangle at each of $`x,y`$. The two new pairs of points lie outside $`xyc`$, and are disjoint since $`x,y`$ have no other common neighbor. The four points together with $`c`$ sum to zero in labels, by adding the three triangle relations. The 12 neighbors of $`x`$ off the first triangle and the 12 at $`y`$ match bijectively across the two sides. Indeed the other common neighbor of a point on the first side and $`y`$ is its unique mate on the second side. Thus of the 36 choices at most six have both cross edges. In every other choice, $`c`$ is the unique isolated point and the four remaining points induce two disjoint edges or a four-vertex path. Their unique perfect matching recovers the two new pairs and their third points recover $`xy`$. This counts at least $`693\cdot30`$ distinct sets.

For a codeword of weight $`s`$, put $`u=99-2s`$ and let $`K_j(u)`$ be the sum of products of $`j`$ distinct signs of that word, with signs $`+1,-1`$ for bits $`0,1`$. Character orthogonality gives $`\mathbb E_C K_j=b_j`$. The recurrence $`uK_j=(j+1)K_{j+1}+(100-j)K_{j-1}`$ follows by separating repeated indices, taking $`K_{-1}=0`$ and $`K_0=1`$. It gives

```math
\begin{aligned}
F(u)&=(u-27)(u-3)(u+1)(u+13)(u+17)
\\ &=120K_5+24K_4+2232K_3-8424K_2-18648K_1-427896.
\end{aligned}
```

For every nonzero word $`u\le27`$ and $`u\equiv3\pmod4`$. The last four factors are two pairs with consecutive allowed roots, hence $`F(u)\le0`$. The estimates above and $`b_4\ge0`$ yield

```math
\frac{8980070400}{\lvert C\rvert}
=\frac{F(99)}{\lvert C\rvert}
\ge \mathbb E_C F
\ge 2582496+7200b_2-34272b_1
\ge2582496.
```

In particular $`\lvert C\rvert\lt4096`$.

## 3. Shortening at a closed neighborhood

Fix a root $`p`$ with neighbors $`U`$ and let $`V`$ be the 84 remaining points. Each member of $`V`$ is joined to two members of $`U`$, one from each of two different matched pairs at the root. Its remaining twelve neighbors are in $`V`$. Write $`W`$ for adjacency on $`V`$, $`X`$ for the $`14\times84`$ incidence matrix from $`U`$ to $`V`$, and $`P`$ for the matching on $`U`$. The block identity for $`A^2+A`$ gives

```math
XW=2J-(I+P)X,\qquad W^2+W=12I+2J-X^\mathsf TX.
```

In particular $`-3`$ cannot be an eigenvalue of $`W`$. A corresponding eigenvector $`v`$ would have sum zero by regularity. The first identity gives $`PXv=2Xv`$, hence $`Xv=0`$. The second now gives $`6v=12v`$.

Take a nonzero word vanishing at $`p`$ and on $`U`$. Outside its support, $`t`$ from Section 1 has the following sums.

```math
t_p=0,\qquad
\sum_{U} t=s,\qquad
\sum_{V}t=\frac{5s}{2}.
```

Indeed each support point sees two points of $`U`$ and five neighbors in $`V`$ off the support. If $`s=36`$ then the integral entries on $`U`$ and the $`84-s`$ places in $`V`$ off the support have squared sum at least $`96+174=270`$, exceeding the required 252. In each group the minimum uses integers differing by at most one.

At every point in $`V`$ the triangles through its two neighbors in $`U`$ pair it with two distinct points of $`V`$ of the same bit. Therefore $`t\le5`$ on $`V`$, giving $`5s/2\le5(84-s)`$, or $`s\le56`$. At equality every exterior point off the support would see ten support points, while those on it see seven. This would give a nonconstant eigenvector of $`W`$ with eigenvalue $`-3`$ by centering the indicator. Thus $`40\le s\le52`$.

## 4. Four dimensions at most

Suppose a five-dimensional subcode survives the shortening. On $`V`$ join each point to its two mates from the two triangles meeting $`U`$. This gives a disjoint union of cycles of length at least four, since a triangle would use an edge already in a triangle through $`U`$. The evaluation labels on this subcode are constant along each cycle. Write $`n_a`$ for their multiplicities, including $`n_0`$ for the zero label, and $`Q=\sum_a n_a^2`$. Thus $`Q\ge4\cdot84=336`$.

For a character $`f`$ of the label space, write $`u_f=\sum_a n_a(-1)^{f(a)}=84-2s_f`$. Here $`f(a)`$ denotes the corresponding bit. Orthogonality gives $`\sum_f u_f=32n_0`$ and $`\sum_f u_f^2=32Q`$. For the 31 nonzero $`f`$ let $`h_f=(4-u_f)/4=(s_f-40)/2`$. By Section 1 they are even integers from zero through six.

Excluding $`u_0=84`$ gives

```math
\sum h_f=52-8n_0,\qquad
\sum h_f^2=2Q-16n_0-368.
```

Comparing $`\sum h_f^2\le6\sum h_f`$ gives $`2Q+32n_0\le680`$, so $`n_0=0`$. For integers from zero to six with sum 52, the largest sum of squares is $`8\cdot36+16=304`$, attained only by eight sixes, one four and zeros. This follows by moving one unit from the smaller to the larger of any two interior entries. But $`2Q-368\ge304`$, so equality holds, with all positive multiplicities four.

Choose any label $`a`$ that occurs. On the sixteen characters satisfying $`f(a)=1`$, the sum of the $`u_f`$ is $`16(n_0-n_a)=-64`$ by orthogonality on this affine hyperplane. Thus their $`h_f`$ sum to 32. The displayed extremal distribution permits only sums congruent to zero or four modulo six. This contradiction proves the shortened bound.
