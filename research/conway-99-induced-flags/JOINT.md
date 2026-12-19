# Joint counts and an obstruction from a signed eigenvector

[Research question and first vector](README.md) · [Second vector](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-induced-flags/joint11.txt) · [Joint checker](joint.py) · [Source notes](SOURCES.md)

**12 December 2026.** The second vector keeps all counts through ten from the repaired assignment. It satisfies the full one-vertex extension equations through eleven, the same 48 archived inequalities and the binary pair, triangle and moment tests below. Yet an inequality involving edges between outside vertices excludes this vector. This is a comparison of finite tests. Changing the eleven-vertex counts can avoid this obstruction as well.

## An inequality valid without any symmetry assumption

Let $A$ be the adjacency matrix of a strongly regular graph with parameters $(v,k,1,2)$. Suppose $w$ is an eigenvector with eigenvalue $-s$, with entries in $`\{-1,0,1\}`$ and $s$ a positive integer. The two sides have the same size $n$ since $w$ has sum zero. Write $w=y-x$ with $x,y$ their disjoint indicators. The vector

```math
p=Ax-sy=Ay-sx
```

is nonnegative and integral. On either side its entries are the internal degrees. The two sides span the same number $e$ of edges since $x^TAy=2e+sn$ by counting from either side. Then

```math
\mathbf1^T p=(k-s)n,
\qquad
p^Tp=2n^2-sn-(4s+2)e.
```

Indeed, expand the square using $A^2=(k-2)I+2J-A$ and $s^2-s=k-2$. On the two sides together the sum of squares is at least the sum $4e$. On the remaining vertices, use $p_i^2\ge 3p_i-2$ for integers. Adding gives

```math
(4s-6)e\le 2n^2-(3k-2s+4)n+2v.
```

In the Conway case with $s=4$ and $n=14$ this is $10e\le 58$. Each side therefore spans **at most five edges**. This applies to any such eigenvector. It involves no assumption about either minimum of a translated lattice.

## A nine-vertex application

For every nine-set with indicator $h$ in the Conway graph, put

```math
w=(A-3I)h-\mathbf1.
```

Then $(A+4I)w=0$ and $w^Tw=252-14e(H)$, where $H$ is the induced graph. These follow by expanding with the adjacency identity. The entries are $d_i-4$ inside $H$ and $b_i-1$ outside, where $d_i$ and $b_i$ count neighbors in $H$. Thus if $H$ has four vertices of degree three and five of degree four, and no outside point sees three or more vertices of $H$, we obtain a signed eigenvector with 14 entries of each sign. Its positive side consists precisely of the double neighbors of $H$.

For a concrete application take catalogue type 6465, with row masks

```text
(208, 336, 224, 352, 387, 396, 15, 53, 58).
```

For any two sites $i,j$, write $q_{ij}$ for the remaining common-neighbor quota $2-A_{ij}-\lvert N_H(i)\cap N_H(j)\rvert$. The only positive quotas are one each, on the pairs

```text
03  05  06  08  12  15  16  17  24  26  28  34  36  37.
```

Any triple seen by an outside point would have all three pairs in this list. The possibilities are 036 and 126. In either case the edge from the outside point to 6 would have two common neighbors, which is impossible.

For each labelled root of this type there are therefore fourteen double neighbors, one for each indicated pair. The second count vector assigns 40 labelled roots and 944 ordered adjacent pairs of double neighbors over those roots. These numbers give 472 unordered edges against a bound of $5\cdot 40=200$. Each adjacent pair count is directly an eleven-vertex induced count with its automorphism multiplier.

This particular test does not require evaluating a matrix inverse. It is related to the [Davis spectral projector tests](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/research/grids-and-triangles/grid_free_order10_projector_full_scan.md), which suggested checking the double neighbors. The signed-vector calculation uses integrality. Compare also the [Davis norm-fourteen argument](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/research/eigenlattices/shortest_vectors.md), which has seven sites per side.

## Which moment tests pass

For each labelled root of order three through nine, let $X_i$ count outside vertices with a specified exact mask of neighbors in the root. Take all masks of weight at least three. The variables are binary since two vertices have at most two common neighbors. For a fixed root type let $b$ be its labelled count, $a_i$ the sum of $X_i$ over root embeddings, and $M_{ij}$ the sum of $X_iX_j$. The diagonal is $a_i$. For distinct masks, add the labelled counts of both possible adjacencies between the outside vertices. Use all of the following tests.

```math
\begin{aligned}
&0\le a_i\le b,\qquad
\max(0,a_i+a_j-b)\le M_{ij}\le\min(a_i,a_j),
\\ &M_{ij}+M_{ik}-M_{jk}\le a_i,
\\ &a_i+a_j+a_k\le b+M_{ij}+M_{ik}+M_{jk},
\\ &\begin{pmatrix}b&a^T\\a&M\end{pmatrix}\succeq0.
\end{aligned}
```

The inequalities hold pointwise on binary assignments before summing. The matrix is a sum of outer products of the augmented vector with leading coordinate one. The pair and triangle tests account for 19,238,358 pairs and 939,953,383 triples on 6,344 positive-count root types admitting high masks. Zero rows follow from nonnegative extension counts. A failing triangle needs either a pair exceeding half the distinguished marginal, or a largest marginal above $b/3$ with the two largest margins meeting the further test in the checker. These necessary conditions allow skipping many vacuous comparisons.

## Replay

From this directory with the prerequisites of the [first replay](README.md#checks) and NumPy installed, run

```sh
OPENBLAS_NUM_THREADS=1 python3 check.py --joint --archive "$CONWAY_CLONE"
```

The [entry point](check.py) checks both exact arrays. The second array has SHA-256 `0db95ca5c357887d44e597c971c983621caba5b5e2c1373eeae72698ba058db1` in decimal lines. The [moment checker](joint.py) transports labels for every one-point extension used in a joint count, verifies the relabelling and checks the symmetry of the resulting arrays. It tests signed character vectors on the nine-vertex rook and 243-vertex ternary Golay controls, including all 4 and 110 nonconstant additive characters respectively in the negative eigenspace. It also tests the moment checks on actual outside-mask samples from both.

For each moment matrix $B$ with positive diagonal after removing zero rows, scale it by a positive diagonal integer matrix $D$ of powers of two. A numerical Cholesky factor is used only to **propose** an integer matrix $L$. Acceptance uses strict diagonal dominance with positive diagonal of the exact integer residual $DBD-LL^T$. The checker bounds entries of $DBD$ by the scaled diagonal limit using the pair inequalities. It bounds squared row norms of $L$ by summing truncated squares with a bound for the dropped bits. Cauchy–Schwarz then controls every partial dot product within signed 64-bit range. It bounds residual entries before summing absolute values. When the residual test does not certify positivity, the checker performs fraction-free elimination with arbitrary-size integers, requiring any zero pivot to have a zero remaining row.

These are self-checks. No independent review, Lean verification or assertion of feasibility of the full flag algebra system.
