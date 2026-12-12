# Matching opposite edges gives an inequality on twelve graph counts

**12 December 2026, partial result for [issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352).** Any graph with Conway's parameters must pass the inequality below. The archived prism-free count assignment of Davis and the repair used in [research PR 1963](https://github.com/1337isnot1337/solved-conjectures/pull/1963) both fail. The test applies whether or not the graph has a prism. It does not exclude all count assignments.

## A second system of matchings

Fix a root $k$. Use the [84 labels](README.md#necessity) given by unordered nonmate pairs of its fourteen neighbors. For each letter $a$, the twelve labels containing $a$ have a matching via their common neighbor $a$. These fourteen matchings make up the usual two-factor $T_k$.

There is also a perfect matching **between** the twelve labels containing $a$ and the twelve containing its mate $b$. Indeed, if $i$ contains $a$, it is nonadjacent to $b$. The pair $i,b$ has common neighbor $a$ and exactly one other neighbor $j$. The latter contains $b$ since $j$ belongs to the outer 84. Reversing the construction recovers $i$. Equivalently the edges $ij$ are opposite $ab$ in squares.

Let $P_{k;ij}$ count occurrences of $ij$ in the seven matchings between mate classes, with value zero off the 84 vertices. Each row sums to two. A double edge is allowed when the two labels are obtained from one another by mating both letters. The same $ij$ can occur in $T_k$ and in $P_k$. All multiplicities are kept.

## A positive tensor product

Write $A$ for adjacency, $U_{ijk}=[i=j=k]$, and $V_{ijk}=A_{ij}A_{jk}A_{ki}$. Define

```math
H=27I-9A+J,\qquad
W_{ijk}=\sum_{\rm cyc} A_{ij}\sum_{a,b} A_{ia} A_{jb} A_{ab} A_{ka} A_{kb}.
```

Here the cyclic sum rotates $i,j,k$ and all indices in sums run over the whole graph. In the term displayed inside the cyclic sum, if $i,j$ are both outer vertices of $k$ then the summand after summing $a,b$ is $P_{k;ij}$. Otherwise for an edge $ij$ it is one. For example if $i$ is adjacent to $k$ then $a$ must be the mate of $i$ at $k$ and $b=i$. If $i=k$ then $j$ is adjacent to $k$ and the other argument applies. Thus the term equals

```math
P_{k;ij}+ A_{ij}(A_{ik}+A_{jk}-A_{ik}A_{jk}).
```

The graph equation gives $H^2=63H$ and $HA=-4H$. Hence $H$ is positive semidefinite. After applying $H$ in all three indices, the tensor $A_{ij}A_{ik}$ has the same image as $16U$. To see this, sum first over $j$ and $k$ and use $HA=-4H$ twice. Therefore the two tensors

```math
Z=W-33U-8V,\qquad
\sum_{\rm cyc}P_{k;ij}+63U-11V
```

have the same image. In particular

```math
L=\frac{1}{324}\sum_{i,j,k,u,v,w}
 Z_{ijk}\,H_{iu} H_{jv} H_{kw}\,Z_{uvw}\ \ge\ 0.
```

This is a squared norm divided by 324. The coefficients 33 and 8 were selected by testing the three tensors against the count assignments. Positivity holds for every choice of the two coefficients. No symmetry of a graph or sign assumption on $Z$ is used.

## The count inequality

Let $x_j$ count ordinary **unlabelled** copies of the graph on row $j$ of [the table in the checker](tensor_cut.py). Equivalently these are injective edge-preserving maps divided by the automorphism count of the small graph. Extra edges are allowed. The tuple on each row encodes the adjacency rows as bit masks, with vertices numbered from zero. The empty graph has $x_0=1$. The indices agree with [Davis's order-ten coordinates](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/core_counts.py). In particular $x_1$ counts triangular prisms.

```math
\begin{aligned}
L={}&2101561-1485 x_1-1350 x_2-243(x_4+x_5)\\[2pt]
 &+378 x_7+54 x_8+81(x_{17}+2x_{21}+x_{27}+x_{33})\\[2pt]
 &-27(x_{249}+x_{307}).
\end{aligned}
```

Here are the expansion rules, implemented with integer coefficients in [tensor_cut.py](tensor_cut.py).

1. Each of the five terms of $Z$ is a graph with three marked vertices, possibly repeated. The first is a point marked three times. The second is a triangle. The last three use the edges $ij,ia,jb,ab,ka,kb$ with rotated marks. Vertex images are free to coincide unless forbidden by an edge.
2. For every ordered pair of terms expand each of the three factors $H$ into an identification of weight 27, an edge of weight $-9$, or no requirement of weight one. Drop loops and collapse repeated edges. There are at most ten vertices.
3. Group maps by the partition into equal images. The blocks must be independent sets. Count injective maps on the quotient, once per partition. A pair already over its common-neighbor cap permits no injective maps. This check is also valid during partition growth because distinct blocks cannot subsequently merge.
4. In an injective count remove a vertex of degree zero, one or two if present. For degree zero multiply by the number of unused points. For degree one begin with 14 choices and subtract each already occupied neighbor, represented by adding the required edge. For degree two at neighbors $u,v$ begin with twice the smaller count minus the count requiring edge $uv$. Subtract the choices of occupied common neighbors by adding both edges. At minimum degree three convert the labelled count to ordinary copies by multiplying by the automorphism group order. These are the same degree recurrences as in [Davis's reduction](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/core_counts.py).

The checker groups isomorphic graphs by nauty certificates. It verifies equality of the whole coefficient dictionary, including the absence of any additional terms. This last finite expansion is a computation. The positive tensor inequality itself follows directly from the graph equation.

## Checks and limits

Run `python3 tensor_cut.py` in this directory with `pynauty==2.8.8.1`. To check the archived coordinates pass the downloaded [Davis count file](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01-round0-rounded-counts.json) as its argument. The script checks its SHA-256.

| Assignment | $x_{249}$ | $x_{307}$ | $L$ |
| --- | ---: | ---: | ---: |
| Davis, 48 retained inequalities | 80364 | 278553 | −432821 |
| [c9911 repair](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/check.py) | 80332 | 278471 | −429743 |

The repair changes only these two coordinates among the thirteen used here. They can be reproduced with `ordinary` in the linked script on its repaired ten-vertex assignment. Both values of $L$ were also checked by summing the tensor product directly over induced types. For this second calculation each term of the second expression for $Z$ uses a point, a triangle, or a five-vertex house. Two terms are counted in the induced type on the union of their supports, requiring the union to cover that type. The two integer sums before division by 324 were $-140234004$ and $-139236732$. These checks were performed by the same worker. There has been no independent mathematical review or Lean verification.

The extra constraints do not invalidate any assertion that a vector passes a specified earlier list of tests. An order-eleven extension with the same ten-vertex counts still fails here. Changing those counts may evade the inequality. See [source comparison](SOURCES.md) for the overlap with previous tensor and matching work.
