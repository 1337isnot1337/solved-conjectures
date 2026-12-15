# Exact induced counts through eleven vertices and a failed joint constraint

[Second vector and signed eigenvector inequality](JOINT.md) · [Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Check](check.py) · [Source screen](SOURCES.md)

**Research checkpoint, 12 December 2026.** There is a prism-free assignment of nonnegative integral induced counts through eleven vertices satisfying all 1,859,864 extension equations in the Davis catalogue and the 48 selected inequalities from the earlier order-ten calculation. The [original 48-cut assignment](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/research/grids-and-triangles/binary_flag_triangle_48cut.md) cannot itself extend to eleven. The construction below changes three induced core counts at order ten and keeps all counts through nine.

The extended vector fails a joint constraint on two vertices outside a nine-vertex root. This proves a limitation of the extension equations. It leaves both the prism-free case and the unrestricted existence question open. The earlier assignment was given as a solution of specified finite tests only.

## Exterior count

Suppose a graph with parameters $(99,14,1,2)$ contains an induced subgraph $H$ on $r$ vertices, with $e$ edges and degrees $d_i$. For each outside vertex $x$ write $b_x$ for its number of neighbors in $H$. Count outside points, incidences and pairs in the neighborhoods. The three totals are

```math
99-r,\qquad 14r-2e,\qquad
\sum_{x\notin H}\binom{b_x}{2}=r(r-1)-e-\sum_i\binom{d_i}{2}.
```

The third count starts with all common neighbors and subtracts those in $H$. Consequently

```math
0\le\sum_{x\notin H}\frac{(b_x-1)(b_x-2)}{2}
=99+r^2-16r+e-\sum_i\binom{d_i}{2}.
```

For $r=10$ and $e=20$ the degree sum is 40, so the last sum of binomials is at least 60. The right side is at most $-1$. Increasing $e$ raises that minimum sum by at least eight per added edge, by balancing the degrees. Thus **ten vertices span at most 19 edges**. This is the [block intersection polynomial argument of Soicher, Section 4.2](https://webspace.maths.qmul.ac.uk/l.h.soicher/nbip2_v2.pdf).

Multiplying by the number of labelled embeddings gives an inequality for counts alone, valid even for real nonnegative solutions at the next order. Indeed, outside degrees are the sizes of the attachment masks in the extension equations. The archived catalogue has two four-regular ten-vertex types. The assignment gives them positive counts 4 and 3.

At eleven vertices the same argument bounds the edge count by 22. Equality forces regularity of degree four, 66 outside points with one neighbor and 22 with two. These last 22 vertices are independent. With $h$ the indicator of the eleven-set and $m$ the indicator of the double neighbors, we have $Ah=3h+\mathbf1+m$. Using $A^2+A=12I+2J$ gives $Am=4(\mathbf1-m)$. In particular, each such eleven-set forces a coclique meeting the Hoffman bound.

## A different inequality involving two ten-vertex types

Represent adjacency by a sequence of decimal integers. Bit $j$ of row $i$ specifies adjacency to vertex $j$, with indices starting at 0. Let

```text
H = (240, 848, 352, 704, 387, 773, 15, 537, 54, 170)
F = (120, 424, 864, 195, 897, 7, 269, 26, 86, 20)
```

In $H$, vertices 3 and 5 are nonadjacent with common neighbor 9. Their second common neighbor $y$ lies outside $H$. None of the other eight vertices can be adjacent to $y$. Indeed, vertices 0, 1, 7 and 9 already have their full common-neighbor quota with 3. Vertices 2, 4, 6 and 8 have their full quota with 5. Therefore $y$ sees exactly 3 and 5.

Forget vertex 2, retain the other labels in increasing order, and append $y$ to obtain $F$. The deleted vertex is recoverable. Old vertices 5 and 6 have common neighbors 0 and 2 in $H$, and only 0 in the new copy. Thus labelled induced copies of $H$ inject into labelled induced copies of $F$. This also follows by comparing the two extensions to the same eleven-vertex type. The first extension is forced and the second has multiplicity at most one.

The automorphism group orders are 2 and 1. For counts of unlabelled induced subsets this gives

```math
2N_H\le N_F.
```

The zero-based catalogue indices are 48959 and 48301. Their archived values are 9 and 10, demanding 18 labelled copies on the left when only 10 are available on the right.

## Repair and reproducibility

Keep the counts of all types through nine and all induced ten-vertex types of minimum degree at least three, apart from setting the two four-regular counts to zero and changing the count at 48959 from 9 to 4. For each remaining ten-vertex type choose a vertex of degree at most two and delete it. In the resulting nine-vertex parent the number of outside vertices adjacent to all of the deleted vertex's neighbors is prescribed by a total, degree or codegree. Subtract the extensions with any additional neighbors. These have strictly more edges and are known in descending edge order. Work in labelled counts and divide by the child's automorphism order.

For order eleven, [the 7,660 integers](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-induced-flags/core11.txt) are the unlabelled induced counts for the types with minimum degree at least three, in increasing catalogue index. Apply the same downward substitution at this order. The full array now has 512,601 entries, including the empty type. The sum over the eleven-vertex level is 126,050,526,132,804. The prism count remains zero. As every extension count is nonnegative, every larger type containing a prism also has count zero.

To find the integers I used triangular elimination in the labelled counts. After initial trials with a linear solver I rescaled the free coordinates by rough expected populations, projected cyclically onto violated halfspaces, and rounded to integers. This was a proposal mechanism only. The certificate is the integer list and replay. No solver result or approximate inequality is used in the verification.

## Why the extended vector still fails

Fix the nine-vertex root at index 5570 with row masks

```text
(432, 160, 448, 192, 257, 3, 12, 15, 21).
```

Append a vertex with root mask 352, then a second with root mask 82. Each mask has three bits set. There cannot be two distinct outside vertices with mask 82 at the same labelled root, since they would share at least three neighbors. Thus the count of the first extension bounds the sum over both adjacencies between the new vertices. The three types are asymmetric.

| Induced extension | Zero-based index | Labelled count |
| --- | ---: | ---: |
| First vertex | 31491 | 45,007 |
| Both, nonadjacent | 382826 | 44,512 |
| Both, adjacent | 437569 | 1,196 |

The last two rows total 45,708, exceeding the first by 701.

This also proves **strict separation between the order-eleven system and the projection from order twelve**. In the first extension, anchors 1 and 4 are nonadjacent with no common neighbor yet. For each labelled copy, both common neighbors must still be added. In the count equations, if the first row has count $L$ and the other two rows sum to $C$, there are $2L-C$ choices of a common neighbor with root mask different from 82. Each of the $C$ choices with mask 82 extends to exactly one further common neighbor, necessarily with a different mask. Reversing the two additions preserves the labelled twelve-vertex population. Each of the $2L-C$ choices allows at most one such reverse extension, by the same remaining quota. Thus $C\le 2L-C$ and $C\le L$ in every nonnegative order-twelve solution. The argument only uses sums over all possible extension masks and relabelling of the same induced types.

## Checks

The [checker](check.py) computes the automorphisms and the switch directly. It checks the full adjacency identities on the nine-vertex rook graph and the 243-vertex ternary Golay graph, using [Davis's field construction](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/experiments/workspace/triangle_ball.py#L65-L85). The specific ten-vertex patterns do not occur there. To avoid a vacuous test it also checks the same switch on a five-vertex pair with positive rooted counts 8 and 8 in the rook graph, 440 and 8,360 in the ternary graph. Both hosts are vertex transitive. The exterior identity is checked on every rook subset and 244 nested subsets of the ternary graph.

Run `python3 check.py` here for these controls. For both count replays use Python 3.12 and `pynauty==2.8.8.1` with a clone of [the Davis archive](https://github.com/1337isnot1337/conway-99) containing commit `8fe94fac5cd577f24ae9d8571b3fc7639e8113f4`.

```sh
python3 check.py --archive "$CONWAY_CLONE"
```

The program verifies SHA-256 hashes of the original generator and both data files before using them. It regenerates the catalogue in its original order, checks all 512,601 extended counts for nonnegativity and integrality, evaluates every original equation, converts the induced core counts to ordinary core counts by edge deletion, and checks the prescribed zeros and 48 retained inequalities. It does not rederive those 48 inequalities or certify all the other searches in the archive.

The repair changes the two labelled counts in the switch from 18 and 10 to 8 and 50. The smallest of the 48 stored integer forms is then 3,182. This calculation does not establish positive semidefiniteness of any untested block, consistency at higher order or existence of a graph. Written argument with computational self-checks, without independent review or Lean verification.

The full array as ASCII decimal integers with one LF per entry has SHA-256 `9866863f1be4fca741e946afe7580acaaa5748d6ad262c5e9a32667bb6f77774`. A separate C++ calculation checked the same array and 2,662,147 equations before merging duplicate and vacuous marked equations, using parent orders one through ten. I checked that implementation against induced core counts obtained by enumerating embeddings in the two control graphs. This second calculation is a development cross-check. Only the Python replay and integer certificate are needed here.
