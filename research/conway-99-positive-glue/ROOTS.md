# No scaled A₃ on the positive side

12 December 2026. Research for [#1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352), using the [positive lattice](README.md). This is a necessary condition with a [finite enumeration](root_check.py). It applies at every remaining rank and either translated minimum. There is no assumption of a graph automorphism.

**Theorem.** Let $`A`$ be the adjacency matrix of an $`\mathop{\mathrm{srg}}(99,14,1,2)`$. There are no three integral vectors $`a,b,c`$ of squared norm 14 in its $`+3`$ eigenspace with all three pairwise inner products 7.

Consequently every completion $`N_H`$ from the first note has at most **140 signed roots**, with at most **10 root lines** active at any given vertex. Its root system is a sum of orthogonal copies of $`A_1`$ and $`A_2`$. The same holds for the underlying projected lattice $`B`$. The bound on the number of roots is per integral lattice. Vectors taken from different completions need not pair integrally.

## The support of one label

Call an integral $`+3`$ eigenvector of squared norm 14 a label. The following support description is due to prior work by Davis and Djematene's C1 project. See [sources](SOURCES.md). We include its short derivation to fix the coordinates in the check.

Both signs have at least six sites. Otherwise a nonnegative adjacency matrix on at most five sites would have spectral radius at least three, by restriction of the eigenvector equation to that sign. If the maximum degree is four, the induced graph lies in the cone over two disjoint edges, of spectral radius $`(1+\sqrt{17})/2`$. For maximum degree at most three, equality requires a cubic component. On at most five vertices it would be a four-clique, impossible. Thus all nonzero entries are units by the norm budget. Orthogonality to constants gives seven of each sign.

Each sign has internal minimum degree three. Some vertex has degree $`d\ge4`$ by parity. Its neighbors induce a matching with possible isolates. They need at least $`d`$ edges to the $`6-d`$ remaining sites, which can provide at most $`2(6-d)`$ by the common-neighbor bound. Equality forces $`d=4`$. The four neighbors form two matched pairs. The last two vertices are adjacent, each seeing one member of each pair, and their contacts are disjoint. This gives a graph $`D`$ with center 0. Its edges in the check are

```text
01 02 03 04 12 34 15 35 26 46 56
```

The sign equation permits only one edge between the two copies of $`D`$, joining their centers. Write $`G`$ for this 14-site graph, with the positive copy first.

## Reducing three labels to two faces of equal type

Suppose $`a,b,c`$ violate the theorem. Take $`v_0=0,v_1=-a,v_2=-b,v_3=-c`$. All six differences $`v_i-v_j`$ for $`i\lt j`$ are labels. At each vertex the four entries differ by at most one. A nonconstant site therefore induces a bipartition of the four indices.

On any face of three indices, group the nonconstant sites by which index is alone on its side of the restricted bipartition. Give a site sign $`+1`$ if the lone entry is larger, and $`-1`$ otherwise. Write $`w_i`$ for the signed indicator of the group isolated at $`i`$. Each difference is $`w_i-w_j`$. Since each pair of groups has size 14, all three have size seven. The signed sums are equal by orthogonality to constants. Normalize all signs on the face so the common sum is positive. The number $`k`$ of positive sites in each group is then 4, 5, 6 or 7. This is the type of the face. These choices of signs are for classification only.

**Finite lemma.** Type 6 is impossible. Two faces of the same type meeting in an edge can occur in this four-index configuration only in type 4. For their common oriented difference $`g=v_i-v_j`$ and remaining indices $`l,m`$, the three labels

```math
g,\qquad h=v_i-v_l,\qquad h'=v_i-v_m
```

must then share seven sites. In every type 4 face each normalized group induces a square on the four positive sites and a triangle on the three negative sites, with no edges between them.

Here are the details of the finite check. Each pair of distinct vertices has at most $`2-A_{uv}`$ common neighbors in any induced subgraph. We use this cap even when we allow unknown edges to be absent.

1. Use three blocks of seven positions, positive first in each. For two blocks the positive side of their difference consists of the first block's positive positions and the second block's negative positions. The other two parts form the negative side. Place any of the 1260 labelled copies of $`D`$ on each side and join the two centers. Record the two internal graphs and all possible sets of crossing edges. Within each block order its positive sites and its negative sites separately to minimize the edge lists internal to each sign. These two orders may be chosen once per block, since both internal lists are shared by its appearances in any pair.
2. Order the three internal graphs lexicographically. Choose the links between the first two blocks up to sign-preserving automorphisms of their internal graphs, then the links from the first to the last up to those of the last block. Take every remaining link set. Apply the common-neighbor caps on all 21 vertices. Inspect all three blocks for the type 4 assertion.
3. Choose every ordering of the three blocks and every identification of the first minus the second with the fixed signed $`G`$. Record the seven sites $`Y`$ in $`G`$ from the first block and the signed sites of the third block as they occur in the first minus the third. For each of these seven outside sites record its neighbors on $`G`$ and inside that block. Reordering by sign and contact set merely relabels these sites.
4. Take two such records of equal type on the same $`G`$. For the first we may arrange the normalized orientation by simultaneously negating the four vectors and interchanging $`i,j`$ if necessary. This preserves $`g`$ and replaces both other differences by their complements relative to $`g`$. The second record may require the opposite orientation. In that case replace its chosen seven sites by their complement on $`G`$ and negate the seven outside signs.
5. A pair of labels of inner product 7 agrees on all common sites, since their difference is a label with unit nonzero entries. They therefore share exactly seven sites. If the two records share $`t`$ sites within $`G`$, identify exactly $`7-t`$ pairs of outside sites with identical signs and contacts on $`G`$. Take every partial bijection of that size preserving adjacency among the identified sites. Combine the two recorded graphs. Ignore edges between the two unmatched parts. Adding such edges can only increase common-neighbor counts or decrease the allowed caps.

The [checker](root_check.py) uses only the Python standard library. The columns count the two-block choices after the within-sign ordering, the tested representatives surviving step 2, and the distinct records after step 3. The final column lists possible $`t`$ after the test, without asserting extension.

| Type | Two blocks | Three blocks | Records | Surviving overlaps |
| --- | ---: | ---: | ---: | --- |
| 7 | 1 | 1 | 1 | none |
| 6 | 16 | 0 | 0 | none |
| 5 | 1024 | 28 | 250 | none |
| 4 | 5476 | 108 | 432 | 7 |

## Four squares and four triangles would overuse the common neighbors

Two of the four faces have the same type, and any two faces share an edge. Apply the lemma. With $`t=7`$ the two chosen seven-subsets on $`G`$ coincide and the outside blocks are disjoint. The second record has the same orientation, since a complemented type 4 subset has only three positive sites of $`g`$. We obtain four pairwise disjoint signed indicators

```math
w_i=1_{S_i}-1_{T_i},\qquad 0\le i\le3,
```

where $`S_i`$ is a square, $`T_i`$ is a triangle, and they are anticomplete. Every difference $`w_i-w_j`$ is a label. Indeed the first two groups on $`G`$ are shared by both faces, and the remaining two differences to the first group are $`h,h'`$.

Thus $`z=(3I-A)w_i`$ is independent of $`i`$. On $`S_i`$ it is 1 and on $`T_i`$ it is $`-1`$. Outside that block a vertex sees at most one site of $`T_i`$ and at most two of $`S_i`$, since opposite square vertices already have two common neighbors. When two square sites are seen they are adjacent. Consequently $`z`$ takes only the values $`1,0,-1,-2`$. The row sums and the quadratic identity give

```math
\sum_v z_v=-11,\qquad
(z,z)=w_i^\top(21I-7A+2J)w_i=51.
```

If $`d`$ sites have value $`-2`$, the numbers with values $`1,-1,0`$ are respectively $`20-d,31-3d,48+3d`$.

For distinct $`i,j`$, every site in $`S_j`$ has one neighbor in $`T_i`$ and none in $`S_i`$, by its value 1. Each site in $`T_j`$ sees one more neighbor in $`S_i`$ than in $`T_i`$. The four edges from $`S_i`$ to $`T_j`$ therefore leave exactly one edge between $`T_i,T_j`$. In particular one vertex of $`T_j`$ sees a pair in $`S_i`$. Each square has just four outside vertices seeing pairs, one for each edge. Three are used by the other triangles, leaving at most one. Each value $`-2`$ requires such a pair at every square, so $`d\le1`$.

Call the 71 sites outside the four blocks exterior. The triangles send

```math
12\cdot14-24-12-48=84
```

edges to the exterior, after subtracting their internal, mutual and square incidences. The $`4-d`$ exterior positive sites each see all four triangles. No site of value $`-2`$ sees a triangle. At a site of value $`-1`$, seeing $`T_i`$ requires seeing two sites of $`S_i`$. Thus at most $`4(1-d)`$ edges go from the triangles to exterior sites of value $`-1`$. The zero sites receive at least $`64+8d`$ edges.

Count pairs of distinct triangles met at a common exterior neighbor. A site seeing $`h`$ triangles contributes $`\binom h2\ge h-1`$. Using the exact contribution at positive sites, the total is at least

```math
6(4-d)+(64+8d)-(48+3d)=40-d\ge39.
```

Yet each pair of triangles accounts for just 17 common-neighbor incidences on the entire graph, one adjacent pair and eight nonadjacent pairs. Four incidences come from the triangles themselves via the single connecting edge. The other two squares use eight more. This leaves at most five per triangle pair for the exterior, at most 30 in total. The contradiction proves the theorem.

## The integral root bound

A norm-two root $`r`$ of a completion gives a label $`g=\sqrt7 r`$ by the [integral encoding](README.md). In a fixed integral lattice, two distinct root lines are orthogonal or admit orientations $`r,s`$ with $`(r,s)=1`$. In the latter case $`r-s`$ is another root. These three lines form an $`A_2`$. Any additional line meeting one of the three nonorthogonally would give a forbidden triple. Indeed, take $`(r,t)=1`$ for an additional root. If $`(s,t)=-1`$, then $`t=r-s`$ by the norm identity. If it is 0, replace $`t`$ by $`r-t`$ to get all three products 1. If it is 1, the triple is already present. This proves the orthogonal decomposition.

At a vertex $`i`$, the marked vector $`a_i=\sqrt7 Qe_i`$ has squared norm $`42/11`$ and pairs with a root as $`g_i`$. In each active $`A_1`$ its squared projection is $`1/2`$. In an active $`A_2`$ exactly two lines are active and the projection has squared norm $`2/3`$, by the inverse Gram matrix of $`r,s`$ and the unit bound for all three pairings. For $`u`$ active single lines and $`v`$ active planes,

```math
u/2+2v/3\le 42/11.
```

It follows that $`u+2v\le10`$. Indeed $`3u/2+2v\le126/11`$ and an odd value of $`u+2v`$ costs at least an extra $`1/2`$ on the left. Each line is active at 14 sites, giving at most $`\lfloor990/14\rfloor=70`$ lines.

## Replay and scope

From the repository root run

```sh
python3 -I research/conway-99-positive-glue/root_check.py
```

The script checks the finite lemma. A second enumeration by fixing the signed 14-site support first, then independently matching the two copies on a seven-site complement, agreed on all contact projections. It gave respectively 1, 0, 40 and 108 projections after ordering the shared subset under the 16 sign-preserving automorphisms of the fixed support. These are author checks. No independent review or Lean run is claimed. The proof neither requires a root to exist nor eliminates all graphs.
