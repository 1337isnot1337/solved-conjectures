# Two inequalities for induced counts

These are necessary conditions for a Conway graph. We use the [local forest bound](FOREST.md) and count the same seven-vertex graph from three positions around squares. We give integer examples separating the two inequalities from the order-ten extension equations and 48 additional inequalities. The examples are assignments of counts. Existence remains unresolved.

## Statement

All counts are of **unlabelled induced subsets**. Write $`S_h`$ for the number of squares with $`h`$ edges between opposite caps, and $`P`$ for the number of triangular prisms. Let $`D=S_2`$. A prism direction on a square is the pair of opposite sides whose caps are adjacent. The two resulting triangles and the three edges between them form a prism. Each prism has three such faces. An unordered nonedge determines just one square since its two common neighbors cannot be adjacent. Consequently

```math
S_0+S_1+S_2=2079,\qquad S_1+2S_2=3P .
```

Use these additional counts.

* $`H`$ counts two matched pairs $`a,b`$ and $`c,d`$ in the neighborhood of a center $`r`$, together with two adjacent sites carrying opposite choices $`a,c`$ and $`b,d`$. The two sites are the second common neighbors of their respective choices, after $`r`$. Each seven-site set counts once. Its center is the unique degree-four site, and the other six have degree three.
* $`M`$ counts a square, the two caps incident to a corner, and two adjacent sites at the opposite corner, each seeing one of those caps and no other cap.
* $`O`$ counts a square, two opposite caps, and two adjacent sites at opposite corners, each seeing just one of the two caps, different for the two sites.

Here a site at a corner is an ordinary boundary vertex, adjacent just to that corner on the square. In the last two items each count agrees with that of one induced eight-vertex graph, as proved below.

**Theorem.** Every graph with the stated parameters satisfies both inequalities.

```math
4H+6P-D\le6237,\qquad 7H+M+O+12P-2D\le12474 .
```

The first inequality also says that the total number of marked corners is at most $`(3S_0+S_1)/2`$. In particular the mean over squares in a prism-free graph is at most $`3/2`$. For comparison, [Zhang's square switch](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md#switching-at-an-edge-with-two-marked-endpoints) gives mean at most two on the uncovered squares. Our bound on this latter mean improves it when $`S_0\gt S_1`$.

The graph counted by $`H`$ is also the seven-site sign support in the [positive eigenlattice note](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md). No eigenvector is required for this count. In Reimbayev's [order-seven notation, Figure 1](https://arxiv.org/pdf/2608.19410v1#page=4), $`H=z_2`$. The count $`n_3`$ of [pairs of disjoint triangles](https://arxiv.org/pdf/2508.03377v2#page=3) with exactly two joining edges is $`4158-3P`$, by using the directions without a prism. With the paper's $`z_2=n_3-z_{11}/4`$ the first bound reads

```math
z_{11}\ge 2n_3+2079-D.
```

Compare the [order-seven Hamiltonian paper, page 4](https://arxiv.org/pdf/2511.06572v1#page=4). The proof below uses neither paper's frequency formulas.

## Four kinds of witness edge

On a square write $`m_r`$ for the indicator that a corner $`r`$ is marked, and $`\ell=\sum_r m_r`$. The single witnesses are ordinary sites touching just one cap. Double witnesses are isolated among the witnesses. By the [fiber rules](FOREST.md#the-witnesses), an edge between singles has one of the following forms.

* The two sites are in the same fiber. This gives one occurrence of the type counted by $`M`$.
* The two sites see the same cap $`b`$. Write $`\beta_b=1`$ in this case and zero otherwise. They are in the two fibers off its side.
* They are at opposite corners and see caps on adjacent sides. Write $`\alpha_r=1`$ at the common corner of those sides, zero otherwise. The two witnesses are in the fibers at the two neighbors of $`r`$ on the square. Each occupies the only possible fiber there for its cap.
* They are at opposite corners and see opposite caps. This gives one occurrence of the type counted by $`O`$.

For the two eight-vertex assertions, take the square, the two specified caps, the two sites and precisely the edges stated in the definition. The opposite caps in the fourth case cannot meet because each has witnesses. In both graphs the only two vertices of degree four are opposite on the square. Their two common neighbors recover its other corners. For $`M`$, one degree-four site belongs to two triangles and the other to one. For $`O`$, each belongs to one. Once the square is recovered, the four remaining sites are distinguished as two caps and two ordinary sites by their square contacts. Conversely in any induced copy, no extra cap outside the copy can meet either of its ordinary sites, since a double witness has no witness neighbor. This proves the claimed equalities with the induced counts. For $`D`$, the square and its four caps have the two opposite-cap edges. Here all four corners have degree four and the caps have degree three, so this eight-site graph also counts each occurrence once.

For prior counts in another description, see [c9918 on pentagons and hexagons](https://github.com/1337isnot1337/solved-conjectures/blob/b1d9f14744656c8d689ff02abef87ffd41d48853/research/conway-99-cycles/README.md#2-the-overlap-along-three-edges). There the cell diagonal count $`D`$ is our $`H`$. Over the two nonedges of a square the length-two path count $`d_2`$ counts the marks and the specified length-three path count $`d_3`$ counts the $`\alpha`$ edges. That argument already gives their two global totals $`2H`$. In the prism-free [joint moments](https://github.com/1337isnot1337/solved-conjectures/blob/b1d9f14744656c8d689ff02abef87ffd41d48853/research/conway-99-cycles/MOMENTS.md), $`e_i`$ is our $`\beta`$ for the cap on the opposite side. The $`m_i`$ of those joint moments is a triangle count, different from the corner indicator here.

## A cycle around a triangle

Fix a triangle and order its vertices cyclically. A wing consists of the neighbors of one triangle vertex outside the triangle. These three wings are disjoint. Each vertex has its mate in its own wing and a unique neighbor in each other wing, by counting common neighbors with the other triangle vertices. The cross edges therefore form cycles, oriented to follow the cyclic parent order.

On one such cycle write $`x_i`$ for successive sites and $`p_i`$ for their parents, with indices taken cyclically and $`p_{i+3}=p_i`$. Put $`d_i=1`$ if $`x_{i+3}`$ is the mate of $`x_i`$, and zero otherwise. On length three all bits are zero. On longer cycles two consecutive bits cannot both be one. Otherwise $`x_{i+1}`$ and $`x_{i+3}`$ have the three distinct common neighbors $`x_i,x_{i+2},x_{i+4}`$.

At step $`i`$ take the square $`p_i,p_{i+1},x_{i+1},x_i`$. The cap on its first side is $`p_{i+2}`$. The five relevant indicators on this square are

```math
m_{p_i}=d_i,\quad m_{p_{i+1}}=d_{i-2},\quad
\alpha_{p_i}=d_{i-3},\quad \alpha_{p_{i+1}}=d_{i+1},\quad
\beta_{p_{i+2}}=d_{i-1}.
```

On a length-three cycle the first side has a prism direction. There are no marks or $`\alpha`$ edges and its cap has no witnesses. Otherwise use the following checks.

1. A mark at $`p_i`$ requires a witness at $`x_{i+1}`$ meeting both $`p_{i+2}`$ and the mate of $`x_i`$. The first requirement determines $`x_{i+2}`$. Its neighbor in the wing at $`p_i`$ is $`x_{i+3}`$, giving exactly the first bit. The reverse direction gives the second.
2. The $`\alpha`$ edge at $`p_i`$ must use $`x_{i-1}`$ at $`x_i`$, meeting the cap $`p_{i+2}`$. Its other end at $`p_{i+1}`$ must then be $`x_{i-2}`$. That end meets the mate of $`x_i`$ precisely when the mate is $`x_{i-3}`$. In this case $`x_{i-2}`$ cannot itself be the mate of $`x_{i+1}`$, by the consecutive-bit exclusion. Both sites are ordinary. Their adjacency rules out a double witness. Reverse the order to get the other $`\alpha`$ bit.
3. The two witnesses of $`p_{i+2}`$ are $`x_{i-1},x_{i+2}`$. Their adjacency is exactly the last bit.

Every square with a distinguished side occurs once as the triangle and directed step vary. The side supplies the triangle and the opposite side supplies the cross edge. A bit $`d_i=1`$ gives an occurrence of $`H`$ centered at $`p_i`$, using the given triangle, the triangle on $`p_i,x_i,x_{i+3}`$, and the edge $`x_{i+1}x_{i+2}`$. Conversely at either triangle of such an occurrence, exactly one directed three-step path between the other matched pair passes through the two remaining sites in the required wing order. Thus each occurrence contributes twice.

Let $`L_*`$ be the total of $`\ell`$ over all squares. Sum the five indicators, retaining the vertex at which they are counted if desired. A corner is met on two sides, a cap on one. Each bit occurs twice as a mark and twice as an $`\alpha`$, always at its parent, and once as a $`\beta`$ at that same vertex. Hence

```math
L_*=\sum \alpha=\sum \beta=2H,\qquad
\sum E=4H+M+O ,
```

where $`E`$ is the number of witness edges on a square. The first equality through $`2H`$ holds at each fixed vertex when $`H`$ is counted there by its center. There is also a joint identity. Over all squares and their sides $`rs`$, with edge cap $`b`$, one has

```math
\sum \beta_b(\alpha_r+\alpha_s)=2\sum m_r m_s .
```

Both sides sum twice the products $`d_i d_{i-2}`$ over the directed cycles.

## Summing the local bounds

Put $`A_*=\sum_{r\in S}\alpha_r`$ and $`B_*=\sum_{b}\beta_b`$ for a single square. For $`h=0`$,

```math
A_*+B_*+2\ell\le6,\qquad 2E+3\ell\le12 .
```

The second follows term by term from the forest bounds. For the first those bounds suffice except at two opposite marks and at three marks. An $`\alpha`$ edge requires both neighboring corners unmarked, and a $`\beta`$ edge requires both endpoints of its side unmarked. Thus two opposite marks allow at most two $`\alpha`$ edges and no $`\beta`$ edges. Three marks allow neither. At $`h=1`$ the two left sides are at most two and four. At $`h=2`$ both vanish. Summing gives

```math
8H\le 6S_0+2S_1,\qquad
14H+2M+2O\le12S_0+4S_1 .
```

These are the stated inequalities. In particular each of them uses all the squares of the same graph.

## Exact separation from a finite system

The following certificate uses the zero-based order in [Cinna Davis's generator](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/subgraph_counts.py). The induced indices for $`P,H,O,M,D`$ are respectively 99, 307, 1212, 1217 and 1223. [The checker](census.py) verifies these identifications by graph isomorphism.

The finite system consists of the following tests.

* All 48,965 induced counts through order ten are nonnegative integers and satisfy all 180,445 equations generated by `identities`. These include the level totals and the one-site extensions with zero, one or two required contacts.
* After conversion to ordinary subgraph counts, check all 59 required zeros, including coordinate 521, in [the archived point](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01-round0-rounded-counts.json).
* Check the 48 scalar inequalities in [the retained cut file](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01.json).

All three rows below passed this system. The last two columns are the left sides of the theorem. No claim about the other positive-semidefinite or flag tests in the archive is made for the two added assignments.

| Assignment | Seven-site count | Same fiber | Opposite caps | Least retained cut | Bound 6,237 | Bound 12,474 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Davis archive | 243 | 825 | 378 | 3,182 | 972 | 2,904 |
| First | 1,560 | 15 | 0 | 3,310 | **6,240** | 10,935 |
| Second | 1,500 | 1,989 | 0 | 0 | 6,000 | **12,489** |

All have $`P=D=0`$. Thus the first assignment violates just the first of the two inequalities, the second just the second. Neither inequality follows from this finite system even with the other inequality imposed. The archived point survives both.

### Reproduction

Use Python 3.12 and `pynauty==2.8.8.1`. From this directory run the following with a local clone of [Davis's archive](https://github.com/1337isnot1337/conway-99) containing commit `8fe94fac5cd577f24ae9d8571b3fc7639e8113f4`.

```sh
python3 census.py "$CONWAY_99_REPOSITORY"
```

[The input table](counts.tsv) gives the two new induced vectors on the 550 minimum-degree-at-least-three types, including the empty graph. A missing row among these 550 means both entries vanish. For each other type, delete a vertex of degree at most two. Use the corresponding extension equation on the parent to recover the labelled count, subtracting all strict supersets of that contact mask. At each order, process larger edge counts first so all these terms are known. Divide by the automorphism group size to return to induced subset counts. The checker then evaluates every equation, including those not used in reconstruction. For the ordinary counts, delete all possible edge subsets preserving minimum degree three and count the resulting types with multiplicity. The archived input is checked alongside the two new inputs, including exact agreement with its ordinary vector and its 48 evaluations.

For discovery I used the triangular elimination arrays and induced-to-ordinary conversion from [c9911's count investigation](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/check.py) and its working files. I fixed the seven-site count, added violated inequalities to a real feasibility program and solved for integer points in enlarging coordinate boxes on its support. The replay uses no optimizer, precomputed elimination array or numerical tolerance. It reuses the same three hash-checked Davis inputs as the c9911 replay. Neither the assignments nor their verification represent any assertion of extensibility to eleven sites.
