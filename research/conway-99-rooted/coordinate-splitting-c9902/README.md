# Odd discriminant classes inside the rooted 40-space

Research note for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 2026-12-12.
[Overlap and sources](SOURCES.md) · [Integer checks](check.py) · [Discriminant forms after deleting adjacent stars](EDGE.md) · [Integral contact index](SMALL.md) · [Puncturing to 84 coordinates](PUNCTURE.md) · [Binary cuts and checkerboards](DYADIC.md)

This is a necessary condition. The graph's existence remains unresolved here.
The argument uses neither an automorphism nor a choice between the squared minima $178/9$ and $196/9$ on the other eigenspace.

## Statement

Fix any vertex of a hypothetical $`\mathrm{srg}(99,14,1,2)`$.
Use [the rooted decomposition](../README.md), with $N$ the unsigned $14$ by $84$ matrix of nonmate pairs of neighbors, $M$ the mate involution, $B$ the outer adjacency, and $`K=\ker N\cap\mathbb Z^{84}`$.
Let $T$ be the integral $+3$ summand of $K$. Write $`K^*`$ for the dual in its own span with the ordinary dot product.

Consider the lattice $`R=T_{\mathbb Q}\cap K^*`$. For $`y\in R`$ put $`l=15(y\cdot y)/2`$.

**Short vectors.** The height $l$ is integral. Every nonzero vector with $`l\lt40`$ has height $20,32$ or $36$ and is constant on each of the 21 four-vertex blocks between pairs of mate axes. These vectors lie in a fixed 14-dimensional space. The [block counts](#exact-block-counts) below recover all three coefficients of the theta series of $`\sqrt{15}R`$ exactly from graph configurations. In particular the ordinary squared minimum of $R$ is at least $8/3$, with equality precisely at a root on a grid.

Heights $40$ and $42$ require the signed configurations below. Height $41$ is impossible. If $l$ is divisible by seven and $y$ is nonzero, then $`l\ge42`$.
In particular every maximal isotropic extension $F$ at seven of $`(4I+B)K`$, in the metric $`\langle x,y\rangle=x\cdot y/7`$, satisfies

```math
\min_{0\ne y\in F^*} 15\langle y,y\rangle\ \ge\ 12.
```

The result concerns the embedding in the specific pair coordinates. The abstract local discriminant calculation is due to [Dilan Djematene, note 80, L17](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/80_ETINCELLE_ARITHMETIQUE.md).
We use the positive charge labels of [Yongxian Zhang, complementary rank 56, sections 1 and 2](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/complementary-rank56/README.md).

## Why this is a dual minimum

Write $P$ for the orthogonal projector onto $`T_{\mathbb Q}`$.
On $K$ one has $`4I+B=7P`$.
By L17, $T$ is even, unimodular at two, and has elementary discriminant groups at $3,5,7$ of dimensions $8,6,k$ respectively.
In particular $`\det T=3^8 5^6 7^k`$, and the $7$-form is split.
For clarity, split here means a totally isotropic subspace of half the dimension.
The $7$-primary discriminant has determinant character $`(-1)^{k/2}`$ over $`\mathbb F_7`$, as required since $-1$ is nonsquare.

Put $`W=7PK`$ with the divided metric.
This is even integral since for $`x\in K`$ one has $`\langle 7Px,7Px\rangle=x\cdot(4I+B)x`$ and $B$ is symmetric with zero diagonal.
At seven, $K$ is unimodular and $T$ is primitive, so $`PK=T^*`$ locally in the ordinary metric. Indeed every linear functional on a primitive summand extends to the free ambient module.
Thus a local Gram matrix for $W$ at seven is $`7G_T^{-1}`$ for an ordinary local Gram matrix $G_T$ of $T$.
In a decomposition $`G_T=U\perp7V`$ with both blocks unimodular, $V$ has rank $k$ and determinant character $`(-1)^{k/2}`$.
Since $`3^8 5^6`$ is a square, $U$ has the same character. The discriminant of $W$ therefore has dimension $40-k$ and character $`(-1)^{(40-k)/2}`$, also split.
At all other primes $W=T$ locally as modules, with the form divided by the unit seven.
It follows that $F$ is even, of determinant $`3^8 5^6`$ and discriminant exponent $15$.

For $`y\in F^*`$ one has $`y\cdot x=\langle y,7Px\rangle\in\mathbb Z`$ for every $`x\in K`$.
Moreover $`15\langle y,y\rangle`$ is integral by the exponent, and even since $`15y\in F`$ and $15$ is odd. In particular $`l=7\cdot 15\langle y,y\rangle/2`$ is divisible by seven. The stated bound follows from the short-vector result.

## The odd residue and the star inequality

Now let $`0\ne y\in R`$.
The exponent of the discriminant of $K$ at odd primes divides $15$.
This follows also from the primitive orthogonal complement of $K$ in $`\mathbb Z^{84}`$, generated at odd primes by the rows of $N$.
Indeed, if all sums $`a_i+a_j`$ on nonmate pairs are integral at an odd prime then a triangle of nonmate pairs gives $`2a_i`$ integral for each $i$.
The Gram matrix of those rows is $`G=NN^\mathsf T=11I+J-M`$.
In mate-antisymmetric coordinates it is $12I$, and in mate-symmetric coordinates it is $`10I+2J_7`$, whose inverse is $`I/10-J_7/120`$.
The complement and $K$ have isomorphic discriminant groups by primitivity in a unimodular lattice, or by extending integral linear functionals and projecting.
At two $y$ pairs integrally with $T$ and $T$ is unimodular there.
Hence $`z=15y`$ belongs to $K$. Since $`15(y\cdot y)=z\cdot y`$ is integral and $`z\cdot z`$ is even, $l$ is an integer.

Modulo $15$, $z$ annihilates $K$. The matrix $N$ is surjective modulo $3$ and $5$ by the same triangle argument. Since the integral kernel is primitive of rank $70$, its reduction is the full kernel at both primes.
Consequently $`z\equiv N^\mathsf T a\pmod {15}`$ for a unique $a$ modulo $15$, with $`Ga\equiv0`$.
Splitting into the two mate spaces gives precisely

```math
a_{i,\pm}=5s\pm5t_i+3b_i\pmod {15},\qquad
s,t_i\in\mathbb F_3,\quad b_i\in\mathbb F_5,\quad \sum_i b_i=0.
```

Take representatives in $`\{0,\ldots,14\}`$, put $`w=N^\mathsf T a`$, and write $`z=w+15n`$.
Since $`Nz=0`$, we have $`2\sum_e z_e=0`$, hence $`\sum n_e=-12\sum a_i/15`$ is a multiple of four.
Expanding $`(z-w)^2`$ using $`z\cdot w=0`$ yields

```math
30l+\lVert w\rVert^2=225\lVert n\rVert^2\equiv0\pmod {450}.
```

For each anchor $i$ take the twelve residues on its star in the interval $0$ through $14$.
Their sum is $15u$. Subtract $15$ from the $u$ largest entries and call the sum of the resulting squares $`L_i`$.
This minimizes the squared norm for that star subject to sum zero.
Indeed if two entries of a minimizing lift differ by more than $15$, shifting $15$ between them improves the cost. Thus all entries lie within $15$ of zero, and a nonzero entry of magnitude $15$ is impossible as it would require an opposite sign. Among the remaining choices one minimizes by subtracting from the largest residues.
Counting every edge twice gives $`\sum_i L_i\le60l`$.

The [finite checker](check.py) runs with `python3 check.py` in this directory and uses only integers.
Swap mates to put each $t_i$ in $`\{0,1\}`$ and sort the seven pairs $`(b_i,t_i)`$.
Global negation reduces $s$ to $0$ or $1$. For $s=0$ keep the lexicographically lesser of the two sorted lists related by negating the $b_i$.
Letters a through e represent $b_i$ equal to $0$ through $4$, with capitals for $t_i=1$.
There are $3488$ representatives with total orbit size $102515625$.
For $`1\le l\le42`$ the congruence and inequality leave 23 pairs of a pattern and a height.

## Lifting to all 99 sites

A lift can be chosen separately for each of the 23 rows. Choose an integer charge $q$ from the small table in the checker.
Let $`v_i\equiv15q-2a_i\pmod{30}`$. Take representatives from $-15$ through $14$, except that for `1CCdddde` we add $30$ at indices $1,3$ (zero-based).
Put $`s_v=\sum v_i`$ and define the root, anchor and outer entries of $b$ by

```math
b_o=2q-s_v/10,\qquad
d=\frac{(4I+M-J)v+15q\mathbf1}{30},\qquad
x=y+\frac{N^\mathsf T v}{30}.
```

The outer entries are integers by construction. Integrality of the root and anchors is checked by direct substitution.
The rooted identities $`BN^\mathsf T=N^\mathsf T(J-I-M)`$, $`Ny=0`$, $`By=3y`$ and the formula for $G$ give

```math
Ab=3b+q\mathbf1,\quad \sum b_i=9q,\quad
Nx=3d+(q-b_o)\mathbf1-Md,\quad
\lVert x\rVert^2=\frac{120l+v^\mathsf T Gv}{900}.
```

In particular the outer cost and all star sums are known without enumerating the individual entries.
Put $`t=\lVert b\rVert^2`$.
The following tests eliminate 14 of the 23 rows.

1. Three violate $`\sum_i\lvert(Nx)_i\rvert\le2\sum_e\lvert x_e\rvert\le2\lVert x\rVert^2`$.
2. Five have $q=0$ and $`0\lt t\lt12`$. In fact for $q=0$ and $`0\lt t\le12`$ every entry has magnitude at most one. Otherwise after a sign change the positive mass is at least eight from a site of value at least two and its neighbors. The negative mass is equal, which is too much. Each sign set has minimum internal degree three. No site in a sign set of size at most six can have internal degree $D$ at least four. The $D$ neighbors induce a matching with possible isolated vertices, so need at least $D$ edges to at most $`5-D`$ remaining sites. Those sites can supply at most two each by the common-neighbor bound. Thus each set is cubic, even in size, and cannot be a four-clique. Both must have size six.
3. Three have $`\lvert q\rvert=1`$ and $t=11$ or $13$. Change sign to $q=1$. In $`\sum b_i(b_i-1)=t-9\le4`$ the only exceptions to zero or one are at most two entries in $`\{-1,2\}`$. A negative entry cannot have neighbor sum $-2$, as there is at most one other negative. A two cannot have a zero neighbor, which would have neighbor sum at least two. There are fewer than 14 other positive sites.
4. Row `0aaaabCC` gives $q=0,t=12$ with root zero, two positive anchors, two negative anchors and outer cost eight. Each positive anchor requires outer star sum three. There are just four positive outer sites by step 2. Two distinct stars meet in at most one site, so they cannot each contain three.
5. In the two rows below, and in all nine remaining rows, the two star inequalities in step 1 are equalities. Consequently $x$ has entries $0,1,-1$ and every nonzero entry joins anchors whose star sums both have its sign.
   * Row `1aBBddde` has $q=0$, positive star sums one at indices $2,4$ only, and both those anchors have value one. The only positive outer site is their pair. It cannot get neighbor sum three.
   * Row `1CCdddde` has $q=2$, two anchors of value two at $1,3$, and two of value $-1$ at $12,13$. The outer sites are nonnegative with sixteen ones. The star sums are eight at each double, two at indices $4$ through $11$, and zero elsewhere. The pair of doubles must be positive since it sees both doubles. This uses two of the sixteen stubs at the doubles, leaving just fourteen for the other fifteen positive sites. A positive pair avoiding both doubles has zero-valued parents and requires five positive outer neighbors. All other positive sites contain a double. It sees at most two sites on each double by the common-neighbor condition, a contradiction.

## Exact block counts

Let $`C_{ij}`$ be the four outer sites with parents on axes $i,j$. Use $`\pi`$ for orthogonal projection onto $`K_{\mathbb Q}`$.
Since $`y=\pi x`$, the five rows surviving below height $40$ have the following complete list of shapes, up to axis permutations and overall sign. Here a block denotes its indicator.

| Pattern | Height | Outer part $x$ |
| --- | --- | --- |
| `1aabbbbb` | 20 | A single block |
| `1addddee` | 32 | Two blocks with one common axis |
| `0acccddd` | 36 | Three blocks with one common axis |
| `0bbbdddd` | 36 | The three blocks of an axis triangle |
| `0aaabbee` | 36 | The difference of two blocks on disjoint axes |

Indeed in the single block and the axis triangle the nonzero stars have respectively degree two on two axes and degree four on three axes. The only simple graph with those degrees on allowed pairs uses all available edges. For two or three blocks with common axis the two anchors of that axis each have degree four or six, and the four or six others have degree two. As the two high anchors are mates, all edges across are forced. The difference row consists of degree two separately on two axes of each sign.

Conversely each indicated $`\pi x`$ belongs to $`K^*`$ and qualifies exactly when $`B\pi x=3\pi x`$. For weights $`w_{ij}`$ on blocks, total $h$ and weighted degrees $`d_i`$ on the seven axes, the value of $`15\pi x`$ on block $ij$ is

```math
15w_{ij}-3(d_i+d_j)+h,
```

by $`\pi=I-N^\mathsf T G^{-1}N`$. The block-constant kernel has dimension $21-7=14$ by the rank of unsigned incidence on seven points. The checker uses this explicit projection to verify heights and distinctness of all signed vectors. For the three-block stars the two complementary triples around one axis give opposite vectors, since a whole star projects to zero. Keeping just one triple per complementary pair before adding both signs gives $42,210,140,70,210$ distinct possibilities respectively in table order.

For a block $e$ put $`S_e`$ equal to the block together with the root and its four parents. Use the [defects of Zhang](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/big-triangle-wing.md)

```math
v_e=(A-3I)\mathbf1_{S_e}-\mathbf1 .
```

They vanish at the root and anchors and are $-4$ eigenfields when nonzero, so their restrictions to the exterior are in $K$. Projecting there gives $`v_e|_X=(B-3I)\pi\mathbf1_{C_e}`$. Thus the block tests above are precisely linear relations on these defects.

Write $G_o$ for the number of induced nine-site rook grids through the root. For $k=12,18$ let $L_k$ count, summed over the seven triangles through the root, the unions of components of the cubic wing graph which together have size $k$.
Let $Q_o$ count axis triangles with twelve internal edges among their twelve outer sites, and $E_o$ count unordered disjoint axis pairs of blocks with equal defects, including zero defects.
Then the coefficients $`n_l=\#\{y\in R:15(y\cdot y)=2l\}`$ obey

```math
n_{20}=2G_o,\qquad n_{32}=2L_{12},\qquad
n_{36}=L_{18}+2Q_o+2E_o.
```

To see the first two identities and the first contribution to the third, fix a central axis $i$. Its triangle with the root has a cubic graph on its 36 wing vertices. Each of the other six axes $j$ contributes its two anchors and $`C_{ij}`$. The two anchors are mated and all their other wing contacts are in that block. Every block site has one such parent and two more wing neighbors, both in blocks at $i$, by the one-neighbor-in-each-wing rule. For any chosen subset of the six groups, evaluate the sum of their defects on the chosen blocks. At each site this gives its number of neighbors in the chosen blocks minus two. Hence vanishing implies a union of components. For the converse the sum vanishes on the chosen blocks by closure. Its squared norm equals minus seven times its sum there since $`(B-3I)^2=-7(B-3I)`$ on $K$. Thus the whole sum vanishes. A single closed group is a triangular prism with the two anchors on one of its matching edges, so together with the central triangle gives a grid. Equivalently $v_e=0$ forces the two allowable sign flips at every site of $`C_e`$ and gives the rook adjacency directly. A grid through the root determines precisely one such block.

For the axis triangle with outer union $Y$, the sum of its defects on a site in $Y$ equals its internal degree in $Y$ minus two. The same norm identity gives squared norm $`14(12-e(Y))`$, where $`e(Y)`$ counts the induced edges. This recovers [Djematene's triangle equality case, note 115](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/115_LEMME_DU_TRIANGLE.md). The last shape tests equality of defects directly.
For the earlier global charge correspondences see Zhang's [twelve-site](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/plus22-twelve-wing-unions.md) and [eighteen-site](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/plus27-eighteen-wing-unions.md) wing results.

## The next two possible heights

At height $40$, `1aaEEEEE` has charge $-1$ and cost $21$. Its outer entries consist of two disjoint positive pairs matching the first four anchors, and all ten negative pairs among the five anchors $5,7,9,11,13$. Row `0Bccccdd` has charge $1$ and cost $21$, with root value two. Its four positive pairs match indices $2$ through $9$ and its four negative pairs join anchor $1$ to indices $10$ through $13$. These descriptions follow from the printed star sums by saturation.

Height $42$ is the first multiple of seven remaining. Number anchors from $0$ to $13$, with consecutive mate pairs.

* For `1Addddee`, $q=0$ and the squared norm is $14$. The root is $-1$, anchor $0$ is $1$ and anchors $10$ through $13$ are $-1$. The rest of the anchors are zero. The outer cost is $8$ and the star sums are `4 0 1 1 1 1 1 1 1 1 -1 -1 -1 -1`. This gives seven sites of each sign, with the root on a crossing edge. The unique-edge and seven-site structure is [Zhang's norm-14 classification](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/plus14-old-shell-bridges.md).
* For `0ABccddE`, $q=1$ and the squared norm is $25$. The root and anchor $12$ are both $2$. The anchor list is `1 0 0 -1 1 1 1 1 0 0 0 0 2 1`. The outer cost is $10$ and the star sums are `2 -2 0 -4 1 1 1 1 -1 -1 -1 -1 4 0`. Each sign therefore occupies five outer pairs giving degrees $4,2,1,1,1,1$ on its own six anchors. The two high anchors must be joined, since otherwise six required incidences would have only four available ends. One low anchor meets the degree-two anchor and the other three meet the degree-four anchor. There are four choices on each side before imposing the unknown edges of $B$.

These are necessary configurations. The finite computation only enumerates residue data and checks the lifts and block projections. It neither constructs an adjacency matrix nor excludes all extensions.
