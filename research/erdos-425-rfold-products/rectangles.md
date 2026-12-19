# Four-product collisions in group tables and digit constructions

**Research result for [Erdős #425(ii)](https://www.erdosproblems.com/425), order four.** We rule out all restrictions of group tables and two families of digit constructions as counterexamples via the [balanced three-prime construction](even-reduction.md). The arbitrary three-partite case remains open. This is a written partial result, without independent review or formal verification.

Let $`H\subseteq X\times Y\times Z`$ be linear, so that any two coordinates determine at most one edge. A trade of volume four consists of eight different edges divided into two groups of four with identical multisets in each coordinate. Suppose that $`H`$ contains no such trade. Write $`m=|H|`$. When all three parts have size at most $`q`$, the scale to beat in the balanced construction is $`q^{15/8}`$, even before paying for primes.

## Paired rows and columns

Take a list of ordered pairs $`(x_i,x'_i)`$ of rows and a list $`(y_j,y'_j)`$ of columns. All entries of the row list must be distinct, and likewise for the column list. Put a mark at $`(i,j)`$ if, for some $`z_{ij}`$, both

```math
(x_i,y_j,z_{ij}),\qquad (x'_i,y'_j,z_{ij})
```

belong to $`H`$. Four marks cannot form a rectangle. Indeed, take the first edge on the diagonal and the second edge off the diagonal. Take the complementary choices for the other group. Each row and column pair contributes each of its two entries once to each group. Each cell contributes the same third label to both groups. All eight edges are distinct by the row and column conditions.

With at most $`U`$ pairs in each list, this bounds the number of marks by $`B(U)=U^{3/2}+U`$. Pad the array with empty rows and columns. If there are $`b`$ marks and the column counts are $`d_j`$, then

```math
b^2/U-b\ \le\ \sum_j d_j(d_j-1)\ \le\ U(U-1),
```

since two rows meet in at most one marked column. This proves the bound.

## Arbitrary subsets of group tables

Let $`X,Y,Z`$ be copies of a finite group $`G`$ of order $`q`$, with $`z=xy`$ on every edge. The group need not be abelian. Then

```math
m\le q+\sqrt{18}\,q^{7/4}.
```

Two distinct edges with the same third entry have first two entries $`(x,y)`$ and $`(xg,g^{-1}y)`$ for a unique $`g\ne 1`$. For each fixed $`g`$ partition the row pairs $`(x,xg)`$ into at most three lists with disjoint entries within each list. To do so, color successive arcs of each cycle of the permutation alternately, using a third color for the last arc of an odd cycle. Do the same for the column permutation $`y\mapsto g^{-1}y`$. The nine combinations give at most $`9B(q)`$ ordered edge pairs for this $`g`$. Thus

```math
m^2/q-m\ \le\ \sum_z \deg(z)(\deg(z)-1)
\ \le\ 9(q-1)B(q).
```

The stated estimate follows. It also applies after arbitrary separate relabelings of the three parts.

## A bound at a cut in the coordinates

Write a row as $`(a,s)`$ and a column as $`(b,t)`$, with at most $`U`$ possible prefixes on either side and at most $`V`$ possible suffixes. For a given block $`(a,b)`$, call $`(s,t)`$ a position. Suppose that

- each block uses at most $`D`$ distinct third labels, and
- across all blocks together there are at most $`R`$ distinct unordered pairs of different positions that receive the same third label in some one block.

There is no restriction on the third label shared by a pair as the block changes. Then

```math
m\ \le\ U^2 D+\sqrt{2U^2 D\,R\,B(U)}. \tag{1}
```

In fact, if $`d_{abz}`$ counts edges of label $`z`$ in a block, at most $`U^2D`$ such counts are positive. Hence

```math
\frac{m^2}{U^2D}-m
\ \le\ \sum_{a,b,z}d_{abz}(d_{abz}-1)
\ \le\ 2R B(U).
```

For the last inequality fix a pair of positions $`(s,t),(s',t')`$. Linearity gives $`s\ne s'`$ and $`t\ne t'`$. Apply the rectangle bound with row pairs $`((a,s),(a,s'))`$ and column pairs $`((b,t),(b,t'))`$. Each marked block contributes two ordered pairs. Solving the quadratic gives (1).

## Consequences for words

Use words of length $`d`$ over an alphabet of size $`p`$ for all parts, with $`q=p^d`$. Assume that on the retained edges the first $`j`$ letters of $`z`$ depend only on the first $`j`$ letters of $`x,y`$, for each $`j`$. We may cut after any $`0\le j\lt d`$ and take $`U=p^j`$, $`V=p^{d-j}`$, $`D=V`$.

### Arbitrary prefix-dependent rule

Taking $`R\le V^4/2`$ in (1) gives

```math
m\le q^2\left(\frac1V+\sqrt{2}\,\frac{\sqrt V}{U^{1/4}}\right).
```

At $`j=\lfloor6d/7\rfloor`$ this is at most $`(1+\sqrt{2}\,p^{3/4})q^{13/7}`$. In particular it saves a power over $`q^{15/8}`$ when $`p=q^{o(1)}`$. If $`y_d=x_d`$, there are only $`V^2/p`$ possible positions, so the second term in parentheses gains a factor $`1/p`$. This gives $`(1+\sqrt{2})q^{13/7}`$ uniformly in the alphabet size with that last-letter condition.

### The delayed cubic rule

For the construction of [Kong, Shangguan and Wang, v2, equations (2)–(3)](https://arxiv.org/pdf/2611.05261v2#page=4), every trade-free subgraph satisfies

```math
m\le (1+\sqrt{2})q^{9/5}.
```

Here $`p\gt 3`$ is prime, $`y_d=x_d`$, $`z_1=x_1+y_1`$, and $`z_i=x_i+y_i+x_{i-1}y_{i-1}^2`$ for $`i\ge2`$. Drop the progression-free restrictions on the differences. At any cut the only dependence of the output suffix on the input prefixes is an additive shift in its first letter. In particular the partition of suffix positions by equal output suffix is independent of the block before deletions.

In a fixed output class, specifying the first $`d-j-1`$ letters of the row suffix determines the corresponding column letters successively. The final equation determines $`x_d=y_d`$ since two is invertible. Each class thus has at most $`V/p`$ positions, among $`V^2/p`$ in total. This gives $`R\le V^3/(2p^2)`$. From (1),

```math
m\le q^2\left(\frac1V+\frac{\sqrt{2}}{pU^{1/4}}\right).
```

Take $`j=\lfloor4d/5\rfloor`$. Then $`V\ge q^{1/5}`$ and $`pU^{1/4}\ge q^{1/5}`$, as required.

The latter argument only uses the common partition and its class sizes. A different injective relabeling of the output suffix for every pair of input prefixes preserves the conclusion. This is compatible with the paper's exclusion of eight edges on at most eleven vertices. A marked rectangle can use twelve vertices, and the argument does not require an extra coincidence.

See the [source check](sources.md) and [finite check](check_rectangles.py).
