# Bounded gaps with Poissonian pair and triple correlation

[Aistleitner, Blomer and Radziwiłł](https://ems.press/content/serial-article-files/42560#page=8) ask in their closing remarks whether the two correlation conditions permit bounded gaps. We give a deterministic example. The [finite-order theorem](FINITE-ORDER.md) treats the growth of the best bound as the number of prescribed correlations increases.

## The statement

For a strictly increasing sequence $`0\le\gamma_1\lt\gamma_2\lt\cdots`$ write

```math
 T_j(I_2,\ldots,I_j;N)=\frac1N
 \sum_{\substack{1\le i_1,\ldots,i_j\le N\\ i_a\ne i_b\ \mathrm{for}\ a\ne b}}
 \prod_{\ell=2}^j
 \mathbf 1_{I_\ell}(\gamma_{i_\ell}-\gamma_{i_1}).
```

We say the sequence has Poissonian correlations through order $`k`$ if $`\gamma_N/N\to1`$ and, for every $`2\le j\le k`$ and all bounded intervals $`I_\ell\subset\mathbb R`$,

```math
 T_j(I_2,\ldots,I_j;N)\longrightarrow
 \prod_{\ell=2}^j |I_\ell|.
```

These are the ordered, distinct-index tests of [equation (1.3)](https://ems.press/content/serial-article-files/42560#page=3) with the normalization in [equation (1.5)](https://ems.press/content/serial-article-files/42560#page=5). The pair statistic is unchanged by exchanging the two indices.

**Theorem.** There is an explicitly specified sequence with Poissonian correlations through order three and

```math
 \gamma_{i+1}-\gamma_i\lt3\quad(i\ge1),
 \qquad
 \limsup_{i\to\infty}(\gamma_{i+1}-\gamma_i)=3.
```

## A period of two unit cells

Begin with a reference law on the whole real line with independent choices in the cells $`[a,a+1)`$ for integers $`a`$.

* In even cells put one uniform point.
* In odd cells put three independent uniform points with probability $`1/3`$ and no points otherwise.

Let $`M`$ denote the cell count, and $`(x)_s=x(x-1)\cdots(x-s+1)`$. The first moment is one for both parities. The second and third falling factorial moments are both zero in even cells and both two in odd cells.

For $`1\le j\le3`$ let $`\rho_j(x_1,\ldots,x_j)`$ denote the density of the expected counting measure of ordered tuples of distinct points. On each product of cells it is the product over occupied cells of $`\mathbb E(M)_s`$, where $`s`$ labelled coordinates lie in that cell. This follows by conditioning on the counts and using independent uniform positions.

If all coordinates lie in distinct cells, the density is one. Otherwise exactly one cell is used at least twice, since the tuple has size at most three. Its parity determines whether the density is zero or two. Consequently, for almost all tuples,

```math
 \rho_j(x_1,\ldots,x_j)+\rho_j(x_1+1,\ldots,x_j+1)=2 .
```

Fix the differences $`u_i=x_i-x_1`$. Integrating the two terms together over $`0\le x_1\lt1`$ gives an integral of two over one period of the anchor. Integrating the differences in the prescribed intervals shows that the expected number of qualifying tuples anchored in $`[0,2)`$ is

```math
 2\prod_{\ell=2}^j |I_\ell|.
```

For $`j=1`$ the empty product gives the expected number of points in the period. The cancellation is for differences after averaging the anchor. The spatial density before that averaging can be zero on whole products of cells.

## An explicit infinite sequence

Group successive even and odd cells into blocks of length two. For each positive integer $`b`$ take the alphabet

```math
 \mathcal A_b=\{1,2,3\}\times\{0,\ldots,b-1\}^4.
```

A letter $`(c,u_1,u_2,u_3,u_4)`$ supplies a point in the even cell at offset $`(u_1+1/5)/b`$ from its left endpoint. If $`c=3`$ it also supplies three points in the odd cell at offsets $`(u_i+i/5)/b`$ for $`i=2,3,4`$ from the left endpoint of that cell. The fractional shifts keep all points distinct and strictly inside their cells.

List every word of length $`b`$ over this alphabet once, in lexicographic order, and concatenate the list. Its length in blocks is $`P_b=b(3b^4)^b`$. Stage $`b`$ consists of $`P_{b+1}`$ copies of this list. Concatenate stages starting with $`b=1`$, assigning letters to successive blocks starting at zero. Sort the points within each block and read from left to right.

Every even cell contains a point, so successive points are at distance strictly below three. For each $`b\ge2`$ a word starts with two letters having $`c=1`$, with $`u_1=0`$ and $`u_1=b-1`$ respectively. Their gap is $`3-1/b`$. This gives the asserted limsup.

## All prefixes, with all interval tests

Fix a test and include the one-point count as a possible test. Count tuples by the block of their first point, initially allowing the other points anywhere in the infinite sequence. The contribution from one block is bounded in terms of the test alone, and depends only on the letters within some fixed number $`D`$ of blocks of it. Both facts follow from the bound of four points per block and boundedness of the intervals.

In a complete list at stage $`b\gt2D`$, at most $`2D/b`$ of the anchor blocks are within $`D`$ blocks of a word boundary. At each other position within the word, the average over the complete list is exactly the expectation with $`2D+1`$ independent uniform letters. Under uniform letters, the two counts have the reference law, and the four coordinates $`u_i`$ are independent discrete uniforms. Coupling by $`u_i=\lfloor bU_i\rfloor`$ for independent continuous uniforms $`U_i`$ on $`[0,1)`$ shows that the offsets converge to independent continuous uniforms in their respective unit cells. Under the limiting law no tested difference of distinct points lies on a prescribed endpoint with positive probability. Bounded convergence therefore gives the limiting list average

```math
 2\prod_{\ell=2}^j |I_\ell|.
```

The error from the boundary blocks tends to zero uniformly in the neighboring words. This argument works for any fixed choice of open, closed or half-open intervals, including singleton tests.

For a prefix ending in stage $`b\ge2`$, the incomplete list has length at most $`P_b`$ and the preceding stage alone has length $`P_{b-1}P_b`$. Thus the incomplete part contributes a vanishing fraction. Complete lists have the asserted limiting average, and any fixed set of early stages has vanishing weight. This proves the same limit over arbitrary prefixes of blocks.

In particular the first $`m`$ blocks have $`2m+o(m)`$ points. For the first $`N`$ points the last occupied block has index $`N/2+o(N)`$, giving $`\gamma_N/N\to1`$. The partial final block and removal of tuples reaching past the prefix affect only a bounded number of anchor blocks and a bounded number of tuples per such block. Dividing the block average by the limiting two points per block proves the claimed $`T_j`$ limits. The sequence was fixed before choosing the intervals, so the same sequence works for all tests.

This answers the existence question with an achieved bound. The infimum of the possible limsup gaps at order three is a different optimization problem.
