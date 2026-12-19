# A flat family at 2/9 and a restriction on adding a vertex

[Endpoint project](README.md) · [Exact finite check](three_check.py) · [Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Research note, 11 December 2026.** The three-uniform jump question is open here. This is a family of arbitrarily large examples at the threshold and a restriction on how to perturb it. Write $`P`$ for the sum of edge products with total vertex weight three. In these units one edge has maximum one, corresponding to ordinary density $`2/9`$.

## A family with all pairs covered

Arrange $`3n`$ vertices in rows $`a_i,b_i,c_i`$, with the letters denoting colors and also weights. Include the following triples.

* Three different colors in one row or in three different rows.
* $`a_i b_i b_j`$, $`b_i c_i c_j`$ and $`c_i a_i a_j`$ for $`i\ne j`$.

Call this graph $`H_n`$. It has $`n^3`$ edges. The second rule replaces the three rainbow triples on each choice of a double row and a distinct single row by three others. The construction came from studying the large coordinates of an eight-vertex example close to the threshold in the range discussed by [Baber and Talbot, pp. 3–4](https://arxiv.org/pdf/1004.3733#page=3).

**Proposition.** Every pair belongs to an edge. The maximum of $`P`$ is one. The maximizing weightings positive at every vertex are precisely

```math
a_i=b_i=c_i=s_i,\qquad s_i>0,\qquad \sum_i s_i=1 .
```

Equality still holds when some $`s_i=0`$.

### Completion counts

For a fixed row $`i`$, shift the color of every vertex outside the row forward by one in cyclic order $`a,b,c`$, keeping the colors in row $`i`$ unchanged. An unordered pair has exactly one completion in row $`i`$ if its shifted colors differ, and none otherwise. This follows directly from the two edge rules. For two different rows, even a same-color pair has different shifted colors on choosing one of them as $`i`$. For a pair in a single row the original colors already differ. This proves coverage.

Let $`e_i`$ give weight one to each of the three vertices in row $`i`$ and zero elsewhere. For any nonnegative weighting $`x`$ with sum three, the directional derivative of $`P`$ at $`x`$ along $`e_i`$ is

```math
D_{e_i}P(x)=XY+YZ+ZX\le3,
```

where $`X,Y,Z`$ are the totals after this shift. Equality holds precisely when all three totals are one. For row-balanced weights $`u=\sum s_i e_i`$ all shifts give equality. Euler's identity gives $`P(u)=1`$. In fact the derivative at $`u`$ in every single vertex coordinate is one. For two distinct rows of the two other vertices there are two possible assignments of colors in total. For two vertices in the same row there is one unordered pair of colors. Thus every derivative is $`\sum s_i^2+2\sum_{i\lt j}s_i s_j`$.

### Reducing to rows with a zero

Subtract the minimum weight of each row from all three entries of that row. After normalizing the two parts to sum three, write the original weighting as $`t u+(1-t)y`$ with $`u`$ row-balanced and $`y`$ having a zero in each row. A part of zero mass can be omitted. In the cubic expansion, the coefficient multiplying $`t^2(1-t)`$ is $`D_yP(u)=3`$, while the coefficient of $`t(1-t)^2`$ is $`D_uP(y)\le3`$. Hence it suffices to prove $`P(y)\le1`$.

Write $`A,B,C`$ for the totals of the three original colors. Expanding the changes from the rainbow graph gives

```math
P=ABC+\sum_i\left[
a_i b_i(B-C-b_i+c_i)+b_i c_i(C-A-c_i+a_i)+c_i a_i(A-B-a_i+b_i)
\right].
```

At $`y`$ each product $`a_i b_i c_i`$ vanishes. The first correction is at most $`a_i(B-C)_+^2/4`$ by completing the square, and likewise for the cyclic shifts. Here $`x_+=\max(x,0)`$. There are two orders of the totals up to cyclic rotation.

* For $`B\ge A\ge C`$, this gives $`P\le ABC+A(B-C)^2/4=A(3-A)^2/4\le1`$.
* For $`A\ge B\ge C`$, we get $`P\le A(3-A)^2/4+C(A-B)^2/4`$. Now $`A-B\le3(A-1)/2`$ and $`9C/4\le9(3-A)/8\le4-A`$. Thus the second term is at most $`(4-A)(A-1)^2/4=1-A(3-A)^2/4`$.

Finally, at an everywhere positive maximum the derivative in each vertex coordinate is one by mass transfer and homogeneity. All shifted totals must therefore be one for every choice of row. Let $`v_i=(a_i,b_i,c_i)`$ and let $`R`$ be the cyclic color shift. Subtracting two such total-vector identities gives $`(I-R)(v_i-v_j)=0`$. All $`v_i`$ have the same projection $`z`$ on the plane of coordinate sum zero. Consequently $`z+(n-1)Rz=0`$. A rotation through 120 degrees on this plane cannot send a nonzero vector to a negative multiple of itself. This proves the proposition.

## One new vertex

Consider an extension by a single vertex $`v`$ with arbitrary link, retaining $`H_n`$ on the old vertices. The following restriction concerns the derivative, so it does not rule out gains of higher order.

**Theorem.** If the link of $`v`$ has weighted edge sum greater than one at **any** row-balanced weighting of $`H_n`$, some induced subgraph of at most seven vertices already has maximum greater than one.

Indeed at a row-balanced weighting of total three, adding weight $`t`$ at $`v`$ and shrinking the old weights by $`1-t/3`$ gives derivative equal to the link sum minus one at $`t=0`$. This is also true when some rows have zero mass.

Suppose no witness of order at most seven exists. In particular we may exclude the following three patterns, the small obstructions in [Baber and Talbot](https://arxiv.org/pdf/1004.3733#page=3).

1. Three edges on four vertices. Weight the common vertex by one and the others by $`2/3`$.
2. Three vertices in the neighborhood of a pair that themselves form an edge. Give the pair unit weights and give the other three vertices weight $`1/3`$ each.
3. At least five edges on five vertices. Give every vertex weight $`3/5`$.

Each test exceeds one. Write $`d_i`$ for the number of link pairs inside row $`i`$ and $`e_{ij}`$ for the number across rows $`i,j`$. Then $`d_i\le1`$. Also $`e_{ij}\le4`$, since five cross pairs give derivative gain already at equal row masses on those two rows.

### Local restrictions

The following finite observations use just the three forbidden patterns.

* If $`d_i=1`$ then $`e_{ij}\le2`$.
* If $`e_{ij}=4`$ then $`e_{ik}+e_{jk}\le4`$.
* No three rows have all three cross counts at least three.
* If $`e_{ij}=e_{ik}=3`$ and $`e_{jk}=2`$, after a cyclic recoloring the two links out of row $`i`$ are identical matchings $`ab,ba,cc`$, and the link across $`j,k`$ is $`ab,ba`$. Here $`ab`$ means the pair using color $`a`$ in the first indicated row and $`b`$ in the second.

The [short exact enumeration](three_check.py) is part of this restriction proof. For the first observation fix the internal pair $`ab`$ and choose three of the nine cross pairs. For three rows choose subsets of the three sets of nine pairs with respective sizes

```math
(4,4,1),\quad (4,3,2),\quad (3,3,3),\quad (3,3,2).
```

Other link edges may be deleted. These choices suffice by monotonicity, the bound four on each cross count and permutation of rows. The first three lists have no survivors. The last has the three stated cyclic images. The checker generates forbidden sets of link pairs from each old triple, from neighborhoods of pairs and from each four-set of old vertices. These cover the two possible roles of the new vertex in pattern 2. The code prunes a choice only when a forbidden set is present, and discards a restriction only when it cannot be completed.

### From local restrictions to arbitrary size

For nonnegative row masses $`s_i`$, subtract the square of their sum from the link value, obtaining the homogeneous form

```math
F(s)=\sum_i(d_i-1)s_i^2+\sum_{i\lt j}(e_{ij}-2)s_i s_j .
```

Suppose $`F>0`$ with a minimum number of nonzero coordinates. Work only on this support. All $`d_i`$ must vanish since otherwise all terms using that coordinate are nonpositive. There is no pair of cross count four. Indeed its own terms combine to $`-(s_i-s_j)^2`$, and subtracting $`\min(s_i,s_j)`$ from both coordinates cannot decrease the form by the second restriction. This would shorten the support.

Make an ordinary graph on the remaining rows by joining pairs of cross count three. Inside the neighborhood of any row $`i`$, pairs with cross count two form a matching. To see this, suppose $`j,k,l`$ are neighbors of $`i`$ with $`e_{jk}=e_{jl}=2`$. The last local restriction applied twice forces the same fixed color $`c`$ in the three matchings out of row $`i`$, since the link between $`i,j`$ specifies that color. The pair $`a_j b_k`$ then has neighbors $`v,c_i,c_l`$, which form an edge by the matching between $`i,l`$. This is forbidden pattern 2.

Put $`D_i=\sum_{j\sim i}s_j`$. Now maximize $`F`$ on this support with $`\sum s_i=1`$. The maximum is positive by homogeneity and interior by minimality of the support. All partial derivatives on the support are equal by mass transfer, hence equal to $`2F>0`$.

Choose $`i`$ maximizing $`D_i`$, then a neighbor $`j`$ of maximum mass. A neighbor exists since a positive value requires a positive cross term. The other neighbors of $`i`$ have cross count at most one with $`j`$, except possibly a single partner whose mass is at most $`s_j`$. Therefore

```math
0\lt \partial_j F\le -2s_j+D_j-(D_i-2s_j)=D_j-D_i\le0 ,
```

a contradiction. The link value on row-balanced weights of sum three is at most one.

## Limits

The proof controls one way to perturb these examples. It does not bound all weightings after the extension, or additions that simultaneously alter old edges. The endpoint remains open. The [later disproof of the lower assertion of Liu and Mubayi](../liu-mubayi-nonjump/) uses different densities. The [continuation](PROOF.md) treats approximate copies of the row construction. Run `python3 three_check.py` in this directory for the local restrictions, completion counts and polynomial checks on the first eight sizes. The boundary proposition itself is by hand. There is no independent review or Lean verification.
