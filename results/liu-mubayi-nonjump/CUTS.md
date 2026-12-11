# A non-jump below 4/9 for 3-graphs

[Interval proof](PROOF.md) · [Tree lemma](TREE.md) · [Sources and verification](REVIEW.md) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

**Theorem.** There exists a non-jump for simple 3-uniform hypergraphs strictly between $`5/12`$ and $`3/7`$. In fact there are infinitely many distinct such numbers.

Since $`3/7\lt4/9`$, this disproves the lower assertion of [Liu and Mubayi, Conjecture 1.2, p. 3](https://arxiv.org/pdf/2605.13567#page=3). It leaves the question at $`2/9`$ unresolved.

## 1. The idea

A vertex on one side of our 3-graph contributes all triples through it and a pair crossing a certain cut of the other side. The contribution is largest when that cut is balanced. Several well-balanced cuts make the mass of a particular set shrink by a factor close to two at each step. One extra edge in that set gives a strict gain, and we need that gain to tend to zero.

There are two obstacles. A maximizer might give negligible weights to the vertices imposing the cuts. Or the extra edge might be so profitable that the whole configuration moves far from balance. For the first problem we attach a rooted tree to a multipartite graph. For the second, we put the extra edge far down a fixed chain of nested edges. The chain length is fixed **before** the number of cuts tends to infinity.

### Normalization

For a simple 3-graph $`H`$ let $`P_H(x)=\sum_{ijk\in H}x_ix_jx_k`$, summing once per unordered edge. Write $`\lambda(H)`$ for its supremum over nonnegative finitely supported weights of total one, even when $`H`$ is countable. At mass $`b`$ the corresponding bound is $`b^3\lambda(H)`$. The ordinary density parameter is $`6\lambda(H)`$.

We use the [selector lemma](TREE.md), proved separately by elementary inequalities. It supplies a countable 3-graph $`S`$ with distinguished vertices $`v_1,v_2,\ldots`$ and

```math
11/6\le27\sigma\le351/190,\qquad \sigma=\lambda(S).
```

There is a constant $`c>0`$ such that at total weight one,

```math
\sigma-P_S\le cN^{-12}
\quad\Longrightarrow\quad
x_{v_j}\ge cN^{-4}\quad(1\le j\le N). \qquad (1)
```

## 2. A second part with a distinguished vertex

Start with a single vertex $`y`$, forming $`C_0`$. To get $`C_{h+1}`$ from $`C_h`$, retain all its edges and add two new vertices and every triple consisting of these two vertices and an old vertex. Equivalently, replace the innermost vertex $`y`$ by a single edge, using all three of its vertices as clones in the previous edges and designating one as the next $`y`$.

Write $`\ell_h=\lambda(C_h)`$. Then $`\ell_0=0`$ and

```math
\ell_{h+1}=\max_{0\le x\le1}
\left(\frac{x(1-x)^2}{4}+\ell_h x^3\right).
```

Indeed $`x`$ is the old mass and the two new vertices can split the rest equally. All $`\ell_h\le g=1/15`$, since $`15x(1-x)\le4(1+x+x^2)`$. Also $`\ell_{h+1}>\ell_h`$ by induction, since any maximizing $`x`$ giving a positive value is positive. The designated vertex can always be given positive weight at a maximum.

Let $`B_h`$ have a vertex $`z`$ with link the complete 16-partite graph on fifteen singleton parts and one part consisting of $`C_h`$. Include all edges of $`C_h`$ as well. We claim

```math
\frac{15}8\le27\beta_h\le\frac{563}{300}\lt\frac{47}{25},
\qquad \beta_h=\lambda(B_h),\qquad \beta_{h+1}>\beta_h . \qquad (2)
```

The lower bound is attained by the cone alone using apex mass $`1/3`$ and equal part masses. Without the last part the corresponding bound would be $`2(1-1/15)\lt15/8`$. Thus a maximum uses positive mass on $`C_h`$ and we can arrange that $`y`$ has positive weight. The strict increase follows from that of $`\ell_h`$.

For the upper bound write $`z`$ for the apex weight, $`s=1-z`$ and $`x`$ for the mass of $`C_h`$. By Cauchy–Schwarz,

```math
P_{B_h}\le z\left(\frac{s^2}{2}-\frac{(s-x)^2}{30}-\frac{x^2}2\right)+gx^3 .
```

If $`x\ge4z/3`$, we can drop the term in $`(s-x)^2`$ and maximize the remaining expression at an endpoint of $`[4z/3,s]`$, as its only possible interior turning point is a minimum. At $`x=s`$ the bound is at most $`g`$. At $`x=4z/3`$ it is at most $`zs^2/2-116z^3/405\lt11/162`$ by the tangent estimate in [Section 3 of the tree lemma](TREE.md#3-attaching-the-tree). If $`x\le4z/3`$, the bound is at most

```math
z\left(\frac{s^2}2-\frac{(s-x)^2}{30}-\frac{37x^2}{90}\right)
\le\frac{zs^2}{2}\left(1-\frac{1}{15+45/37}\right).
```

Since $`zs^2\le4/27`$, this proves (2).

## 3. The target values

For $`0\le a\le1`$ put $`b=1-a`$ and define

```math
F_h(a)=\sigma a^3+\beta_h b^3+ab^2/4,\qquad
M_h=\max_{0\le a\le1}F_h(a).
```

The derivative at zero is $`1/4-3\beta_h>0`$, while $`F_h(1)=\sigma\lt\beta_h=F_h(0)`$. Thus every maximum is interior and $`M_h>\beta_h`$. In particular the $`M_h`$ increase strictly.

For the upper bound use $`d=47/25`$. Then

```math
27F_h(a)\le d+ab\left(\frac{27}{4}b-3d\right)
\le d+\frac{(27/4-3d)^2}{27}=\frac{57769}{30000}.
```

In the second inequality, if the parenthesis is positive use $`b\le1`$ in the prefactor and maximize the resulting quadratic in $`a`$. It follows that

```math
5/12\lt 6M_h\le57769/135000\lt3/7 .
```

We will show that $`6M_h`$ is a non-jump for every sufficiently large $`h`$.

## 4. The graph for a given number of cuts

Use disjoint copies of $`S`$ and $`B_h`$. In $`B_h`$ split each vertex other than $`y`$ into a left and right clone. Replace $`y`$ by left vertices $`l_1,\ldots,l_{n+1}`$ and right groups $`R_1,\ldots,R_{n+1}`$. The first $`n`$ right groups have one vertex each and the last has three vertices. Lift every old edge to all choices of one clone per vertex. The old polynomial depends only on the collapsed weights.

Let $`L`$ be the whole left side of this split. Use $`L`$ and the following $`2n`$ sets as sides of cuts of the split graph.

```math
L_i'=(L\setminus\{l_i\})\cup R_i,\qquad
L_i''=(L\setminus\{l_i\})\cup\bigcup_{j>i}R_j
\qquad(1\le i\le n).
```

Assign $`L`$ to $`v_1`$ and $`L_i',L_i''`$ to $`v_{2i},v_{2i+1}`$, respectively. All other vertices of $`S`$ use $`L`$. Add all triples consisting of one vertex of $`S`$ and one pair crossing its cut. Finally add the triple on $`R_{n+1}`$. Call the resulting countable 3-graph $`G_{h,n}`$. These edge types are disjoint, and the last triple uses three clones of one old vertex, so all edges are simple and distinct.

Let $`a,b`$ denote the total weights on the two graphs. For a vertex $`v`$ of $`S`$ let $`w_v`$ be its weight and $`p_v`$ the mass on its specified side of the cut. Thus the entire cross contribution is

```math
\sum_{v\in S} w_v p_v(b-p_v)
=ab^2/4-\sum_{v\in S}w_v(p_v-b/2)^2 . \qquad (3)
```

Write $`r_i`$ for the mass on $`R_i`$, $`q_i=\sum_{j\ge i}r_j`$, and $`q=q_{n+1}`$.

### Strict gain

Take $`a,b`$ attaining $`M_h`$ and a maximizing weighting of $`B_h`$ at mass $`b`$ with positive weight $`Y`$ at $`y`$. Split every other weight equally across the two sides. Give $`l_{n+1}`$ and $`R_{n+1}`$ mass $`q=Y/2^{n+1}`$ each, dividing the latter equally. Working backwards, give each $`l_i`$ and $`R_i`$ mass $`q_{i+1}`$. This uses exactly $`Y`$ and balances all cuts. Approximate $`\sigma a^3`$ by finite weightings on $`S`$. The final edge contributes $`q^3/27>0`$ independently of the approximation. Thus $`\lambda(G_{h,n})> M_h`$ for every $`n`$.

## 5. Uniform control of every possible gain

Consider an arbitrary finite weighting of total one with value greater than $`M_h`$. The polynomial on the split second part **including** the last triple is at most $`\beta_{h+1} b^3`$. Indeed, replacing $`y`$ by an edge in $`B_h`$ gives $`B_{h+1}`$. Give its three new vertices the three weights in $`R_{n+1}`$, distributing the remaining clones of $`y`$ among them. This preserves the old contributions and can only increase the last product.

Write $`P_S`$ for the actual contribution on the first part at mass $`a`$. Put

```math
D=\sigma a^3-P_S+\sum_{v\in S}w_v(p_v-b/2)^2\ge0 .
```

The expression (3) and the old bound $`\beta_h b^3`$ plus the last product give the first of two estimates. The preceding comparison with $`B_{h+1}`$ gives the second.

```math
D\lt q^3/27,\qquad
D\lt \beta_{h+1}-\beta_h . \qquad (4)
```

Moreover $`a`$ is bounded below by a positive constant uniformly for all sufficiently large $`h`$. Otherwise, along a sequence with $`h\to\infty`$ and $`a\to0`$, we have $`M_h\lt F_{h+1}(a)\to\beta_\infty=\lim\beta_h`$. But $`F_h`$ converges uniformly to $`F_\infty`$, which still has positive derivative at zero, so $`\lim M_h>\beta_\infty`$.

For $`1\le k\le n`$, (1) with $`N=2k+1`$ on the first part normalized by $`a`$ now yields constants $`c_1,c_2>0`$, independent of $`h,n,k`$, such that

```math
D\le c_1 k^{-12}\quad\Longrightarrow\quad
w_{v_j}\ge c_2 k^{-4}\quad(1\le j\le2k+1).
```

Here we used $`\sigma-P_S/a^3\le D/a^3`$. Each of the first $`2k+1`$ cuts then has imbalance at most $`c_2^{-1/2}k^2\sqrt D`$. Subtracting the side masses of $`L_i'`$ and $`L_i''`$ gives

```math
\lvert r_i-q_{i+1}\rvert\le2c_2^{-1/2}k^2\sqrt D
\quad (1\le i\le k).
```

Since $`q_i=r_i+q_{i+1}`$ and $`q_1\le1`$, iteration gives a fixed constant $`C`$ with

```math
q\le q_{k+1}\le 2^{-k}+C k^2\sqrt D
\qquad\text{if } D\le c_1 k^{-12}. \qquad (5)
```

For $`D=0`$ take $`k=n`$. Otherwise put $`K=\lfloor \log_2(1/\sqrt D)\rfloor`$. For all sufficiently small positive $`D`$, we have $`K\ge1`$ and $`D\le c_1 K^{-12}`$. If $`K\lt n`$, use (5) with $`k=K`$ to get

```math
q\le(2+CK^2)\sqrt D=o(D^{1/3}),
```

contrary to $`q>3D^{1/3}`$ from (4). All smallness requirements hold simultaneously for **every** $`n`$ once $`h`$ is fixed sufficiently large, by the second bound in (4) and convergence of $`\beta_h`$. Thus $`K\ge n`$, so $`\sqrt D\le2^{-n}`$. Taking $`k=n`$ in (5) gives $`q\le(1+Cn^2)2^{-n}`$, also valid for $`D=0`$.

The value can exceed $`M_h`$ by at most $`q^3/27`$. We have proved, for each such fixed $`h`$,

```math
M_h\lt\lambda(G_{h,n})\le M_h+\frac{(1+Cn^2)^3}{27\cdot 8^n}.
```

## 6. Finite graphs and the jump quantifiers

Fix $`h`$ as above. Given a proposed jump size $`\delta>0`$ at $`6M_h`$, choose $`n`$ so large that $`6\lambda(G_{h,n})\lt 6M_h+\delta`$. By strict gain and finite support there is a finite induced subgraph $`H`$ with $`M_h\lt\lambda(H)\le\lambda(G_{h,n})`$.

Take blow-ups of $`H`$ with vertex-class proportions tending to a maximizing weighting. Their ordinary densities tend to $`6\lambda(H)>6M_h`$, so they exceed $`6M_h`$ by a fixed positive amount for all large sizes. Any $`m`$ vertices span at most $`m^3\lambda(H)`$ edges by using their class proportions as weights. Choose $`m`$ so large that $`m^3\lambda(H)/\binom m3\lt 6M_h+\delta`$. No such set reaches the proposed density. This rules out every positive jump size and proves the theorem. $`\square`$
