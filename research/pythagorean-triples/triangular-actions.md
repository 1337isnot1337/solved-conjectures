# A uniform lower bound for Pythagorean triples in triangular actions

OpenAI Codex and Cinna Davis · 27 December 2026. Partial result for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## Result

Let the multiplicative group of positive rationals act by continuous automorphisms $`T_q`$ of a compact metrizable abelian group $`K`$ with Haar probability $`m`$. Write $`M=\widehat K`$ additively and $`U_q u=u\circ T_q`$. Assume $`M`$ is torsion-free. In $`V=M\otimes_{\mathbb Z}\mathbb Q`$ suppose there is a filtration by rational subspaces

```math
V=V_0\supseteq V_1\supseteq\cdots\supseteq V_d=0,\qquad
(U_q-q^2 I)V_j\subseteq V_{j+1}\quad(0\le j\lt d,\ q>0)
\tag{1}
```

for some $`d\ge1`$. The operators in (1) are extended by linearity. No dimension bound on the subspaces is required.

**Theorem.** For any measurable $`k`$-coloring of $`K`$ there is a constant $`c(k,d)>0`$ independent of the group, action and coloring such that

```math
\liminf_{(a,b)}\ \sum_{i=1}^k
  m(E_i\cap T_a^{-1}E_i\cap T_b^{-1}E_i)\ \ge\ c(k,d).
\tag{2}
```

Here $`E_i`$ are the color classes and $`(a,b)`$ ranges over positive rational pairs with $`a^2+b^2=1`$ leaving every finite set. Thus all but finitely many distinct Pythagorean shapes have monochromatic probability at least $`c(k,d)/2`$. For an integer triple $`(x,y,z)`$ use $`a=x/z,b=y/z`$ and apply $`T_z`$ to the sample point. The exceptional shapes may depend on the coloring.

The square dilation action on the dual of the additive group of $`\mathbb Q`$ satisfies (1) with $`d=1`$. Even there, an arbitrary positive-measure set need not work. The set of characters taking 1 into $`(1/5,2/5)`$ modulo 1 has no such triples since the sum of two members of the interval is never in it modulo 1. This is the obstruction discussed in https://arxiv.org/pdf/2508.09778v3#page=2 .

For an example with $`d=2`$ take $`M=\mathbb Q^2`$ and

```math
U_q(u,v)=q^2(u,v+v_2(q)u),
```

where $`v_2`$ is the exponent of 2. This is not covered by the separating maps in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/algebraic-recurrence.md . An additive map into $`\mathbb C`$ is rational-linear, and any such map transforming by a scalar must kill $`(0,1)`$, as is seen from $`U_2`$. A divisible group has no nonzero finite image.

## A Ramsey lemma for Haar measure on a subgroup

Let $`S\le K^3`$ be a closed subgroup. Suppose every $`t\in K`$ admits two chains

```math
x_0=y_0=0,\qquad x_d=y_d=t,\qquad
(x_i,x_{i-1},x_i),\ (y_{i-1},y_i,y_i)\in S
\quad(1\le i\le d).
\tag{3}
```

**Lemma.** For any measurable partition into $`k`$ colors, the Haar probability $`m_S`$ on $`S`$ assigns at least $`c(k,d)`$ to the union of the cubes $`E_i^3`$.

Put $`h=d+1`$. Let $`D`$ be the compact group of all pairs of chains (3) of length $`h`$, with the common endpoint allowed to vary. A shorter chain can always be padded by a zero at its beginning. For $`z\in D`$ form a list of $`2h`$ triples of coordinates of $`z`$, in the following order.

```math
(x_1,0,x_1),\ (x_2,x_1,x_2),\ \ldots,\ (x_h,x_{h-1},x_h),
\quad
(y_{h-1},y_h,y_h),\ (y_{h-2},y_{h-1},y_{h-1}),\ \ldots,\ (0,y_1,y_1).
\tag{4}
```

Denote these maps from $`D`$ to $`S`$ by $`B_1,\ldots,B_{2h}`$. We claim

```math
B_1(D)+\cdots+B_{2h}(D)=S .
\tag{5}
```

In fact $`B_h(D)`$ contains every $`(r,u,r)\in S`$. Extend a chain of length $`d`$ ending at $`u`$ by $`r`$, and pad a chain ending at $`r`$ for the other side. Likewise $`B_{h+1}(D)`$ contains every $`(v,t,t)\in S`$. To express an arbitrary $`(a,b,c)\in S`$ as a sum of these two types, choose a triple $`(r,u,r)\in S`$ with $`r-u=c-b`$. Such differences exhaust $`K`$, since summing all triples from the first chain of (3) gives the difference $`x_d-x_0`$ between coordinates one and two. Subtract the chosen triple from $`(a,b,c)`$ to get equal second and third coordinates. This proves (5).

Consider the shorter list of $`2h-1`$ coordinate maps $`L_j:D\to K`$ given by

```math
x_1,\ldots,x_{h-1},x_h=y_h,y_{h-1},\ldots,y_1.
\tag{6}
```

The three rows of (4), read one coordinate at a time, are exactly (6) with, respectively, a final zero, an initial zero, or a second copy of the middle entry.

By the finite Ramsey theorem take $`R`$ large enough that every $`k`$-coloring of the $`2h`$-subsets of $`\{1,\ldots,R\}`$ is constant on the $`2h`$-subsets of some $`(2h+1)`$-subset. Take independent Haar variables $`Z_1,\ldots,Z_{R-1}`$ in $`D`$. Label each $`2h`$-subset $`s_0\lt\cdots\lt s_{2h-1}`$ by the point

```math
\sum_{j=1}^{2h-1} L_j\left(\sum_{n=s_{j-1}}^{s_j-1} Z_n\right)
\tag{7}
```

and color it by that point's color. Each label is Haar on $`K`$ because the middle coordinate of (6) maps onto $`K`$ and distinct blocks are independent.

For a fixed $`(2h+1)`$-subset $`t_0\lt\cdots\lt t_{2h}`$ take the labels obtained by deleting $`t_{2h},t_0,t_h`$ respectively. Their ordered triple equals

```math
\sum_{j=1}^{2h} B_j\left(\sum_{n=t_{j-1}}^{t_j-1} Z_n\right).
\tag{8}
```

Indeed deleting the middle point joins the two middle blocks. Each block sum is Haar on $`D`$ and the block sums are independent. The homomorphism in (8) from $`D^{2h}`$ onto $`S`$ therefore gives exactly $`m_S`$ by (5). For each sample at least one of these triples must be monochromatic. The union bound proves the lemma with

```math
c(k,d)=\binom R{2h+1}^{-1}.
```

## Limits along distinct shapes

Take any sequence of distinct pairs from (2). Pass to a subsequence along which for every $`(u,v,w)\in M^3`$ the truth value of

```math
U_a u+U_b v+w=0
\tag{9}
```

is eventually constant. This is possible because $`M`$ is countable. Let $`L\le M^3`$ be the subgroup of eventually true relations. For a Haar point $`z\in K`$ the law of $`(T_a z,T_b z,z)`$ converges weakly on the subsequence to Haar measure on $`S=L^\perp`$. Indeed its Fourier coefficients are the indicators of (9), so this follows from Pontryagin duality and density of finite character sums. All three marginals remain Haar.

View $`M`$ as a subgroup of $`V`$ by torsion-freeness. For $`(u,v,w)\in L`$, projection of (9) to $`V_0/V_1`$ gives

```math
a^2\overline u+(1-a^2)\overline v+\overline w=0 .
```

There are infinitely many distinct values of $`a^2`$, so $`\overline u=\overline v=-\overline w`$. If any one of the three entries belongs to $`V_1`$, all three do. Iterating on the successive quotients gives, for $`0\le j\lt d`$,

```math
\begin{aligned}
v\in V_j &\ \Longrightarrow\ u+w\in V_{j+1},
\\ u\in V_j &\ \Longrightarrow\ v+w\in V_{j+1}.
\end{aligned}
\tag{10}
```

To see that (10) implies (3), put $`H_0=\{0\}`$ and

```math
H_{j+1}=\{x\in K:\text{some }t\in H_j\text{ has }(x,t,x)\in S\}.
```

These are compact subgroups. Their annihilators $`D_j=H_j^\perp\le M`$ satisfy

```math
D_{j+1}=\{u+w:(u,v,w)\in L,\ v\in D_j\}.
\tag{11}
```

Indeed the admissible pairs $`(x,t)`$ annihilate the sum of the two subgroups $`\{(u+w,v):(u,v,w)\in L\}`$ and $`\{0\}\times D_j`$ of $`M^2`$. That sum is closed because $`M`$ is discrete. By double annihilation, a character $`s`$ kills the first projection of the pairs exactly when $`(s,0)`$ belongs to the sum. This is (11).

Starting with $`D_0=M`$, (10) gives $`D_j\subseteq V_j`$, hence $`D_d=0`$ and $`H_d=K`$. This produces the first chain. Interchanging the first two coordinates of the construction and using the second implication of (10) gives the other. The lemma applies.

Finally approximate each $`1_{E_i}`$ in $`L^1(m)`$ by continuous functions with values in $`[0,1]`$. The error in a cube probability is at most three times the approximation error, uniformly for all our laws, by their common marginals. Thus along the chosen subsequence the monochromatic probability converges to the one for $`m_S`$, which is at least $`c(k,d)`$. A sequence violating the lower limit in (2) would have a subsequence contradicting this conclusion. This proves the theorem.
