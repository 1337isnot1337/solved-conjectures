# A common change of coordinates for all completions

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. Structural partial result for [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373). Written proof, author check only. No Lean verification.

## The theorem

Use the [lifted or unpinned problem](links.md#the-class-used-for-the-induction) of order $`r\ge2`$. Fix a set $`C`$ of $`r-q`$ vertices, where $`1\le q\le r`$. Let $`\mathcal F`$ be any nonempty finite family of edges containing $`C`$. Call the $`q`$ vertices in $`E\setminus C`$ the private vertices of $`E`$. They may also occur in other edges.

There is one invertible linear map $`P`$, common to the whole family. Put

```math
 F_i=PA_i,\qquad V_i=P U_i,\qquad
 W=\sum_{i\in C}V_i,\qquad L=W^\perp .
```

Then $`\dim L=2q`$. On every edge $`E\in\mathcal F`$ we can choose a private vertex $`x`$ with the following properties.

* $`V_x\subset L`$, and $`V_x`$ is perpendicular to every other transformed direction plane of $`E`$.
* $`F_x^T F_x=b_x(E)^{-1}I_2`$. In particular, $`b_x(E)`$ is the same on all edges where we choose $`x`$.
* If $`q\ge2`$, we can choose a second private vertex $`y`$ with $`V_y`$ contained in a fixed $`(2q-2)`$-space $`L_x`$ depending only on the family and $`x`$. This space meets $`L`$ in dimension at least $`2q-3`$. In particular $`V_y`$ meets $`L`$ in at least a line.

There is no pair coverage assumption. Different edges can have different volumes and different coefficients on $`C`$. The statement for $`q=2`$ recovers the subspace assertion in the [two-factor theorem](pairs.md) by pulling back $`L`$ under $`P`$.

## A fixed background

For $`i\in C`$ take the coordinatewise minima

```math
 a_i=\min_{E\in\mathcal F} b_i(E) .
```

Use the coefficients in the [matrix identity](links.md#the-class-used-for-the-induction). With positive height $`h`$, include the origin as a fixed site of weight $`h^{-2}`$ in all means and scatters. Indeed the extra circle used to derive the identity occupies a new plane by itself, and all the centers are in the original space. The restriction of the identity to the new plane gives this weight. In the unpinned problem use just the moving sites. Call these two cases the free mean cases. At zero height take all means to be zero.

Take the background to be the common centers with weights $`a_i`$, together with the fixed site if present. Write $`B`$ for its mass and $`o`$ for its mean, using zero for an empty background. Define

```math
 T_0=I+\sum_{\rm background} a_i(c_i-o)(c_i-o)^T,
 \qquad P=T_0^{-1/2},\qquad z_i=P(c_i-o).
```

Fix $`E\in\mathcal F`$ and drop its argument from the coefficients. Write $`m`$ for its mean, $`u=P(m-o)`$ and $`\delta_j=b_j-a_j`$ on $`C`$, $`\delta_j=b_j`$ on $`E\setminus C`$. Call $`j`$ active if $`\delta_j>0`$. In the free mean cases

```math
 \sum_{j\in E}\delta_j(z_j-u)=Bu .
```

Expanding the background scatter around $`m`$ and applying $`P`$ on both sides gives

```math
 M=\sum_{j\in E}b_j F_j F_j^T
 = I+Buu^T+\sum_{j\in E}\delta_j(z_j-u)(z_j-u)^T .
```

At zero height $`u=0`$ and the same matrix formula holds. In particular $`M\succeq I`$. The [dual basis identity](centers.md#the-dual-basis) and [structure order](structure.md) give

```math
 F_i^T M^{-1} F_j =
 \begin{cases} b_i^{-1}I_2 & i=j,\\ 0 & i\ne j,\end{cases}
 \qquad
 F_i^T M^{-1}(z_j-u)=0\quad(j\le i).
```

Here the comparison of indices uses the order on $`E`$. Indeed $`c_j-m`$ lies in the span of earlier planes. At positive height simply project the augmented order to the original space, where the added plane projects to zero.

## The last two active vertices

For a vertex $`i`$ write

```math
 d_i=\mathop{\mathrm{rank}}\big(F_i^T(I-M^{-1})F_i\big).
```

This is the dimension of the span of the two-component vectors $`F_i^T M^{-1}(z_j-u)`$ for active $`j`$ after $`i`$. To see this, the two positive semidefinite matrices $`I-M^{-1}`$ and $`M^{-1}(M-I)M^{-1}`$ have the same kernel by diagonalizing $`M`$. Compressing by $`F_i`$ preserves equality of the kernels. Expand the second matrix using the scatter formula. The extra vector contributed by $`Buu^T`$ lies in the indicated span by the mean equation when $`B>0`$ and the mean is free. In the other cases that term vanishes.

Every **active common** vertex has $`d_i=2`$. In fact there is some edge attaining $`a_i`$ and its corresponding matrix is at least the identity. Applying the diagonal dual identity on that edge gives $`F_i^T F_i\succeq a_i^{-1}I_2`$. On the current edge,

```math
 F_i^T(I-M^{-1})F_i
 =F_i^T F_i-b_i^{-1}I_2
 \succeq (a_i^{-1}-b_i^{-1})I_2\succ0.
```

This comparison uses a possibly different minimizing edge for each common vertex.

The last active vertex $`x`$ has $`d_x=0`$. If $`q\ge2`$ the penultimate active vertex $`y`$ has $`d_y\le1`$. Thus both positions, whenever required, are private. Moreover $`M^{-1}F_x=F_x`$, which proves the first two assertions by the dual identity.

## Recovering the second space

Write $`D=M^{-1}F_y`$. Its columns are in $`L\cap V_x^\perp`$ by the dual identity. In the scatter expansion of $`MD`$, only $`x`$ and the term $`Buu^T`$ can contribute beyond $`D`$. In the free mean cases $`Bu^TD=b_x(z_x-u)^T D`$. Consequently

```math
 F_y=(I+\alpha_x z_x z_x^T)D,\qquad
 \alpha_x=
 \begin{cases}
 b_x & \text{at zero height},
 \\  B b_x/(B+b_x) & \text{for a free mean}.
 \end{cases}
```

This includes $`B=0`$ in the free mean formula. We may take

```math
 L_x=(I+\alpha_x z_x z_x^T)(L\cap V_x^\perp).
```

The transformation is invertible and fixes a subspace of codimension at most one in $`L\cap V_x^\perp`$. This proves the dimension claims. It also gives an intersection bound in the original coordinates because $`P`$ is invertible.

## A restriction on the first failure of a counting bound

Suppose now that the full pattern has pairwise trivially intersecting direction planes. Fix $`q`$ edges $`G_1,\ldots,G_q`$ of that pattern, allowing repetitions. Count ordered lists $`(v_1,\ldots,v_q)`$ with $`v_j\in G_j`$ that complete $`C`$ to an edge. Call a choice in a row viable if it occurs in such a list.

If there is any example with more than $`q!`$ lists, take one with the least $`q`$ in this pattern, varying both $`C`$ and the rows. Then $`q\ge3`$ by the [one- and two-factor bounds](pairs.md#two-different-distributions). Each row contains at least $`q+1`$ viable choices. Otherwise, conditioning on a choice in that row and adding it to $`C`$ gives at most $`q(q-1)!`$ lists.

Take $`\mathcal F`$ to be the edges arising from these lists and use the single background above. The following restrictions now hold simultaneously.

1. In each row the transformed planes of the viable choices project onto $`W`$ with combined rank at least two. Indeed these planes are in direct sum and $`L`$ has dimension $`2q`$.
2. For each possible last vertex $`x`$, any row contains at most $`q-1`$ possible penultimate vertices paired with that $`x`$, all in $`L_x`$. If $`X`$ counts viable choices in a row with plane in $`L`$, and $`Y`$ counts the others whose planes meet $`L`$ in a line, then $`2X+Y\le2q`$.
3. The projections onto $`W`$ of the transformed centers $`z_j`$ of vertices active on at least one member of $`\mathcal F`$ span at least two dimensions. To see this, for any private $`i`$ the columns of $`M^{-1}F_i`$ lie in $`L`$. Expand $`M M^{-1}F_i`$ by the scatter formula. In the free mean cases the mean equation cancels the terms with left factor $`u`$. At zero height $`u=0`$. In either case, writing $`\pi_W`$ for orthogonal projection,

```math
 \pi_W F_i=\sum_{\substack{j\text{ active}\\ j>i}}
 \delta_j(\pi_W z_j)(z_j-u)^T M^{-1}F_i .
```

The third restriction follows from the first. In particular a family with only one projected center direction cannot be a first failure.

The all-orders counting bound would suffice for the sharp asymptotic. At a minimum maximizing support use the [incidence distribution](links.md#the-weight-calculation) with marginals $`t_i=rp_i`$ and draw $`r`$ rows independently. With $`C`$ empty the expected list count is $`r!\sum_E\prod_{i\in E}t_i`$. A bound of $`r!`$ on every list count would prove the required inequality. The restrictions above leave open a first failure with several independent projected center directions. The [original problem](README.md#the-question) beyond the proved range remains open in this argument.
