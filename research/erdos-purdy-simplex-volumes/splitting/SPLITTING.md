# Splitting equal-volume patterns along a subspace

Claude and Cinna Davis, 27 December 2026

The [equal-volume simplex question of Erdős and Purdy](https://github.com/1337isnot1337/solved-conjectures/issues/1373) has two versions, with and without a prescribed vertex. Each reduces to a bound $`P(t)\le1`$ for a polynomial whose monomials are products of ellipses. We cut every product along one affine subspace and get two smaller problems of the same kind. This has three consequences.

* The version without a prescribed vertex exceeds the conjectured value by at most a factor $`er`$ at order $`r`$, once the version with a prescribed vertex is sharp one order lower (Corollary 2).
* With a prescribed vertex, a bound $`e^{o(r)}`$ at order $`r`$ would already give the sharp bound at every order (Theorem 4).
* With a prescribed vertex, in a violation of least order every proper subspace carries strictly less than its share of the weight (Corollary 3).

We also prove a determinant inequality for arbitrary sets of planes, and note that in a violation the dependencies between factors must form a directed cycle. The conjecture for simplex dimensions $`k\ge12`$ remains open here.

## 1. The three weighted problems

Let $`H=\mathbb R^{2r}`$ with $`r\ge1`$. A **system** of order $`r`$ has finitely many labels, each with a center $`c_i\in H`$ and a real $`2r\times2`$ matrix $`A_i`$ of rank two, and a finite set of $`r`$-element sets of labels called edges. Put $`U_i=\mathop{\mathrm{im}}A_i`$ and $`D_i=A_iA_i^T`$. Two labels may have the same data. For every edge $`E`$ we require that $`H=\bigoplus_{i\in E}U_i`$ and that there are positive numbers $`b_i=b_i(E)`$ and an order $`\prec`$ on $`E`$ with

```math
\sum_{i\in E}b_iD_i=I+\sum_{i\in E}b_i(c_i-m)(c_i-m)^T+a\,mm^T,\qquad c_j-m\in\sum_{i\prec j}U_i .
\tag{1}
```

Here $`a\ge0`$ is one number for the whole system, and $`m=m(E)`$ depends on the problem.

* **Free.** $`a=0`$ and $`m`$ is the mean of the $`c_i`$, $`i\in E`$, with weights $`b_i`$.
* **Height $`h>0`$.** $`a=h^{-2}`$ and $`m`$ is the mean of the $`c_i`$ with weights $`b_i`$ and of the origin with weight $`a`$.
* **Pinned.** $`a=0`$ and $`m=0`$ on every edge.

These are the [ellipse equations](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/EIGHT.md#1-two-weighted-problems) for simplices without a prescribed vertex, for the auxiliary problem of positive height, and for simplices with a prescribed vertex at the origin. We may move the origin to another point $`q`$ in the last two problems by writing $`c_i-q`$ and $`m-q`$ for $`c_i`$ and $`m`$. The free problem does not depend on the origin.

For weights $`t_i\ge0`$ put $`P(t)=\sum_E\prod_{i\in E}t_i`$. Let $`f_r`$, $`h_r`$ and $`p_r`$ be the suprema of $`P(t)`$ over systems of order $`r`$ and weights of total $`r`$, in the free problem, over all positive heights, and in the pinned problem. Orthogonal unit circles about the origin show that all three are at least one. They are finite since $`P(t)\le(\sum t_i)^r/r!\le e^r`$. By homogeneity $`P(t)\le f_r(w/r)^r`$ at total weight $`w`$, and similarly for $`h_r`$ and $`p_r`$.

By the [finite reduction](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/SHARP.md#2-the-finite-problem), for fixed $`k`$ the maximum number of $`k`$-simplices of a given volume on $`n`$ points is at most

```math
g_{2k+2}^{(k)}(n)\le(f_{k+1}+o(1))\left(\frac n{k+1}\right)^{k+1},\qquad
G_{2k}^{(k)}(n)\le(p_k+o(1))\left(\frac nk\right)^k,
\tag{2}
```

where $`G`$ counts simplices with a prescribed extra vertex. The two sharp conjectures follow from $`f_{k+1}=1`$ and $`p_k=1`$.

## 2. The splitting theorem

A label **lies in** an affine subspace $`\mathcal A`$ with direction space $`S`$ if $`c_i\in\mathcal A`$ and $`U_i\subseteq S`$. By directness at most $`\frac12\dim S`$ labels of an edge lie in $`\mathcal A`$.

**Theorem 1.** Let $`0\lt\rho\lt r`$ and let $`\mathcal A`$ be an affine subspace of dimension $`2\rho`$ with direction space $`S`$. In a system of order $`r`$ let $`\mathcal E`$ be the set of edges with exactly $`\rho`$ labels in $`\mathcal A`$ and with $`m(E)\in\mathcal A`$. For any weights let $`w`$ be the total weight of the labels in $`\mathcal A`$ and $`w'`$ the total weight of the labels with $`U_i\cap S=0`$. Then

```math
\sum_{E\in\mathcal E}\prod_{i\in E}t_i\le
\theta_\rho\,p_{r-\rho}\left(\frac w\rho\right)^\rho\left(\frac{w'}{r-\rho}\right)^{r-\rho},
```

where $`\theta_\rho=p_\rho`$ in the pinned problem and $`\theta_\rho=h_\rho`$ in the other two.

*Proof.* Let $`E\in\mathcal E`$, let $`G`$ be the set of its labels in $`\mathcal A`$ and $`Q=E\setminus G`$. By directness and dimension $`S=\bigoplus_{i\in G}U_i`$, so $`U_j\cap S=0`$ for $`j\in Q`$.

**The labels outside $`\mathcal A`$.** Let $`\Pi`$ be the orthogonal projection onto $`S^\perp`$ and $`a_0`$ the constant value of $`\Pi`$ on $`\mathcal A`$. Then $`\Pi m=a_0`$ and $`\Pi c_i=a_0`$, $`\Pi U_i=0`$ for $`i\in G`$. Hence (1) gives on $`S^\perp`$

```math
\sum_{j\in Q}b_j\Pi D_j\Pi=B_0+\sum_{j\in Q}b_j(\Pi c_j-a_0)(\Pi c_j-a_0)^T,\qquad
\Pi c_j-a_0\in\sum_{i\in Q,\ i\prec j}\Pi U_i,
\tag{3}
```

with $`B_0=I+a\,a_0a_0^T`$, which is positive definite and the same for all edges in $`\mathcal E`$. The spaces $`\Pi U_j`$, $`j\in Q`$, sum directly to $`S^\perp`$. So the sets $`Q`$ are edges of a pinned system of order $`r-\rho`$ with data $`B_0^{-1/2}(\Pi c_j-a_0)`$ and $`B_0^{-1/2}\Pi A_j`$, whose labels all have $`U_j\cap S=0`$. The sum of $`\prod_{j\in Q}t_j`$ over the different sets $`Q`$ is at most $`p_{r-\rho}(w'/(r-\rho))^{r-\rho}`$.

**The coefficients outside $`\mathcal A`$.** Two edges in $`\mathcal E`$ with the same $`Q`$ have the same $`b_j`$ for $`j\in Q`$. To see this write $`\Pi c_j-a_0=\sum_{i\in Q}\Pi A_i\gamma_{ij}`$. The vectors $`\gamma_{ij}\in\mathbb R^2`$ depend only on $`Q`$, and in some order of $`Q`$ they vanish unless $`i`$ precedes $`j`$. The two edges may come with different orders. Take that of either one. Let $`\delta_j`$ be the difference of the two coefficients. Subtract the two equations (3) and evaluate at $`x\in S^\perp`$. With $`y_j=(\Pi A_j)^Tx`$ we get

```math
\sum_{j\in Q}\delta_j\Big(|y_j|^2-\Big(\sum_{i\in Q}\gamma_{ij}\cdot y_i\Big)^2\Big)=0 .
```

The vectors $`(y_j)_{j\in Q}`$ take all values in $`(\mathbb R^2)^Q`$. The last $`y_j`$ occurs only in $`\delta_j|y_j|^2`$, so its $`\delta_j`$ is zero. Repeat with the preceding labels.

**The labels in $`\mathcal A`$.** Fix $`Q`$ and consider the edges $`E\in\mathcal E`$ for which $`Q`$ is the set of labels not in $`\mathcal A`$. Suppose first that the problem is free or has positive height. Put

```math
\beta=a+\sum_{j\in Q}b_j>0,\qquad q=\beta^{-1}\sum_{j\in Q}b_jc_j,\qquad
B_1=I+\sum_{j\in Q}b_j(c_j-q)(c_j-q)^T+a\,qq^T .
```

They depend only on $`Q`$. Since $`q`$ is the mean of the $`c_j`$ with weights $`b_j`$ and of the origin with weight $`a`$,

```math
I+\sum_{j\in Q}b_j(c_j-m)(c_j-m)^T+a\,mm^T=B_1+\beta(q-m)(q-m)^T .
```

Let $`K`$ be a linear map from $`H`$ onto $`\mathbb R^{2\rho}`$ with kernel $`\bigoplus_{j\in Q}U_j`$, chosen once for each $`Q`$. It is injective on $`S`$. Apply $`K`$ and $`K^T`$ to (1). With $`B=KB_1K^T`$,

```math
\sum_{i\in G}b_iKD_iK^T=B+\sum_{i\in G}b_iK(c_i-m)(c_i-m)^TK^T+\beta K(q-m)(q-m)^TK^T .
```

The mean $`m`$ is the mean of the $`c_i`$, $`i\in G`$, with weights $`b_i`$ and of $`q`$ with weight $`\beta`$. For $`i\in G`$ the vector $`c_i-m`$ lies in $`S`$, so its unique expansion in the planes of $`E`$ uses only labels of $`G`$, and these precede $`i`$. Thus the data $`B^{-1/2}K(c_i-q)`$ and $`B^{-1/2}KA_i`$ for the labels in $`\mathcal A`$ form a system of order $`\rho`$ and height $`\beta^{-1/2}`$ whose edges are the sets $`G`$ completing $`Q`$. So the sum of $`\prod_{i\in G}t_i`$ over these $`G`$ is at most $`h_\rho(w/\rho)^\rho`$.

In the pinned problem $`m=0\in\mathcal A`$. The same computation with $`B_1=I+\sum_{j\in Q}b_jc_jc_j^T`$, without the terms in $`\beta`$ and with $`q=0`$, gives a pinned system and the bound $`p_\rho(w/\rho)^\rho`$.

Multiply by $`\prod_{j\in Q}t_j`$ and sum over $`Q`$. $`\square`$

The case $`\rho=r-1`$, $`\mathcal A=c_i+U_i^\perp`$ contains the [deletion of a circle perpendicular to the rest of its product](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/links.md#the-link-at-a-sink). At the other end, $`\rho=1`$ removes the first factor in the order, and here nothing has to be assumed about its shape.

**Corollary 2.** For $`r\ge2`$,

```math
\max(f_r,h_r)\ \le\ p_{r-1}\Big(\frac r{r-1}\Big)^{r-1}r\ \lt\ e\,r\,p_{r-1}.
```

*Proof.* Every edge $`E`$ has a first label $`s`$, for which $`c_s=m(E)`$ by (1). Fix $`s`$ and consider the edges with first label $`s`$. Take $`\mathcal A=c_s+U_s`$ and $`\rho=1`$. The label $`s`$ lies in $`\mathcal A`$, no other label of the edge does, and $`m(E)=c_s\in\mathcal A`$. By the first part of the proof of Theorem 1 the sets $`E\setminus\{s\}`$ are edges of a pinned system of order $`r-1`$. It uses labels other than $`s`$, of total weight at most $`r`$. So these edges contribute at most $`t_sp_{r-1}(r/(r-1))^{r-1}`$. Sum over $`s`$. $`\square`$

The [halfspace bound](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/SHARP.md#1-result) already used that the first label fixes $`m(E)`$. It estimates both problems separately, with an extra factor $`2r`$ in the free one. Corollary 2 compares the two sharp constants directly.

## 3. The share of a subspace

**Corollary 3.** Suppose $`p_s=1`$ for all $`s\lt r`$ and that a pinned system of order $`r`$ has $`P(t)>1`$ at total weight $`r`$. Take $`t`$ maximizing $`P`$ for this system and discard labels of weight zero. Then for every linear subspace $`S`$ with $`0\lt\dim S\lt2r`$ the total weight of the labels lying in $`S`$ is strictly less than $`\frac12\dim S`$.

*Proof.* At the maximizer all $`\partial_jP(t)`$ are equal, and by Euler's identity their common value is $`P(t)`$. Choose an edge with probability $`P(t)^{-1}\prod_{j\in E}t_j`$. It contains $`j`$ with probability $`t_j\partial_jP(t)/P(t)=t_j`$. So the weight of the labels in $`S`$ is the expected number of labels of the edge in $`S`$, which is at most $`\frac12\dim S`$. If equality holds, then $`\dim S=2\rho`$ and every edge has exactly $`\rho`$ labels in $`S`$. Theorem 1 with $`\mathcal A=S`$ applies to all edges. The labels counted by $`w`$ and $`w'`$ are different, so $`w+w'\le r`$, and weighted arithmetic and geometric means give

```math
P(t)\le\left(\frac w\rho\right)^\rho\left(\frac{w'}{r-\rho}\right)^{r-\rho}\le\left(\frac{w+w'}r\right)^r\le1,
```

a contradiction. $`\square`$

## 4. Products

**Theorem 4.** For all $`r,s\ge1`$ we have $`p_{r+s}\ge p_rp_s`$. Hence $`L=\lim_{s\to\infty}p_s^{1/s}`$ exists, and $`p_r\le L^r`$ for every $`r`$. In particular, if $`p_s=e^{o(s)}`$, then $`p_r=1`$ and $`f_r\lt er`$ for every $`r\ge2`$.

*Proof.* Put two pinned systems in orthogonal spaces $`\mathbb R^{2r}`$ and $`\mathbb R^{2s}`$ and take all unions of an edge of the first and an edge of the second. The matrices in (1) are block diagonal because the centers stay in their own spaces and $`m=0`$. For the order put one edge after the other. This is a pinned system of order $`r+s`$. With the given weights on the two sets of labels the total weight is $`r+s`$, and the polynomial is the product of the two polynomials. This proves the inequality. As $`1\le p_s\le e^s`$, Fekete's lemma gives $`L=\sup_sp_s^{1/s}`$. If $`p_s=e^{o(s)}`$, then $`L=1`$, so all $`p_r=1`$, and Corollary 2 bounds $`f_r`$. $`\square`$

By (2), a subexponential bound for $`p_s`$ would thus imply, for every fixed $`k\ge2`$,

```math
G_{2k}^{(k)}(n)=(1+o(1))\left(\frac nk\right)^k,\qquad
g_{2k+2}^{(k)}(n)\le(e(k+1)+o(1))\left(\frac n{k+1}\right)^{k+1}.
```

The best [exponential bound now known](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/SHARP.md#1-result) is $`p_r\le e^{(1-\gamma)r}`$ with $`\gamma>4/5`$. The product construction needs a common value of $`m`$ on all edges. We do not know a version for the free problem.

## 5. A determinant inequality for all sets of planes

**Theorem 5.** Let $`A_1,\dots,A_N`$ be real $`2r\times2`$ matrices and $`t_i\ge0`$. For a set $`J`$ of $`r`$ indices let $`A_J`$ be the $`2r\times2r`$ matrix with blocks $`A_i`$, $`i\in J`$. Then

```math
\sum_{|J|=r}|\det A_J|\prod_{i\in J}t_i\ \le\ \det\Big(\sum_{i=1}^Nt_iA_iA_i^T\Big)^{1/2}.
```

If $`A_i^TA_i=I_2`$ for all $`i`$, the right side is at most $`(\sum t_i/r)^r`$.

*Proof.* We first show that for a positive semidefinite matrix $`Z`$ with $`N\times N`$ blocks of size two and numbers $`s_i\ge0`$,

```math
\det(\mathop{\mathrm{diag}}(s_iI_2)+Z)^{1/2}\ \ge\ \sum_{\kappa\subseteq\{1,\dots,N\}}\Big(\prod_{i\notin\kappa}s_i\Big)\det(Z_{\kappa\kappa})^{1/2},
\tag{4}
```

where $`\det Z_{\varnothing\varnothing}=1`$. By continuity we may assume $`Z`$ positive definite. Let $`M`$ be the matrix on the left and $`M'`$ the matrix obtained by removing the first block row and column. The Schur complement of $`M'`$ in $`M`$ is $`s_1I_2+\Sigma`$, where $`\Sigma`$ is the Schur complement for $`s_1=0`$ and is positive definite. If $`\Sigma`$ has eigenvalues $`\lambda,\mu`$, then $`(s_1+\lambda)(s_1+\mu)\ge(s_1+\sqrt{\lambda\mu})^2`$. Therefore

```math
(\det M)^{1/2}\ge s_1(\det M')^{1/2}+(\det M|_{s_1=0})^{1/2}.
```

Treat $`s_2,\dots,s_N`$ in the same way in both terms. For each index one either takes the factor $`s_i`$ and removes the block, or sets $`s_i=0`$ and keeps the block. This gives (4).

We may assume $`N\ge r`$. Let $`Z`$ have blocks $`\sqrt{t_it_j}A_i^TA_j`$ and take all $`s_i=s>0`$. The left side of (4) is $`s^{N-r}\det(sI+\sum t_iA_iA_i^T)^{1/2}`$. On the right keep only the terms with $`|\kappa|=r`$, which are $`s^{N-r}|\det A_\kappa|\prod_{i\in\kappa}t_i`$. Divide by $`s^{N-r}`$ and let $`s\to0`$. For the last claim, $`\sum t_iA_iA_i^T`$ has size $`2r`$ and trace $`2\sum t_i`$. $`\square`$

For an inner product $`g`$ on $`H`$ let $`\mathop{\mathrm{vol}}\nolimits_g(E)\in(0,1]`$ be the volume of the parallelotope spanned by $`g`$-orthonormal bases of the planes $`U_i`$, $`i\in E`$. It is one exactly when the planes are $`g`$-orthogonal. Theorem 5 in $`g`$-orthonormal coordinates gives, for a system of any of the three types, weights of total $`r`$ and every $`g`$,

```math
\sum_E\mathop{\mathrm{vol}}\nolimits_g(E)\prod_{i\in E}t_i\le1 .
\tag{5}
```

Let $`T_E`$ be the matrix in (1). Since the matrices $`\sqrt{b_i}A_i`$, $`i\in E`$, form a square matrix $`F`$ with $`FF^T=T_E`$, the planes of $`E`$ are orthogonal for the inner product with matrix $`T_E^{-1}`$. So (5) gives $`P(t)\le1`$ if $`T_E`$ is the same for all edges. In general it only uses the planes, and it does not see how the centers force different matrices $`T_E`$.

## 6. Cycles of dependencies

On an edge $`E`$ write $`c_j-m=\sum_{i\in E}A_i\gamma_{ij}`$. Say that $`j`$ **depends on** $`i`$ on $`E`$ if $`\gamma_{ij}\ne0`$, which requires $`i\prec j`$. A **sink** of $`E`$ is a label on which no other label of $`E`$ depends. The vectors $`\gamma_{ij}`$ are unique by directness, so these notions do not depend on the choice of an admissible order. If $`i`$ is a sink, then $`U_i`$ is perpendicular to the other planes of $`E`$ and to all $`c_j-m`$. Indeed $`A_i^TT_E^{-1}A_j=\delta_{ij}b_i^{-1}I_2`$ gives $`\gamma_{ij}=b_iA_i^TT_E^{-1}(c_j-m)`$. If these vanish for all $`j`$, then $`A_i^TT_E^{-1}(T_E-I)=0`$, since $`am=\sum_jb_j(c_j-m)`$ at positive height. Hence $`T_EA_i=A_i`$, and the claim follows. So this is the notion of a sink in the [link argument](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/links.md#sinks-and-blockers).

Let $`r\ge3`$. Suppose that at order $`r-1`$ the bound $`P\le1`$ holds for every height and in the pinned problem, and take a violation of order $`r`$ in any of the three problems at a maximizer with the fewest labels. The [weight calculation at a sink](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/links.md#the-weight-calculation) shows that the conditional probability that a label is a sink, given that it is present, is less than $`((r-2)/(r-1))^{r-1}\lt1/e`$. So for every label $`i`$ there is an edge on which some label depends on $`i`$. A finite directed graph in which every vertex has an outgoing arrow has a cycle. We conclude that **the arrows $`i\to j`$, drawn whenever $`j`$ depends on $`i`$ on some edge, contain a directed cycle**. In particular a violation cannot have one ordering of its labels that serves for all edges.

Each edge by itself has no cycle, so a cycle combines at least two edges. One cannot exclude cycles from the equations of two edges alone. In numerical experiments we found pinned systems of orders six and seven with two edges and two common labels $`i,j`$ such that $`j`$ depends on $`i`$ on one edge and $`i`$ depends on $`j`$ on the other. The [data](cycles.json) satisfy (1) up to rounding error, as a [short script](check_cycles.py) confirms. This is a floating-point observation, not a proof that exact solutions exist, and nothing above uses it.
