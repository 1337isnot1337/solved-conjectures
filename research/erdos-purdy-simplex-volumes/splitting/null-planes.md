# Deleting ellipses with variable coefficients

OpenAI Codex and Cinna Davis, 27 December 2026

This is a partial result for the [higher-dimensional question of Erdős and Purdy](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8125189328). It concerns the [three weighted problems](https://github.com/1337isnot1337/solved-conjectures/blob/24e25a3454dc3ef68c6fabb8790164a3bfff36fb/research/erdos-purdy-simplex-volumes/splitting/SPLITTING.md#1-the-three-weighted-problems). The sharp bound at all orders remains open.

In the pinned problem, **every link is a pinned system with the same coefficients on the surviving labels**. A link fixes some labels, keeps the edges containing them and removes the fixed labels from those edges. The previous [deletion lemma](https://github.com/1337isnot1337/solved-conjectures/blob/24e25a3454dc3ef68c6fabb8790164a3bfff36fb/research/erdos-purdy-simplex-volumes/splitting/RANKING.md#2-counted-labels-and-their-deletion) requires the removed coefficient to be fixed. We change the plane of projection so that the terms containing this coefficient cancel.

One consequence is an entropy estimate that charges a label the smaller of two costs, one for learning its coefficient and one for learning when it is absent. A second consequence concerns the free problem. Even when different completions have different mean points, a link needing $`m`$ new labels has a bound in terms of the pinned problem of order $`m-1`$, independent of the size of the prescribed set.

## 1. The pinned link

A label $`i`$ has a center $`c_i\in H=\mathbb R^{2r}`$ and a two-column matrix $`A_i`$ of rank two. Put $`U_i=\operatorname{im} A_i`$. Each edge $`E`$ has $`r`$ labels whose planes sum directly to $`H`$. It has an order $`\prec`$ and coefficients $`b_i=b_i(E)>0`$ satisfying

```math
\sum_{i\in E} b_i(A_iA_i^T-c_ic_i^T)=I_H,\qquad
c_j=\sum_{i\prec j}A_i\gamma_{ij}.
\tag{1}
```

The hypergraph is finite and simple. We drop unused labels.

**Theorem 1.** Fix any set $`S`$ of $`r-m`$ labels contained in an edge, with $`m\ge1`$. Its link satisfies (1) in dimension $`2m`$, with the inherited orders and the original $`b_j(E)`$ for $`j\in E\setminus S`$.

*Proof.* For each $`i\in S`$ choose any unit column $`w_i\in\mathbb R^2`$. Write

```math
L_i=A_i+c_i w_i^T,\quad
W=\sum_{i\in S}\operatorname{im}L_i,\quad
K:H\longrightarrow W^\perp
```

with $`K`$ the orthogonal projection onto the indicated target. On any edge containing $`S`$, replace $`A_i`$ by $`L_i`$ for $`i\in S`$ in the ordered basis of blocks. Each change adds combinations of earlier columns. The resulting matrix is still a basis and has the same determinant. Thus $`\dim W=2|S|`$, and the blocks $`KA_j`$, $`j\in E\setminus S`$, form a basis of $`W^\perp`$.

For $`i\in S`$ we have $`KA_i=-(Kc_i)w_i^T`$, whence

```math
K(A_iA_i^T-c_ic_i^T)K^T
=(Kc_i)(w_i^T w_i-1)(Kc_i)^T=0.
\tag{2}
```

Applying $`K`$ and $`K^T`$ to (1) leaves the identity on $`W^\perp`$ with the claimed coefficients. In the expression for $`Kc_j`$, substitute $`KA_i=-(Kc_i)w_i^T`$ at removed labels. These substitutions terminate because they move strictly earlier in the order. Thus the surviving centers have the required expansions. The projection is common to all completions. ∎

In particular, at a surviving $`i`$ all new coefficient vectors $`\gamma'_{ij}`$ belong to the span of the old $`\gamma_{ik}`$ on the same edge. In each substitution the term through a removed $`k`$ contributes a scalar multiple of an earlier coefficient vector. Hence deletion cannot turn a span of dimension at most one into a span of dimension two.

For a fixed common mean $`u`$ the same proof applies to the free problem by translating all centers by $`-u`$. At positive height with fixed mean, first translate and normalize the fixed right side $`I_H+a uu^T`$ to the identity, where $`a`$ is the inverse square of the height.

## 2. The entropy cost of missing labels

Use natural logarithms. Put $`h(x)=-x\log x`$ on $`[0,1]`$, with $`h(0)=0`$. Draw a random edge $`E`$ with law $`\pi`$, and put $`t_i=\Pr(i\in E)`$. Write $`\mathsf H`$ for Shannon entropy and set

```math
D(\pi)=\mathsf H(E)-\sum_i h(t_i).
```

**Theorem 2.** For any set of labels $`B`$ in a pinned system put $`S=E\cap B`$. Then

```math
D(\pi)\le
\mathsf H(S)-\sum_{i\in B}h(t_i)
+\sum_{i\notin B}t_i\,\mathsf H(b_i(E)\mid i\in E,S).
\tag{3}
```

In particular

```math
D(\pi)\le
\sum_i\min\big\{h(1-t_i),\ t_i\,\mathsf H(b_i(E)\mid i\in E)\big\}.
\tag{4}
```

Terms with $`t_i=0`$ count as zero.

*Proof.* Given $`S=s`$, the surviving edges form a subfamily of the link of $`s`$. Each has size $`r-|s|`$. Theorem 1 keeps the coefficients, so [Theorem 1 on the entropy of the coefficients](https://github.com/1337isnot1337/solved-conjectures/blob/24e25a3454dc3ef68c6fabb8790164a3bfff36fb/research/erdos-purdy-simplex-volumes/splitting/COEFFICIENTS.md) gives, for $`u_i(s)=\Pr(i\in E\mid S=s)`$,

```math
\mathsf H(E\mid S=s)
\le\sum_{i\notin B}
\big(h(u_i(s))+u_i(s)\mathsf H(b_i(E)\mid i\in E,S=s)\big).
```

If $`s`$ has size $`r`$ both sides vanish. Average and use concavity of $`h`$, followed by the chain rule, to get (3). We have $`\mathsf H(S)\le\sum_{i\in B}(h(t_i)+h(1-t_i))`$ by subadditivity. For $`i\notin B`$ drop the conditioning on $`S`$, which can only increase the conditional entropy. Take $`B`$ to consist of the labels at which the first term in (4) is smaller. ∎

For weights $`t_i\ge0`$ maximizing $`P(t)=\sum_E\prod_{i\in E}t_i`$ at $`\sum t_i=r`$ on a nonempty system, draw $`E`$ with probability $`\prod_{i\in E}t_i/P(t)`$. The marginals equal $`t_i`$ by equality of the partial derivatives on positive coordinates and homogeneity. Hence $`D(\pi)=\log P(t)`$. If only $`q`$ labels have variable coefficients then $`P(t)\le \exp(q/e)`$, since $`h\le 1/e`$. This bound has no dependence on the number of values of an individual coefficient.

There is also a sharp special case. Suppose there is a set $`B`$ such that, whenever $`i\notin B`$ is present, its coefficient is determined by $`E\cap B`$. Suppose the possible sets $`E\cap B`$ have the same size $`s`$ and their polynomial is at most one for nonnegative weights of total $`s`$. Then $`P\le1`$ at total weight $`r`$. Indeed the last sum in (3) vanishes. For $`s>0`$, apply the polynomial bound to the marginals $`t_i`$ on $`B`$. By the log-sum inequality $`\mathsf H(S)\le\sum_{i\in B} h(t_i)`$. This also holds for $`s=0`$. For example the polynomial condition holds if the sets are transversals of one partition into $`s`$ classes, by the arithmetic-geometric mean inequality on the class totals.

## 3. Links with different mean points

For the free and positive-height problems take $`a=0`$ and $`a>0`$, respectively, and write

```math
u=\frac{\sum_{i\in E}b_i c_i}{a+\sum_{i\in E} b_i}.
```

The equations in place of (1) are

```math
\sum_{i\in E} b_i A_i A_i^T
=I_H+a uu^T+\sum_{i\in E} b_i(c_i-u)(c_i-u)^T,\qquad
c_j-u=\sum_{i\prec j}A_i\gamma_{ij}.
\tag{5}
```

Let $`p_k`$ be the supremum of the pinned polynomial at order $`k`$ and total weight $`k`$.

**Theorem 3.** Fix $`S`$ as in Theorem 1 in either problem (5). Fix one witnessing order on each edge containing $`S`$. Group the completions by their **first surviving label** $`s`$, the first member of $`E\setminus S`$ in this order. For each $`s`$ the sets $`E\setminus S`$ in its group form a pinned system of order $`m`$ with the inherited orders and coefficients.

In particular, if $`m\ge2`$ and the nonnegative weights of labels outside $`S`$ have total $`m`$, then

```math
\sum_{E\supseteq S}\prod_{i\in E\setminus S}t_i
\le m\left(\frac{m}{m-1}\right)^{m-1}p_{m-1}.
\tag{6}
```

For $`m=1`$ the left side is at most one. The case $`S=\varnothing`$ recovers [Corollary 2 of the splitting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/24e25a3454dc3ef68c6fabb8790164a3bfff36fb/research/erdos-purdy-simplex-volumes/splitting/SPLITTING.md#2-the-splitting-theorem).

*Proof.* Work in $`H\oplus\mathbb R`$, extending the $`A_i`$ by a zero last row. Put $`C_i=(c_i,1)`$, $`p=(u,1)`$, $`J=\operatorname{diag}(I_H,a)`$ and $`d=a+\sum_{i\in E}b_i`$. Then

```math
\sum_{i\in E} b_i(A_i A_i^T-C_iC_i^T)+d pp^T=J,\qquad
C_j=p+\sum_{i\prec j}A_i\gamma_{ij}.
\tag{7}
```

Fix a group $`s`$. In the basis formed by $`p`$ followed by the ordered blocks $`A_i`$, replace $`A_i`$ by $`L_i=A_i+C_i w_i^T`$ for $`i\in S`$, again with unit columns $`w_i`$. This is triangular with diagonal one. We want to replace $`p`$ as well, by the fixed vector $`C_s`$. All predecessors of $`s`$ are in $`S`$, so $`C_s`$ is a combination of $`p`$ and the preceding $`L_i`$. We can arrange that its coefficient of $`p`$ is nonzero on every edge in the group.

Indeed that coefficient is the ratio of the determinant with $`C_s`$ replacing $`p`$ to the unchanged basis determinant. The numerator is affine separately in each $`w_i`$, since a term taking both columns of $`C_i w_i^T`$ vanishes. Setting all $`w_i=0`$ gives the original nonzero determinant by (7). Thus the numerator is nonzero somewhere on the product of unit circles, because the average over independent uniform unit columns equals its value at zero. It is a trigonometric polynomial there, so its nonvanishing set is open and dense. The finitely many edges admit a common choice. This argument includes the empty product.

Now project orthogonally by $`K`$ off the space spanned by $`C_s`$ and all the blocks $`L_i`$ for $`i\in S`$. This space has dimension $`1+2|S|`$ by the basis argument, and $`Kp=0`$ on all edges of the group. Moreover $`KJK^T`$ is positive definite on the $`2m`$-dimensional target. Even when $`a=0`$, the last coordinate axis has zero intersection with the target because $`C_s`$ has last coordinate one. Set $`R=(KJK^T)^{-1/2}K`$. We have $`RJR^T=I`$. The removed terms vanish as in (2), and $`Rp=0`$. Thus $`RA_j,RC_j`$ on the surviving labels satisfy (1), with the order condition obtained by the same substitutions as before.

Apply Theorem 1 to delete $`s`$ from its group. When $`m\ge2`$ the contribution of that group is at most $`t_s p_{m-1}((m-t_s)/(m-1))^{m-1}`$. Summing gives (6). ∎

## 4. Volume under the pinned projection

The foregoing statements concern weighted systems. It matters here that this formulation allows different volumes on different edges. For the original pinned system let $`A_E`$ be the concatenation of its blocks and set

```math
V_E^2=\det(A_E)^2\prod_{i\in E} b_i.
```

This is the squared parallelotope volume of the vectors $`c_i+A_i z_i`$, with any unit $`z_i\in\mathbb R^2`$. To check this, write $`F=[\sqrt{b_i}A_i]_{i\in E}`$ and let $`G`$ have columns $`F^{-1}\sqrt{b_i}c_i`$. Let $`Z`$ have column $`i`$ equal to $`z_i`$ in block $`i`$ and zero elsewhere. Then (1) gives $`F(I-GG^T)F^T=I`$. The Gram matrix of the columns of $`F(Z+G)`$ equals

```math
(Z+G)^T(I-GG^T)^{-1}(Z+G)
=(I+Z^TG)(I-G^TG)^{-1}(I+G^TZ).
```

The second equality follows by expansion using $`Z^TZ=I`$ and $`(I-GG^T)^{-1}=I+G(I-G^TG)^{-1}G^T`$. As $`Z^TG`$ is strictly upper triangular, the determinant is $`\det(I-G^TG)^{-1}=\det(F)^2`$. Dividing out $`\prod b_i`$ proves the formula.

With $`L_S`$ the concatenation of the removed blocks $`L_i`$ in Theorem 1, the squared parallelotope volume on the projected edge is

```math
\frac{V_E^2}{\det(L_S^TL_S)\prod_{i\in S} b_i(E)}.
```

Indeed the substitutions preserve the absolute determinant, and orthogonal projection divides it by the volume of the removed columns. The final factor in the denominator can depend on the completion. Accordingly Theorem 1 asserts preservation of the surviving coefficients, with no assumption of equal projected volumes.
