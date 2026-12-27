# How many full factors a violation needs

Claude and Cinna Davis, 27 December 2026

We use the pinned systems of order $`r`$ of [Splitting equal-volume patterns along a subspace](SPLITTING.md#1-the-three-weighted-problems), which come from the [question of Erdős and Purdy on equal-volume simplices](https://github.com/1337isnot1337/solved-conjectures/issues/1373) with a prescribed vertex. The conjecture is $`P(t)=\sum_E\prod_{i\in E}t_i\le1`$ at total weight $`r`$. In [Ranking the factors of an equal-volume product](RANKING.md) we proved it when no label with a nonzero center is full. Here we allow $`\varphi`$ such labels on each edge and get a bound that does not depend on $`r`$. It follows that in large violations with nearly the largest possible $`P`$ a fixed positive proportion of the labels on almost every edge is full and has a nonzero center (Corollary 3). The conjecture remains open here.

## 1. Results

On an edge $`E`$ we have positive coefficients $`b_i=b_i(E)`$, an order $`\prec`$ and unique vectors $`\gamma_{ij}\in\mathbb R^2`$ with

```math
\sum_{i\in E}b_iA_iA_i^T=T_E,\qquad T_E=I+\sum_{j\in E}b_jc_jc_j^T,\qquad c_j=\sum_{i\prec j}A_i\gamma_{ij},
\tag{1}
```

and the planes $`U_i=\mathop{\mathrm{im}}A_i`$, $`i\in E`$, sum directly to $`\mathbb R^{2r}`$. A label $`i`$ is **full** on $`E`$ if the vectors $`\gamma_{ij}`$, $`j\in E`$, span $`\mathbb R^2`$, and **counted** otherwise. Put $`C=e/(e-1)=1.58\ldots`$.

**Theorem 1.** If every edge of a pinned system of order $`r`$ has at most $`\varphi`$ full labels with nonzero center, then $`P(t)\le e^{C\varphi}`$ for all weights of total $`r`$.

**Corollary 2.** If every edge of a system of order $`r\ge2`$ in the problem without a prescribed vertex has at most $`\varphi`$ full labels $`i`$ with $`c_i\ne m(E)`$, then $`P(t)\le r\,e^{1+C\varphi}`$ for all weights of total $`r`$.

Let $`p_s`$ be the supremum of $`P(t)`$ over pinned systems of order $`s`$ and weights of total $`s`$. The limit $`L=\lim p_s^{1/s}`$ exists and $`p_s\le L^s`$ for all $`s`$ by the [product theorem](SPLITTING.md#4-products). So the pinned conjecture fails at some order exactly if $`L\gt1`$.

**Corollary 3.** Suppose that $`L\gt1`$ and let $`0\lt\theta\lt C^{-1}\log L`$. Take pinned systems of orders $`s\to\infty`$ and weights of total $`s`$ with $`P(t)=L^{s-o(s)}`$, and draw an edge with probability $`\prod_{i\in E}t_i/P(t)`$. The probability that it has at most $`\theta s`$ full labels with nonzero center is at most $`e^{-(\log L-C\theta)s+o(s)}`$.

*Proof.* The edges with at most $`\theta s`$ such labels form a system for which Theorem 1 gives $`P\le e^{C\theta s}`$. Divide by $`P(t)`$. $`\square`$

In [Section 5](#5-the-sets-of-full-labels) we prove a second bound for all pinned systems. It implies $`P(t)\le1`$ whenever the set of full labels with nonzero center is the same for all edges.

The proof of Theorem 1 combines two estimates. The first is an entropy bound by the labels with nonzero center.

**Proposition 4.** Let $`\pi`$ be a probability law on the edges of a pinned system and let $`t_i`$ be the probability that the edge contains $`i`$. Then

```math
H(\pi)\le\sum_it_i\log\frac1{t_i}+\sum_{c_i\ne0}(1-t_i)\log\frac1{1-t_i}.
```

In particular $`P(t)\le e^\nu`$ at total weight $`r`$ if no edge has more than $`\nu`$ labels with nonzero center.

## 2. Labels with center zero

For an edge $`E`$ let $`Y(E)`$ be the set of labels $`i\in E`$ with $`c_i\ne0`$.

**Lemma 5.** If $`Y(E)=Y(F)=Y`$, then $`b_i(E)=b_i(F)`$ for all $`i\in Y`$, and $`T_E=T_F`$.

*Proof.* We show $`b_i(F)\ge b_i(E)`$ for $`i\in Y`$, starting with the last label of $`Y`$ in the order of $`E`$ and going back. Assume the inequality for all labels of $`Y`$ after $`i`$. The matrices $`\sqrt{b_j(E)}A_j`$, $`j\in E`$, form a square matrix $`S`$ with $`SS^T=T_E`$, so $`V=T_E^{-1}A_i`$ satisfies $`A_j^TV=\delta_{ij}b_i(E)^{-1}I_2`$. Therefore $`c_j^TV=b_i(E)^{-1}\gamma_{ij}^T`$, which vanishes unless $`i\prec j`$. Let

```math
T'=I+\sum_{j\in Y,\ i\prec j}b_j(E)c_jc_j^T .
```

Then $`T'V=T_EV=A_i`$. By assumption $`T_F\ge T'`$, and hence

```math
b_i(F)^{-1}I_2=A_i^TT_F^{-1}A_i\le A_i^TT'^{-1}A_i=A_i^TV=b_i(E)^{-1}I_2 .
```

This proves the inequality for $`i`$. Exchange $`E`$ and $`F`$. $`\square`$

*Proof of Proposition 4.* Draw $`E`$ from $`\pi`$. First fix a value $`Y`$ of $`Y(E)`$ and put $`k=r-|Y|`$. By Lemma 5 all these edges have the same matrix $`T=T_E`$. Use the inner product $`x^TT^{-1}y`$. The planes of an edge are orthogonal for it. So the planes of the $`k`$ labels in $`E\setminus Y`$ are orthogonal to each other and lie in the orthogonal complement $`W`$ of $`\bigoplus_{i\in Y}U_i`$, which has dimension $`2k`$ and depends only on $`Y`$. Let $`u_i`$ be the probability of $`i\in E`$ given $`Y`$. The labels $`i\notin Y`$ with $`u_i\gt0`$ have $`U_i\subseteq W`$, and their $`u_i`$ have sum $`k`$. The [determinant inequality](SPLITTING.md#5-a-determinant-inequality-for-all-sets-of-planes) in $`W`$, for orthonormal bases of these planes, shows that the products $`\prod_{i\in E\setminus Y}u_i`$ have sum at most one over the different sets $`E\setminus Y`$. By Gibbs' inequality the conditional entropy of $`E`$ given this $`Y`$ is at most $`\sum u_i\log(1/u_i)`$, where the sum is over the labels with $`c_i=0`$. Average over $`Y`$ and use the concavity of $`-u\log u`$. The result is

```math
H(E\mid Y(E))\le\sum_{c_i=0}t_i\log\frac1{t_i}.
```

The set $`Y(E)`$ is determined by the indicators of its possible members, so its entropy is at most the sum of their entropies,

```math
H(Y(E))\le\sum_{c_i\ne0}\Big(t_i\log\frac1{t_i}+(1-t_i)\log\frac1{1-t_i}\Big).
```

Add the two bounds. For the last claim let $`t`$ maximize $`P`$ at total weight $`r`$, assume $`P(t)\gt0`$ and take $`\pi(E)=\prod_{i\in E}t_i/P(t)`$. Its marginals are $`t_i`$ by Lagrange's condition and Euler's identity, and $`H(\pi)=\log P(t)+\sum_it_i\log(1/t_i)`$. So

```math
\log P(t)\le\sum_{c_i\ne0}(1-t_i)\log\frac1{1-t_i},
\tag{2}
```

and $`(1-t)\log(1/(1-t))\le t`$. The sum of the $`t_i`$ with $`c_i\ne0`$ is the expected size of $`Y(E)`$. $`\square`$

## 3. The share of edges on which a label is counted

Let $`t`$ be weights of total $`r\ge2`$ that maximize $`P`$ for a pinned system of order $`r`$, with $`P(t)\gt0`$ and with the fewest labels of positive weight among all maximizers. Discard the other labels and draw edges with probability $`\prod_{i\in E}t_i/P(t)`$. Then the edge contains $`i`$ with probability $`t_i`$. Every two labels lie on a common edge, since otherwise $`P`$ is affine when weight is moved between them and one of them could be discarded. In particular $`U_i\cap U_j=0`$ for $`i\ne j`$. Let $`x_i`$ be the conditional probability that $`i`$ is counted on $`E`$, given $`i\in E`$.

**Lemma 6.** Let $`x_i\gt0`$. Consider the edges on which $`i`$ is counted, and let $`\mathcal S'`$ be the pinned system of order $`r-1`$ that they form after $`i`$ is deleted as in [Lemma 5 of the ranking note](RANKING.md#2-counted-labels-and-their-deletion). If $`P\le M`$ holds for $`\mathcal S'`$ at total weight $`r-1`$, then

```math
x_iP(t)\le M\,e^{t_ix_i-1}.
```

*Proof.* Let $`v_i`$ be the unit vector chosen for $`i`$ in [Lemma 4 of the ranking note](RANKING.md#2-counted-labels-and-their-deletion) and $`e=A_iv_i\ne0`$. If $`i`$ is counted on $`E`$, then $`T_Ee=e`$, so $`e`$ is perpendicular to all $`c_j`$, $`j\in E`$, and it is perpendicular to $`U_j`$ for $`j\in E\setminus\{i\}`$. In particular $`c_i\perp e`$. Conversely, if $`i\in E`$ and $`T_Ee=e`$, then $`i`$ is counted on $`E`$, by the proof of the lemma just cited.

Call $`j`$ a blocker if $`U_j`$ or $`c_j`$ is not perpendicular to $`e`$. So $`i`$ is a blocker. Let $`N(E)`$ be the number of blockers on $`E`$. If $`i`$ is counted on $`E`$, then $`N(E)=1`$. We claim that $`N(E)\ge2`$ on all other edges.

Suppose that $`i\in E`$ and $`i`$ is the only blocker on $`E`$. Then all $`c_j`$, $`j\in E`$, are perpendicular to $`e`$. So $`T_Ee=e`$ and $`i`$ is counted.

Suppose that $`i\notin E`$. The planes of $`E`$ span the space, so there is a blocker $`j`$. If it is the only one, then $`c_j`$ is in the sum of the planes before $`j`$, which are perpendicular to $`e`$. So all centers on $`E`$ are perpendicular to $`e`$ and $`T_Ee=e`$. Then $`e=T_Ee=\sum_{l\in E}b_lA_lA_l^Te=b_jA_jA_j^Te`$ lies in $`U_j`$, which contradicts $`U_i\cap U_j=0`$.

Hence the expectation of $`N(E)`$ is at least $`2-t_ix_i`$, and the total weight $`w'`$ of the labels that are not blockers is at most $`r-2+t_ix_i`$. The edges of $`\mathcal S'`$ consist of such labels. The sum of $`\prod_{j\in E\setminus\{i\}}t_j`$ over the edges on which $`i`$ is counted is $`x_iP(t)`$. So

```math
x_iP(t)\le M\Big(\frac{w'}{r-1}\Big)^{r-1}\le M\Big(1-\frac{1-t_ix_i}{r-1}\Big)^{r-1}\le M\,e^{t_ix_i-1}.\qquad\square
```

**Lemma 7.** Let $`0\lt t\le1`$ and $`0\le x\le1`$. If $`x=0`$ or $`\log x\lt tx-1`$, then $`(1-t)\log\frac1{1-t}\le C\,t(1-x)`$, where the left side is zero for $`t=1`$.

*Proof.* We may take $`t\lt1`$. Put $`s=1-t`$ and $`u=1-x`$. The function $`g(s)=s\log(1/s)/(1-s)`$ is increasing on $`(0,1)`$, because its derivative is $`(\log(1/s)-1+s)/(1-s)^2\ge0`$, and it tends to one at $`s=1`$. We have to show $`g(s)\le Cu`$. Let $`u_0=1-1/e=1/C`$. If $`u\ge u_0`$, then $`g(s)\le1\le Cu`$. Let $`u\lt u_0`$, so that $`x\gt0`$. The hypothesis says $`-\log(1-u)\gt1-(1-s)(1-u)`$, that is

```math
s\lt S(u),\qquad S(u)=\frac{-\log(1-u)-u}{1-u}.
```

In particular $`u\gt0`$. The quotient $`S(u)/u^2=(\frac12+\frac u3+\frac{u^2}4+\cdots)/(1-u)`$ is increasing in $`u`$, and $`S(u_0)=1`$. So $`S(u)\le u^2/u_0^2=C^2u^2`$. Finally $`\log(1/s)\le s^{-1/2}-s^{1/2}`$ gives $`g(s)\le\sqrt s`$. Hence $`g(s)\le\sqrt{S(u)}\le Cu`$. $`\square`$

## 4. Proofs of Theorem 1 and Corollary 2

*Proof of Theorem 1.* Fix $`\varphi`$ and let $`\mathcal K`$ be the class of pinned systems with at most $`\varphi`$ full labels with nonzero center on every edge. It is closed under omitting edges. It is also closed under the deletion of a label $`i`$ from edges on which $`i`$ is counted. By [Lemma 5 of the ranking note](RANKING.md#2-counted-labels-and-their-deletion) a full label of the new edge was full, and a label whose new center is not zero had a nonzero center. Let $`S_r`$ be the supremum of $`P(t)`$ over systems of order $`r`$ in $`\mathcal K`$ and weights of total $`r`$. Then $`S_1=1`$. We show $`S_r\le\max(S_{r-1},e^{C\varphi})`$ for $`r\ge2`$, which proves the theorem.

Take a system of order $`r`$ in $`\mathcal K`$ and weights as in Section 3. If a label $`i`$ with $`c_i\ne0`$ has $`x_i\gt0`$ and $`\log x_i\ge t_ix_i-1`$, then Lemma 6 with $`M=S_{r-1}`$ gives $`P(t)\le S_{r-1}`$. Otherwise all labels with $`c_i\ne0`$ satisfy the hypothesis of Lemma 7. By (2)

```math
\log P(t)\le\sum_{c_i\ne0}(1-t_i)\log\frac1{1-t_i}\le C\sum_{c_i\ne0}t_i(1-x_i).
```

The last sum is the expected number of full labels with nonzero center on the random edge. It is at most $`\varphi`$. $`\square`$

*Proof of Corollary 2.* Every edge $`E`$ has a first label $`s`$, and $`c_s=m(E)`$. Fix $`s`$ and consider the edges for which this label is $`s`$. By the [proof of the splitting theorem](SPLITTING.md#2-the-splitting-theorem) with $`\mathcal A=c_s+U_s`$ the sets $`E\setminus\{s\}`$ are edges of a pinned system of order $`r-1`$, whose centers are linear images of the vectors $`c_j-c_s`$ and whose vectors $`\gamma_{ij}`$ are the old ones. So Theorem 1 applies to it with the same $`\varphi`$. These edges contribute at most $`t_se^{C\varphi}(r/(r-1))^{r-1}\le t_se^{1+C\varphi}`$ to $`P(t)`$. Sum over $`s`$. $`\square`$

## 5. The sets of full labels

For an edge $`E`$ of a pinned system let $`\Phi(E)`$ be the set of the labels $`i`$ with $`c_i\ne0`$ that are full on $`E`$.

**Theorem 8.** Let $`\pi`$ be a probability law on the edges of a pinned system and let $`t_i`$ be the probability that the edge contains $`i`$. Then

```math
H(\pi)\le\sum_it_i\log\frac1{t_i}+H(\Phi(E)).
```

In particular $`P(t)`$ is at most the number of different sets $`\Phi(E)`$ for all weights of total $`r`$, and $`P(t)\le1`$ if there is only one.

This contains the pinned case of [Theorem 1 of the ranking note](RANKING.md#1-results), where all sets $`\Phi(E)`$ are empty.

**Lemma 9.** Let $`\Phi`$ be a set of labels of a pinned system of order $`r`$. Suppose that every edge $`E`$ contains $`\Phi`$ and that every label $`i\in E\setminus\Phi`$ with $`c_i\ne0`$ is counted on $`E`$. Then $`P(t)\le(w/r)^r`$ for all weights of total $`w`$.

*Proof.* We use induction on $`r`$. The case $`r=1`$ is clear. Let $`r\ge2`$ and take $`w=r`$. Let $`t`$ maximize $`P`$, assume $`P(t)\gt0`$ and discard the labels of weight zero and the edges containing them. Draw a remaining edge with probability $`\prod_{i\in E}t_i/P(t)`$. It contains $`i`$ with probability $`t_i`$.

Suppose first that a label $`i\notin\Phi`$ with $`c_i\ne0`$ remains. It is counted on all remaining edges that contain it. Delete it from these edges. The new pinned system of order $`r-1`$ satisfies the hypothesis with the same $`\Phi`$, by the same argument as for the class $`\mathcal K`$ in Section 4. As in the [proof of Proposition 6 of the ranking note](RANKING.md#3-ranked-systems), the other labels on these edges have planes perpendicular to one nonzero vector, so their total weight is at most $`r-1`$, and induction gives $`P(t)=\partial_iP(t)\le1`$.

Suppose now that all remaining labels outside $`\Phi`$ have center zero. Then $`Y(E)`$ is the set of the labels in $`\Phi`$ with nonzero center, for every remaining edge $`E`$. By Lemma 5 all these edges have the same matrix $`T`$. Their planes are orthogonal for the inner product $`x^TT^{-1}y`$, and the [determinant inequality](SPLITTING.md#5-a-determinant-inequality-for-all-sets-of-planes) gives $`P(t)\le1`$. $`\square`$

*Proof of Theorem 8.* Fix a value $`\Phi`$ of $`\Phi(E)`$. The edges with this value satisfy the hypothesis of Lemma 9. Let $`u_i`$ be the probability of $`i\in E`$ given this value. The $`u_i`$ have sum $`r`$, so $`\sum_E\prod_{i\in E}u_i\le1`$ over these edges, and by Gibbs' inequality the conditional entropy of $`E`$ is at most $`\sum_iu_i\log(1/u_i)`$. Average over the values of $`\Phi(E)`$ and use the concavity of $`-u\log u`$. The result is $`H(E\mid\Phi(E))\le\sum_it_i\log(1/t_i)`$, and $`H(\pi)=H(\Phi(E))+H(E\mid\Phi(E))`$. For the last claim take a maximizer $`t`$ of $`P`$ at total weight $`r`$ and the law $`\pi(E)=\prod_{i\in E}t_i/P(t)`$. Then $`\log P(t)\le H(\Phi(E))`$. $`\square`$

## 6. What remains

By Corollary 3 it would be enough for the pinned conjecture at every order to find systems of orders $`s\to\infty`$ with $`P(t)=p_s^{1-o(1)}`$ for which an edge has $`o(s)`$ full labels with nonzero center on average. A label with nonzero center that is full on one edge can be counted on another one, and the [example at the end of the ranking note](RANKING.md#6-a-limit-of-the-method) suggests that no fixed ranking of the labels removes this difficulty.

The [script](check_full.py) tests Lemma 5, the count of blockers and Lemma 7 on examples. It does not replace the proofs.
