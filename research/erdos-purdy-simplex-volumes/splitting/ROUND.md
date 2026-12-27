# Round factors that are not sinks

Claude and Cinna Davis, 27 December 2026

We use the systems of order $`r`$ in the free, positive-height and pinned problems of [Splitting equal-volume patterns along a subspace](SPLITTING.md#1-the-three-weighted-problems), which come from the [equal-volume simplex question of Erdős and Purdy](https://github.com/1337isnot1337/solved-conjectures/issues/1373). The conjecture is $`P(t)=\sum_E\prod_{i\in E}t_i\le1`$ at total weight $`r`$. We prove it at every order for a class of systems and give a weighted form for all systems. A counterexample needs a circular factor on which two other centers depend in independent directions. The conjecture for simplex dimensions $`k\ge12`$ remains open here.

## 1. Statement

On an edge $`E`$ write $`c_j-m=\sum_{i\in E}A_i\gamma_{ij}`$ with $`\gamma_{ij}\in\mathbb R^2`$. As in [the splitting note](SPLITTING.md#6-cycles-of-dependencies), $`j`$ depends on $`i`$ if $`\gamma_{ij}\ne0`$, and a sink is a label on which no label of $`E`$ depends. The defining equation is $`T_E=\sum_{i\in E}b_iA_iA_i^T`$ with $`T_E=I+\sum_{j\in E}b_j(c_j-m)(c_j-m)^T+a\,mm^T`$.

**Theorem 1.** Suppose that on every edge $`E`$ and for every $`i\in E`$ the vectors $`\gamma_{ij}`$, $`j\in E`$, span at most a line. Then $`P(t)\le(w/r)^r`$ for all weights of total $`w`$, in all three problems and at every order $`r`$.

In particular this covers all systems in which at most one label of an edge depends on any given label. The hypothesis allows a center to depend on any number of planes. It is complementary to the case where every $`c_j-m`$ lies in a single plane $`U_i`$. There all planes of an edge are perpendicular, and the [determinant inequality](SPLITTING.md#5-a-determinant-inequality-for-all-sets-of-planes) gives the sharp bound.

Theorem 1 follows from a statement about all systems. Call a label **round** if $`A_i^TA_i`$ is a multiple of $`I_2`$, so that its ellipse is a circle.

**Lemma 2.** On every edge, $`A_i^TA_i-b_i^{-1}I_2`$ is positive semidefinite and its rank is the dimension of the span of the $`\gamma_{ij}`$, $`j\in E`$. So a sink is round with $`A_i^TA_i=b_i^{-1}I_2`$, and a round label that is not a sink has two dependents $`j,k`$ with independent $`\gamma_{ij},\gamma_{ik}`$.

*Proof.* The matrices $`\sqrt{b_i}A_i`$, $`i\in E`$, form a square matrix $`F`$ with $`FF^T=T_E`$, so $`A_i^TT_E^{-1}A_k=\delta_{ik}b_i^{-1}I_2`$. Hence $`A_i^TA_i-b_i^{-1}I_2=A_i^T(I-T_E^{-1})A_i`$, which is positive semidefinite as $`T_E\ge I`$. A vector $`v`$ is in its kernel exactly if $`T_EA_iv=A_iv`$, that is if $`A_iv`$ is perpendicular to all $`c_j-m`$. At positive height this includes $`m`$, because $`am=\sum_jb_j(c_j-m)`$. On the other hand $`\gamma_{ij}=b_iA_i^TT_E^{-1}(c_j-m)`$. If $`T_EA_iv=A_iv`$, then $`v\cdot\gamma_{ij}=b_i(A_iv)\cdot(c_j-m)=0`$ for all $`j`$. Conversely, if $`v\cdot\gamma_{ij}=0`$ for all $`j`$, then $`(A_iv)^TT_E^{-1}(T_E-I)=0`$ and $`T_EA_iv=A_iv`$. So the kernel is the orthogonal complement of the span of the $`\gamma_{ij}`$. $`\square`$

**Removing a sink.** Let $`s`$ be a round label of a system $`\mathcal S`$ of order $`r\ge2`$, and consider the edges $`E`$ on which $`s`$ is a sink. By Lemma 2 they have the same $`b_s`$. All planes of $`E\setminus\{s\}`$ and all $`c_j-m`$, $`j\in E`$, are perpendicular to $`U_s`$ by the [remarks on sinks](SPLITTING.md#6-cycles-of-dependencies). So the labels of $`E\setminus\{s\}`$ and $`m`$ lie in the affine subspace $`\mathcal A_s=c_s+U_s^\perp`$ of dimension $`2r-2`$, which does not depend on $`E`$. The part of the [proof of the splitting theorem](SPLITTING.md#2-the-splitting-theorem) on the labels in $`\mathcal A`$, with $`Q=\{s\}`$, shows that the sets $`E\setminus\{s\}`$ are the edges of a system of order $`r-1`$, pinned if $`\mathcal S`$ is pinned and of positive height otherwise. We call it $`\mathcal S/s`$. Its data arise from the old ones by an affine map that is injective on $`\mathcal A_s`$ and takes $`m`$ to the new mean point. Therefore the vectors $`\gamma_{ij}`$ of the remaining labels do not change. The matrices $`A_i^TA_i`$ do change, and an ellipse may become round.

For an edge $`E`$ of $`\mathcal S`$ let $`\rho_{\mathcal S}(E)`$ be the number of round labels in $`E`$. It is at least one, since the last label in the order is a sink. Define $`\eta_{\mathcal S}(E)\in(0,1]`$ by $`\eta_{\mathcal S}(E)=1`$ at order one and

```math
\eta_{\mathcal S}(E)=\frac1{\rho_{\mathcal S}(E)}\sum_{s\ \text{a sink of }E}\eta_{\mathcal S/s}(E\setminus\{s\})
\tag{1}
```

at order $`r\ge2`$. If at every stage of the removal all round labels are sinks, then $`\eta_{\mathcal S}(E)=1`$.

**Theorem 3.** For every system of order $`r`$ in any of the three problems and all weights of total $`w`$,

```math
\sum_E\eta_{\mathcal S}(E)\prod_{i\in E}t_i\le\left(\frac wr\right)^r .
```

Under the hypothesis of Theorem 1 the same hypothesis holds for every system that occurs in the removal, since the $`\gamma_{ij}`$ stay the same. By Lemma 2 all round labels are sinks at every stage. So $`\eta_{\mathcal S}=1`$ and Theorem 1 follows.

## 2. Proof of Theorem 3

Choose a uniformly random total order of the labels of $`\mathcal S`$. For every round label $`s`$ choose independently a random order for $`\mathcal S/s`$, and so on down to order one. Call the collection of all choices a rule $`R`$, and let $`R_s`$ be its part for $`\mathcal S/s`$. A rule selects a family $`\mathcal E_R`$ of edges of $`\mathcal S`$. At order one it selects all edges. At order $`r\ge2`$ it selects $`E`$ if the last round label $`s`$ of $`E`$ in the chosen order is a sink of $`E`$ and $`E\setminus\{s\}`$ is selected by $`R_s`$. By (1) and induction the probability that $`E`$ is selected is $`\eta_{\mathcal S}(E)`$. So it is enough to prove, for every fixed rule,

```math
P_R(t)=\sum_{E\in\mathcal E_R}\prod_{i\in E}t_i\le\left(\frac wr\right)^r .
\tag{2}
```

We use induction on $`r`$. At order one the edges are single labels and the claim is clear. Let $`r\ge2`$. By homogeneity take $`w=r`$ and let $`t`$ maximize $`P_R`$. We may assume $`P_R(t)>0`$. Discard the labels of weight zero, and the edges containing them. Every remaining label has $`\partial_iP_R(t)=P_R(t)`$ by Lagrange's condition and Euler's identity. Some edge remains and it contains a round label. Let $`s`$ be the last of all remaining round labels. Every remaining edge in $`\mathcal E_R`$ that contains $`s`$ has $`s`$ as its last round label. So $`s`$ is a sink on it, and $`E\setminus\{s\}`$ is selected by $`R_s`$. The induction hypothesis for $`\mathcal S/s`$ gives

```math
P_R(t)=\partial_sP_R(t)\le\left(\frac{w'}{r-1}\right)^{r-1},
```

where $`w'`$ is the total weight of the labels $`i`$ with $`c_i\in\mathcal A_s`$ and $`U_i\subseteq U_s^\perp`$. An edge contains at most $`r-1`$ of these because its planes are independent. Draw an edge of $`\mathcal E_R`$ with probability $`\prod_{i\in E}t_i/P_R(t)`$. It contains $`i`$ with probability $`t_i\partial_iP_R(t)/P_R(t)=t_i`$. So $`w'`$ is the expected number of these labels on the edge, and $`w'\le r-1`$. Hence $`P_R(t)\le1`$. $`\square`$

## 3. Consequences

**What a counterexample needs.** Let $`P(t)>1`$ at total weight $`r`$, at any order and in any of the three problems, and draw an edge with probability $`\prod_{i\in E}t_i/P(t)`$. By Theorem 3

```math
\mathbb E\,\eta_{\mathcal S}(E)\le\frac1{P(t)}.
```

So there are edges on which, after the removal of some sinks, a round label $`i`$ is not a sink. By Lemma 2 it has at least two dependents with independent coefficient vectors, and $`A_i^TA_i-b_i^{-1}I_2`$ is a positive multiple of the identity. This extends the [bound for the share of sinks](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/links.md#the-weight-calculation) in a violation of least order, which concerns the first removal only.

**Compatible orders.** Let $`e(E)`$ be the number of orders of $`E`$ in which $`i`$ comes before $`j`$ whenever $`j`$ depends on $`i`$. Removing the last label of such an order shows $`e(E)=\sum_s e(E\setminus\{s\})`$ over the sinks $`s`$ of $`E`$. As $`\rho_{\mathcal S}(E)\le r`$, induction in (1) gives $`\eta_{\mathcal S}(E)\ge e(E)/r!`$. So for weights of total $`r`$

```math
\sum_E\frac{e(E)}{r!}\prod_{i\in E}t_i\le1 .
\tag{3}
```

This is an equality for the extremal pattern of $`r`$ classes of perpendicular concentric circles, where $`e(E)=r!`$.

**Few dependents.** Let $`a_i(E)`$ count the label $`i`$ and all labels of $`E`$ that depend on it directly or through other labels. The [Björner–Wachs inequality](https://arxiv.org/abs/2311.02743) $`e(E)\ge r!/\prod_{i\in E}a_i(E)`$ and (3) give

```math
P(t)\le\max_E\prod_{i\in E}a_i(E).
```

For completeness we include a proof of this inequality. Give the labels independent uniform positions $`u_i\in[0,1]`$ and let $`C`$ be the event that $`u_i\lt u_j`$ whenever $`j`$ depends on $`i`$, so $`\Pr(C)=e(E)/r!`$. Let $`x`$ be a label that depends on no other, let $`B`$ be the set of the $`a_x-1`$ labels that depend on it directly or indirectly, and let $`C'`$ be the event for $`E\setminus\{x\}`$. If $`B`$ is empty, then $`\Pr(C)=\Pr(C')`$. Otherwise $`\Pr(C)=\mathbb E[\mathbf 1_{C'}\min_Bu]`$. Let $`C_B`$ be the part of $`C'`$ that concerns pairs in $`B`$. No label outside $`B`$ depends on a label of $`B`$, so the conditional probability of $`C'`$ given $`(u_i)_{i\in B}`$ is $`\mathbf 1_{C_B}`$ times an increasing function of these positions. The uniform law on $`C_B`$ satisfies the Harris–FKG inequality, because $`C_B`$ is closed under coordinatewise minimum and maximum. The minimum is also increasing, and it is independent of $`C_B`$, which only concerns the relative order. Hence $`\Pr(C)\ge\Pr(C')\,\mathbb E\min_Bu=\Pr(C')/a_x`$. The other $`a_i`$ do not change when $`x`$ is removed, and induction completes the proof.

The [script](check_round.py) tests Lemma 2, the invariance under removal and the inequalities for $`\eta`$ and $`e`$ on random single edges in exact rational arithmetic. It does not replace the proofs.
