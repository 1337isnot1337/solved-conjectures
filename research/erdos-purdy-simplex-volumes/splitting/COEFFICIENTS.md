# The entropy of the coefficients in equal-volume patterns

Claude and Cinna Davis, 27 December 2026

We use the pinned systems of [Splitting equal-volume patterns along a subspace](SPLITTING.md#1-the-three-weighted-problems), which come from the [Erdős–Purdy question on equal-volume simplices](https://github.com/1337isnot1337/solved-conjectures/issues/1373) with a prescribed vertex. Such a system has labels with centers $`c_i\in\mathbb R^{2r}`$ and rank-two matrices $`A_i`$. On every edge $`E`$, a set of $`r`$ labels, the planes $`U_i=\mathop{\mathrm{im}}A_i`$ sum directly to $`\mathbb R^{2r}`$ and

```math
\sum_{i\in E}b_i(E)M_i=I,\qquad M_i=A_iA_i^T-c_ic_i^T,\qquad c_j\in\sum_{i\prec j}U_i,\qquad b_i(E)>0,
\tag{1}
```

for some order $`\prec`$ on $`E`$. For weights $`t_i\ge0`$ put $`P(t)=\sum_E\prod_{i\in E}t_i`$. The conjecture at order $`r`$ is $`P(t)\le1`$ when $`\sum t_i=r`$. The planes and centers belong to the labels, but a coefficient $`b_i(E)`$ may change with the edge. We show that $`\log P`$ is at most the average entropy of these changes. All logarithms are natural and $`H`$ denotes Shannon entropy.

**Theorem 1.** Let $`\pi`$ be a probability law on the edges of a pinned system of order $`r`$, and let $`t_i`$ be the probability that the edge contains $`i`$. Labels with $`t_i=0`$ contribute zero to the sums below. Then

```math
H(\pi)\le\sum_it_i\log\frac1{t_i}+\sum_it_i\,H\big(b_i(E)\mid i\in E\big).
```

In particular, if the system has an edge, $`t`$ maximizes $`P`$ at total weight $`r`$, and edges are drawn with probability $`\prod_{i\in E}t_i/P(t)`$, then

```math
\log P(t)\le\sum_it_i\,H\big(b_i(E)\mid i\in E\big).
\tag{2}
```

So $`P\le1`$ for every system in which each label has one coefficient, and $`P\le\kappa^r`$ if every label has at most $`\kappa`$ different coefficients.

## 1. Labels in the span of an edge

**Lemma 2.** Let $`E`$ be an edge. The matrices $`M_i`$, $`i\in E`$, are linearly independent. If $`M_j=\sum_{i\in E}x_iM_i`$ for some label $`j`$, then exactly one $`x_i`$ is nonzero, and it is positive.

*Proof.* Let $`n_+`$ be the number of positive $`x_i`$ and $`X=\sum_{i\in E}x_iM_i`$. We first show that $`X`$ has at least $`n_++1`$ positive eigenvalues if $`n_+\ge1`$. Write $`c_j=\sum_{i\prec j}A_i\gamma_{ij}`$ and use the coordinates $`y_i=A_i^Tz\in\mathbb R^2`$, $`i\in E`$, for $`z\in\mathbb R^{2r}`$. The quadratic form of $`X`$ is

```math
\sum_{j\in E}x_j\Big(|y_j|^2-\Big(\sum_{i\prec j}\gamma_{ij}\cdot y_i\Big)^2\Big).
```

Restrict it to the vectors with $`y_j=0`$ whenever $`x_j\le0`$. The terms with $`x_j\le0`$ become nonnegative. Of the $`n_+`$ linear forms $`\sum_{i\prec j}\gamma_{ij}\cdot y_i`$ with $`x_j>0`$, the first one in the order vanishes on this space. Impose that the others vanish as well. This leaves a space of dimension at least $`2n_+-(n_+-1)=n_++1`$ on which the form is at least $`\sum_{x_j>0}x_j|y_j|^2`$, which is positive definite there. This proves the claim. Applied to $`-X`$ it shows that $`X`$ has at least $`n_-+1`$ negative eigenvalues if the number $`n_-`$ of negative $`x_i`$ is at least one. In particular $`X\ne0`$ unless all $`x_i=0`$, which is the asserted independence.

The matrix $`M_j=A_jA_j^T-c_jc_j^T`$ is nonzero and has at most two positive eigenvalues and at most one negative eigenvalue. Hence $`n_-=0`$ and $`n_+=1`$. $`\square`$

**Corollary 3.** If the matrices $`M_i`$ of all labels that lie on edges span a space of dimension $`r`$, then the edges are transversals of a partition of these labels into $`r`$ classes, and $`P(t)\le1`$ for all weights of total $`r`$.

*Proof.* Fix an edge $`E`$. By Lemma 2 every $`M_j`$ is a positive multiple of $`M_{\phi(j)}`$ for one $`\phi(j)\in E`$. On another edge $`F`$ the matrices are independent, so $`\phi`$ is injective on $`F`$ and hence a bijection onto $`E`$. Therefore $`P(t)\le\prod_{i\in E}\big(\sum_{\phi(j)=i}t_j\big)\le1`$ by the inequality of arithmetic and geometric means. $`\square`$

**Corollary 4.** Take a maximizer of $`P`$ with the fewest labels of positive weight and discard the others. Then for every edge $`E`$ and every label $`j\notin E`$ the matrix $`M_j`$ is not in the span of the $`M_i`$, $`i\in E`$.

*Proof.* Every two labels lie on a common edge. Otherwise $`P`$ is affine when weight is moved between them, and one of them could be discarded. If $`M_j`$ were in the span, it would be a multiple of some $`M_i`$ with $`i\in E`$, and $`i,j`$ could not share an edge by independence. $`\square`$

## 2. One coefficient per label

**Proposition 5.** If $`b_i(E)=b_i`$ depends only on $`i`$, then $`P(t)\le1`$ for all weights of total $`r`$.

This is the [case without variation](https://github.com/1337isnot1337/solved-conjectures/blob/8885dbce822e3608ef436ada5adb082b66a9a8f1/research/erdos-purdy-simplex-volumes/VARIANCE.md) of an earlier estimate. Lemma 2 allows a short proof.

*Proof.* Let $`t`$ maximize $`P`$ at total weight $`r`$. Discard the labels of weight zero and let $`N`$ be the number of the others. We may assume that $`P(t)>0`$. Then every label lies on an edge. The derivatives $`\partial_iP(t)`$ agree, and by Euler's identity their common value is $`P(t)`$. Draw an edge with probability $`\prod_{i\in E}t_i/P(t)`$ and let $`Z_i`$ be the indicator that it contains $`i`$. Then $`\mathbb EZ_i=t_i`$. For $`\sum t_iv_i=0`$ the second derivative of $`P(t_i(1+sv_i))/P(t)`$ at $`s=0`$ is

```math
\mathbb E\Big(\sum_iZ_iv_i\Big)^2-\sum_it_iv_i^2\le0 .
```

Put $`Y_i=Z_i/\sqrt{t_i}`$. As $`\sum Z_i=r`$ is constant, the covariance matrix of $`Y`$ kills $`(\sqrt{t_i})`$, and the inequality says that its other eigenvalues are at most one. Its trace is $`\sum_i(1-t_i)=N-r`$, so its rank is at least $`N-r`$. On the other hand $`Z`$ satisfies the linear equations $`\sum_iZ_ib_iM_i=I`$. If the $`M_i`$ span a space of dimension $`p`$, these are $`p`$ independent equations, and the rank is at most $`N-p`$. Hence $`p\le r`$, so $`p=r`$ by Lemma 2, and Corollary 3 applies. $`\square`$

## 3. Proof of Theorem 1

Discard the edges of probability zero and the labels on no other edge. Replace each label $`i`$ by one label $`(i,\beta)`$ for every value $`\beta`$ that $`b_i(E)`$ takes, with the same center and the same matrix $`A_i`$. Replace each edge $`E`$ by $`\{(i,b_i(E)):i\in E\}`$. This is a pinned system of order $`r`$ with one coefficient per label. Different edges stay different. Under $`\pi`$ the new label $`(i,\beta)`$ is present with probability $`u_{i,\beta}=t_i\Pr(b_i(E)=\beta\mid i\in E)`$, and these numbers have sum $`r`$. By Proposition 5 the products $`\prod_{i\in E}u_{i,b_i(E)}`$ have sum at most one over all edges. Hence by Gibbs' inequality

```math
H(\pi)\le\mathbb E\sum_{i\in E}\log\frac1{u_{i,b_i(E)}}=\sum_{i,\beta}u_{i,\beta}\log\frac1{u_{i,\beta}},
```

which is the right side of the first claim. At a maximizer the marginals of the given law are $`t_i`$, as above, and $`H(\pi)=\log P(t)+\sum_it_i\log(1/t_i)`$. This gives (2). If every label has at most $`\kappa`$ coefficients, the right side of (2) is at most $`\sum_it_i\log\kappa=r\log\kappa`$. $`\square`$

## 4. What a violation costs

Let $`p_r`$ be the supremum of $`P(t)`$ over pinned systems of order $`r`$ and weights of total $`r`$, and let $`L=\lim p_r^{1/r}`$, which exists and satisfies $`p_r\le L^r`$ by the [product theorem](SPLITTING.md#4-products). Suppose that the sharp bound fails at some order, so $`L>1`$. Then (2) shows that coefficient changes cannot be rare in large extremal systems. For systems of order $`s\to\infty`$ with maximizing weights and $`P=L^{s-o(s)}`$,

```math
\frac1s\sum_it_i\,H\big(b_i(E)\mid i\in E\big)\ \ge\ \log L-o(1).
```

Conversely, to prove the sharp pinned bound at every order it is enough to bound the left side by $`o(1)`$ for some sequence of systems of orders $`s\to\infty`$ with $`P=p_s^{1-o(1)}`$ at maximizing weights.

In the free problem the point $`m(E)`$ in the defining equations may also change. For a fixed value of $`m`$ the edges form a pinned system with origin $`m`$. Conditioning on $`m(E)`$ and using the concavity of $`-u\log u`$ gives, for any law on the edges of a free system,

```math
H(\pi)\le H(m(E))+\sum_it_i\log\frac1{t_i}+\sum_it_i\,H\big(b_i(E)\mid i\in E,\ m(E)\big).
```
