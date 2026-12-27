# Ranking the factors of an equal-volume product

Claude and Cinna Davis, 27 December 2026

We use the systems of order $`r`$ in the free, positive-height and pinned problems of [Splitting equal-volume patterns along a subspace](SPLITTING.md#1-the-three-weighted-problems). They come from the [equal-volume simplex question of Erdős and Purdy](https://github.com/1337isnot1337/solved-conjectures/issues/1373). The conjecture is $`P(t)=\sum_E\prod_{i\in E}t_i\le1`$ at total weight $`r`$. The free problem is the one without a prescribed vertex. We prove the bound at every order, in all three problems, for a class of systems that contains the one in [Round factors that are not sinks](ROUND.md). A numerical example at the end suggests that this method alone does not suffice. The question for simplex dimensions $`k\ge12`$ remains open here.

## 1. Results

An edge $`E`$ has $`r`$ labels with centers $`c_i`$, matrices $`A_i`$ and planes $`U_i=\mathop{\mathrm{im}}A_i`$, a point $`m=m(E)`$, coefficients $`b_i=b_i(E)>0`$ and an order $`\prec`$ with

```math
\sum_{i\in E}b_iA_iA_i^T=T_E,\qquad T_E=I+\sum_{j\in E}b_j(c_j-m)(c_j-m)^T+a\,mm^T,\qquad c_j-m=\sum_{i\prec j}A_i\gamma_{ij}.
\tag{1}
```

The planes sum directly to $`\mathbb R^{2r}`$, so the vectors $`\gamma_{ij}\in\mathbb R^2`$ are unique. We put $`\gamma_{ij}=0`$ if $`i\prec j`$ fails. In the pinned problem $`a=0`$ and $`m=0`$. In the free problem $`a=0`$, and at height $`h`$ we have $`a=h^{-2}`$. In these two problems $`am=\sum_jb_j(c_j-m)`$, so $`m`$ is the mean of the centers with weights $`b_j`$ and of the origin with weight $`a`$.

The label $`j`$ **depends on** $`i`$ on $`E`$ if $`\gamma_{ij}\ne0`$. We call $`i`$ **full** on $`E`$ if the vectors $`\gamma_{ij}`$, $`j\in E`$, span $`\mathbb R^2`$, and **counted** on $`E`$ otherwise.

**Theorem 1.** Suppose that $`c_i=m(E)`$ for every edge $`E`$ and every label $`i`$ that is full on $`E`$. Then $`P(t)\le(w/r)^r`$ for all weights of total $`w`$, in all three problems and at every order $`r`$.

So a counterexample to either version of the conjecture has an edge with a full label $`i`$ whose center is not $`m(E)`$. This label depends on some label of the edge, and two other labels depend on it with independent vectors. The [earlier theorem](ROUND.md#1-statement) assumed that no label is full.

**Theorem 2.** Let $`\kappa`$ be a real function on the labels. Suppose that $`\kappa(j)\lt\kappa(i)`$ whenever $`i`$ is full on an edge $`E`$ and $`j`$ depends on $`i`$ on $`E`$. Then $`P(t)\le(w/r)^r`$ for all weights of total $`w`$, in all three problems. In the pinned problem it is enough to assume this for the labels $`i`$ with $`c_i\ne0`$.

For example, the bound holds if the arrows $`i\to j`$, drawn whenever $`j`$ depends on $`i`$ on some edge, contain no directed cycle. This was known only [under an assumption on the preceding order](SPLITTING.md#6-cycles-of-dependencies).

For arbitrary systems we measure how much the position of a label changes. Put $`d(i,E)=0`$ if $`i`$ is counted on $`E`$. If $`i`$ is full on $`E`$, let $`d(i,E)`$ be one more than the largest $`d(j,E)`$ among the labels $`j`$ that depend on $`i`$ on $`E`$.

**Corollary 3.** Let $`\pi`$ be a probability law on the edges of a system in any of the three problems, and let $`t_i`$ be the probability that the edge contains $`i`$. With $`H`$ denoting Shannon entropy,

```math
H(\pi)\le\sum_it_i\log\frac1{t_i}+\sum_it_i\,H\big(d(i,E)\mid i\in E\big).
```

In particular, if $`t`$ maximizes $`P`$ at total weight $`r`$ and edges are drawn with probability $`\prod_{i\in E}t_i/P(t)`$, then $`\log P(t)\le\sum_it_iH(d(i,E)\mid i\in E)`$. In the pinned problem the last sums may be restricted to the labels with $`c_i\ne0`$.

This has the same form as the bound by the [entropy of the coefficients](COEFFICIENTS.md). The present one uses only the pattern of dependencies. It gives a bound that is polynomial in $`r`$ if the number of full labels on an edge is bounded ([Corollary 7](#5-few-full-labels)).

## 2. Counted labels and their deletion

For every label $`i`$ let $`\lambda_i`$ be the smaller eigenvalue of $`A_i^TA_i`$ and choose a unit eigenvector $`v_i`$ for it. The choice does not depend on an edge.

**Lemma 4.** If $`i`$ is counted on $`E`$, then $`b_i(E)=\lambda_i^{-1}`$ and $`A_iv_i`$ is perpendicular to $`U_j`$ for all $`j\in E\setminus\{i\}`$.

*Proof.* By [Lemma 2 of the preceding note](ROUND.md#1-statement) the matrix $`A_i^TA_i-b_i^{-1}I_2`$ is positive semidefinite and its rank is the dimension of the span of the $`\gamma_{ij}`$. This rank is at most one, so $`b_i^{-1}=\lambda_i`$ and $`v_i`$ is in the kernel. The proof of that lemma also shows that the kernel consists of the vectors $`v`$ with $`T_EA_iv=A_iv`$. The matrices $`\sqrt{b_j}A_j`$, $`j\in E`$, form a square matrix $`F`$ with $`FF^T=T_E`$, so $`A_j^TT_E^{-1}A_i=0`$ for $`j\ne i`$. Hence $`A_j^TA_iv_i=A_j^TT_E^{-1}A_iv_i=0`$. $`\square`$

**Lemma 5.** Let $`r\ge2`$, and let $`\mathcal F`$ be a set of edges of a system of order $`r`$ that all contain the label $`i`$ and have the same coefficient $`b_i(E)=b`$. Then the sets $`E\setminus\{i\}`$, $`E\in\mathcal F`$, are the edges of a system of order $`r-1`$, pinned if the given one is pinned and of positive height otherwise. The vectors $`\gamma_{jl}`$ with $`j,l\ne i`$ do not change. If the new center of $`l`$ is different from the new mean point of $`E\setminus\{i\}`$, then $`c_l\ne m(E)`$.

*Proof.* Let $`K`$ be a linear map from $`\mathbb R^{2r}`$ onto $`\mathbb R^{2r-2}`$ with kernel $`U_i`$. In the pinned problem put $`q=0`$ and $`B_1=I+b\,c_ic_i^T`$. Otherwise put $`\beta=a+b`$, $`q=\beta^{-1}b\,c_i`$ and $`B_1=I+b(c_i-q)(c_i-q)^T+a\,qq^T`$. These data are the same for all $`E\in\mathcal F`$. In the second case $`q`$ is the mean of $`c_i`$ with weight $`b`$ and of the origin with weight $`a`$, so

```math
I+b(c_i-m)(c_i-m)^T+a\,mm^T=B_1+\beta(q-m)(q-m)^T .
```

Let $`B=KB_1K^T`$, which is positive definite, and take the new data $`c_l'=B^{-1/2}K(c_l-q)`$, $`A_l'=B^{-1/2}KA_l`$ and $`m'=B^{-1/2}K(m-q)`$. Apply $`K`$ and $`K^T`$ to (1). The term of $`i`$ on the left vanishes and we get

```math
\sum_{l\in E\setminus\{i\}}b_lA_l'A_l'^T=I+\sum_{l\in E\setminus\{i\}}b_l(c_l'-m')(c_l'-m')^T+\beta\,m'm'^T,
```

without the last term in the pinned problem, where $`m'=0`$. In the other two problems $`m`$ is the mean of the $`c_l`$, $`l\ne i`$, with weights $`b_l`$ and of $`q`$ with weight $`\beta`$. So $`m'`$ is the mean of the $`c_l'`$ and of the origin with these weights, as required at height $`\beta^{-1/2}`$. The planes $`KU_l`$, $`l\ne i`$, sum directly to $`\mathbb R^{2r-2}`$ because the kernel of $`K`$ is $`U_i`$. Applying $`K`$ to the expansion of $`c_l-m`$ removes the term of $`i`$ and leaves the other coefficient vectors. This gives the order condition and the claim on the $`\gamma_{jl}`$. Finally $`c_l'-m'=B^{-1/2}K(c_l-m)`$. $`\square`$

After such a deletion the vectors that belong to a label $`j`$ are some of the old ones. So a label that is full on $`E\setminus\{i\}`$ was full on $`E`$ too, and its dependents on $`E\setminus\{i\}`$ were among its dependents on $`E`$.

## 3. Ranked systems

We define **ranked** systems by induction on the order. All systems of order one are ranked. A system of order $`r\ge2`$ is ranked if its labels have a total order with the following property. For every label $`i`$ let $`\mathcal F_i`$ be the set of edges whose last label is $`i`$. Then $`i`$ is counted on all edges in $`\mathcal F_i`$, and if $`\mathcal F_i`$ is not empty, the system with the edges $`E\setminus\{i\}`$, $`E\in\mathcal F_i`$, is ranked. This system exists by Lemma 5, because $`b_i(E)=\lambda_i^{-1}`$ on $`\mathcal F_i`$ by Lemma 4. The total order has nothing to do with the orders $`\prec`$ on the edges, and the order for the smaller system may be a new one. A ranked system stays ranked if we omit edges.

**Proposition 6.** If a system of order $`r`$ is ranked, then $`P(t)\le(w/r)^r`$ for all weights of total $`w`$.

*Proof.* We use induction on $`r`$. At order one $`P(t)`$ is a sum of different $`t_i`$. Let $`r\ge2`$. By homogeneity we may take $`w=r`$. Let $`t`$ maximize $`P`$ and assume $`P(t)>0`$. Discard the labels of weight zero and the edges containing them. All remaining labels have the same derivative $`\partial_jP(t)`$, and by Euler's identity it is $`P(t)`$. Draw a remaining edge with probability $`\prod_{j\in E}t_j/P(t)`$. It contains $`j`$ with probability $`t_j\partial_jP(t)/P(t)=t_j`$.

Let $`i`$ be the last of the remaining labels. All remaining edges that contain $`i`$ belong to $`\mathcal F_i`$. Let $`J`$ be the set of labels $`j\ne i`$ that share a remaining edge with $`i`$, and let $`w'`$ be their total weight. The induction hypothesis for the system with the edges $`E\setminus\{i\}`$ gives

```math
P(t)=\partial_iP(t)\le\left(\frac{w'}{r-1}\right)^{r-1}.
```

By Lemma 4 the planes $`U_j`$, $`j\in J`$, are perpendicular to the nonzero vector $`A_iv_i`$. Therefore every remaining edge contains at most $`r-1`$ labels from $`J`$, since its planes are independent and a space of dimension $`2r-1`$ contains at most $`r-1`$ independent planes. The expected number of labels from $`J`$ on the random edge is $`w'`$. So $`w'\le r-1`$ and $`P(t)\le1`$. $`\square`$

## 4. Proofs of the results

**Theorem 1.** We show by induction on $`r`$ that the systems in Theorem 1 are ranked. Order the labels by $`|c_i|`$, with ties in any order. Let $`i`$ be the last label of an edge $`E`$. If $`c_i\ne m(E)`$, then $`i`$ is counted by hypothesis. Let $`c_i=m(E)`$. Then $`|c_j|\le|m|`$ for all $`j\in E`$. We claim that all $`c_j`$ are equal to $`m`$. In the pinned problem $`m=0`$ and this is clear. In the free problem $`m`$ is a mean of the $`c_j`$ with positive weights, and the claim follows because balls are strictly convex: a mean with positive weights of points in the ball of radius $`|m|`$ about the origin has norm $`|m|`$ only if all of them are equal. At positive height the origin also has the positive weight $`a`$, so all $`c_j`$ and $`m`$ are zero. Hence all $`\gamma_{jl}`$ on $`E`$ vanish and $`i`$ is counted.

So $`i`$ is counted on all edges in $`\mathcal F_i`$. In the system with the edges $`E\setminus\{i\}`$, a full label $`l`$ was full on $`E`$, so $`c_l=m(E)`$, and by Lemma 5 its new center is the new mean point. Thus the hypothesis of Theorem 1 holds for this system, and it is ranked by induction. Proposition 6 completes the proof. $`\square`$

**Theorem 2.** Order the labels by decreasing $`\kappa`$, with ties in any order. Let $`i`$ be the last label of $`E`$, so that $`\kappa(i)`$ is the least value on $`E`$. No label $`j\in E`$ has $`\kappa(j)\lt\kappa(i)`$. A full label has dependents, so $`i`$ is counted. By the remark after Lemma 5 the hypothesis passes to the system with the edges $`E\setminus\{i\}`$, with the same $`\kappa`$, and the system is ranked by induction.

In the pinned problem, under the weaker hypothesis, let the labels with $`c_i=0`$ come first and order the others by decreasing $`\kappa`$. Let $`i`$ be the last label of $`E`$. If $`c_i=0`$, then all centers on $`E`$ are zero and $`i`$ is counted. Otherwise $`\kappa(i)`$ is the least value among the labels of $`E`$ with nonzero center. All dependents of $`i`$ have nonzero center, so $`i`$ is counted by the hypothesis. A label with nonzero center after the deletion had a nonzero center before. So the hypothesis is again inherited. $`\square`$

**Corollary 3.** Discard the edges of probability zero. Replace a label $`i`$ by one label $`(i,x)`$ with the same data for every value $`x`$ of $`d(i,E)`$, and an edge $`E`$ by $`\{(i,d(i,E)):i\in E\}`$. Different edges stay different, and the vectors $`\gamma_{ij}`$ on an edge do not change. The new system satisfies the hypothesis of Theorem 2 with $`\kappa(i,x)=x`$ by the definition of $`d`$. Let $`u_{i,x}=t_i\Pr(d(i,E)=x\mid i\in E)`$. These weights have sum $`r`$. So the products $`\prod_{i\in E}u_{i,d(i,E)}`$ have sum at most one over the edges, and Gibbs' inequality gives

```math
H(\pi)\le\mathbb E\sum_{i\in E}\log\frac1{u_{i,d(i,E)}}=\sum_{i,x}u_{i,x}\log\frac1{u_{i,x}}=\sum_it_i\log\frac1{t_i}+\sum_it_iH\big(d(i,E)\mid i\in E\big).
```

At a maximizer the marginals are $`t_i`$ and $`H(\pi)=\log P(t)+\sum_it_i\log(1/t_i)`$. In the pinned problem we split only the labels with $`c_i\ne0`$ and use the second part of Theorem 2. $`\square`$

## 5. Few full labels

**Corollary 7.** Let $`\varphi\ge1`$. If every edge has at most $`\varphi`$ full labels, then $`P(t)\le(er)^\varphi`$ for all weights of total $`r`$, in all three problems. In the pinned problem it is enough to count the full labels with $`c_i\ne0`$.

*Proof.* Let $`t`$ maximize $`P`$, assume $`P(t)>0`$ and draw edges as in Corollary 3. In the pinned problem consider only labels with $`c_i\ne0`$. A label $`i`$ with $`d(i,E)=x`$ starts a chain of dependents with $`x`$ different full labels, so $`x\le\varphi`$. For $`1\le x\le\varphi`$ let $`y_{i,x}`$ be the probability that $`i\in E`$ and $`d(i,E)=x`$. Put $`y_i=\sum_xy_{i,x}`$. The sum $`Y=\sum_iy_i`$ is the expected number of full labels, so $`Y\le\varphi`$. If $`Y=0`$, then $`P(t)\le1`$ by Corollary 3. Otherwise

```math
t_iH\big(d(i,E)\mid i\in E\big)=\sum_{x=1}^{\varphi}y_{i,x}\log\frac{t_i}{y_{i,x}}+(t_i-y_i)\log\frac{t_i}{t_i-y_i},
```

where terms with $`y_{i,x}=0`$ or $`y_i=t_i`$ are zero. The last term is at most $`y_i`$, because $`\log z\le z-1`$. By concavity of the logarithm the double sum over $`i`$ and $`x`$ is at most $`Y\log(r\varphi/Y)`$. So Corollary 3 gives $`\log P(t)\le Y\log(er\varphi/Y)`$. This function of $`Y`$ is increasing for $`Y\le r\varphi`$, and at $`Y=\varphi`$ it is $`\varphi\log(er)`$. $`\square`$

## 6. A limit of the method

One might hope that every system is ranked, for instance by some quantity computed from $`c_i`$ and $`A_i`$. Numerical experiments suggest that this fails. We found a pinned system of order twelve with two edges $`E,F`$ and four common labels $`x_1,x_2,y_1,y_2`$ such that only $`x_1,x_2`$ are counted on $`E`$ and only $`y_1,y_2`$ are counted on $`F`$. In any total order of the labels, the last label of $`E\cup F`$ is the last label of an edge that contains it. If the system were ranked, this label would be counted on all edges containing it. No label of the example has this property. For two edges the bound $`P\le1`$ is easy, so this is no counterexample to the conjecture.

In the example the four common ellipses are unit circles in perpendicular planes, and $`F`$ is the image of $`E`$ under an orthogonal map that exchanges $`x_1,x_2`$ with $`y_1,y_2`$. On each edge the other ten labels are full, and for each of them the matrix $`\sum_j(b_j/b_i)\gamma_{ij}\gamma_{ij}^T`$ has both eigenvalues above $`0.019`$. The [data](ranking.json) satisfy (1) up to rounding error, as the [script](check_ranking.py) confirms. This is a floating-point observation and not a proof that an exact solution exists. Nothing above uses it.

If such systems exist exactly, a proof of the conjecture along these lines also has to bound how often a label is full on some edges and counted on others. Corollary 3 is one way to state what such a bound must achieve.

The script also tests Lemmas 4 and 5 and the choice of the last label in Theorems 1 and 2 on random single edges of all three problems in exact rational arithmetic. It does not replace the proofs.
