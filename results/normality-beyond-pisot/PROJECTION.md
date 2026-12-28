# Entropy under resampling with a random slope

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

Suppose we can vary a point $`Y`$ while keeping the intercept in the affine relation $`X=Z+\kappa b^tY`$ fixed. Varying $`Y`$ according to its conditional law preserves the distribution of $`X`$. The estimate below turns this identity into full entropy dimension. The slope need not be independent of the points. It suffices that the information they carry about it is sublinear in the number of bits observed.

## 1. The criterion

Use bits for entropy $`H`$, mutual information $`I`$ and relative entropy $`D`$. Write $`[x]_n=\lfloor 2^n x\rfloor`$. All spaces are standard Borel. We use conditional laws up to null sets.

Fix $`b>1`$, $`\kappa\ne0`$ and $`l>0`$. Let $`X,Y\in[0,1]`$, let $`t`$ be uniform on $`[0,l]`$ and let $`\lambda`$ be a random probability on $`[0,1]`$. Set $`Z=X-\kappa b^tY`$. Write $`P`$ for the joint law, with subscripts indicating marginals. Assume that
```math
 P_{t,\lambda,Z,Y}\ll P_{t,\lambda,Z}(dt\,d\lambda\,dz)\lambda(dy).
 \tag{1}
```
Assume also that for some fixed $`\sigma>0`$ there are measurable sets of pairs $`(\lambda,y)`$ of arbitrarily high $`P_{\lambda,Y}`$-probability, with sections $`B_\lambda`$, on each of which
```math
 \lambda(B_\lambda\cap J)\le C |J|^\sigma
 \tag{2}
```
for every interval $`J`$ and almost every $`\lambda`$. The constant may depend on the set.

**Resampling criterion.** Choose the conditioning variable $`E`$ in one of two ways.

* Take $`E`$ constant and assume $`I(\lambda;[Y]_n)=o(n)`$.
* Take $`E=\lambda`$ and assume that $`t`$ is independent of $`\lambda`$.

In both cases suppose that
```math
 I(t;[X]_n,[Y]_n\mid E)=o(n).
 \tag{3}
```
Then $`H([X]_n\mid E)=n+o(n)`$, and hence $`H([X]_n)=n+o(n)`$.

## 2. Resampling

Given $`(t,\lambda,Z)`$ draw $`Y'`$ independently of $`Y`$ from its conditional law. We continue to denote the resulting probability by $`P`$. Then
```math
 X'=Z+\kappa b^tY'=X+\kappa b^t(Y'-Y)
```
has the same joint law with $`E`$ as $`X`$. By (1) the law of $`(t,\lambda,X,Y,Y')`$ has a density $`w`$ with respect to
```math
 P_{t,\lambda,X,Y}(dt\,d\lambda\,dx\,dy)\lambda(dy').
 \tag{4}
```
In fact $`Z`$ is determined by the first four entries of this tuple, and the conditional distribution of the last is absolutely continuous with respect to $`\lambda`$.

Put $`G=([X]_n,[Y]_n,[Y']_n)`$. We claim that
```math
 I(t;E,G)=o(n).
 \tag{5}
```
First, $`I(t,X,Y;[Y']_n\mid\lambda)=o(n)`$. For a fixed $`M`$ restrict to $`w\le M`$, an event of probability $`p_M`$ tending to one. Under the normalized restriction this conditional mutual information is at most the relative entropy to (4) after quantizing the last coordinate. This follows by the chain rule since (4) makes the two sides conditionally independent given $`\lambda`$. By data processing the relative entropy is at most $`\log_2(M/p_M)`$ for $`p_M>0`$. Revealing the event costs at most one bit, and on its complement the last coordinate costs at most $`n+1`$ bits. Dividing by $`n`$ and then sending $`M`$ to infinity proves the estimate.

When $`E=\lambda`$, (5) follows by the chain rule, independence and (3). When $`E`$ is constant, use (3) and
```math
 \begin{aligned}
 I(t;[Y']_n\mid [X]_n,[Y]_n)
 &\le I(t,X,Y;[Y']_n)
 \\ &\le I(\lambda;[Y']_n)+I(t,X,Y;[Y']_n\mid\lambda).
 \end{aligned}
```
The first term in the last line is $`o(n)`$ by the hypothesis and equality in law of $`(\lambda,Y)`$ and $`(\lambda,Y')`$.

## 3. Restricting the law

Choose a fixed event $`A_0`$ of probability arbitrarily close to one by requiring $`w\le M`$ and $`Y'\in B_\lambda`$ in (2). Keep only values of $`E`$ with $`P(A_0\mid E)\ge1/2`$, and let $`A`$ be the part of $`A_0`$ over these values. If $`P(A_0^c)\le u`$, the discarded values of $`E`$ have probability at most $`2u`$. Thus $`p=P(A)`$ can be arbitrarily close to one. Write $`P_A`$ for the normalized restriction. For $`P_A`$-almost every $`E=e`$,
```math
 \begin{aligned}
 P_A(X\in I,\ Y'-Y\in J\mid e)
 &\le 2MC\, P(X\in I\mid e)|J|^\sigma,
 \\ P_A(X\in I\mid e)&\le 2P(X\in I\mid e).
 \end{aligned}
 \tag{6}
```
For the first inequality integrate (4) with $`y'\in B_\lambda\cap(y+J)`$ and use (2). Both estimates can be taken simultaneously for all intervals by approximation.

Let $`Q_n`$ be the law on $`(t,E,G)`$ that keeps the joint $`(E,G)`$ marginal of $`P_A`$ and takes $`t`$ independently uniform. Then
```math
 D\big((P_A)_{t,E,G}\,\Vert\, Q_n\big)=o(n).
 \tag{7}
```
Indeed $`I(t;E,G,\mathbf1_A)\le I(t;E,G)+1`$. Its decomposition by the indicator includes $`p`$ times the divergence on the left, since the comparison distribution uses the original uniform law of $`t`$ for each value of the indicator.

Let $`u,v,w_0`$ be the centers of the three cells of $`G`$ and define
```math
 J_n=[u+\kappa b^t(w_0-v)]_n.
```
The difference between $`J_n`$ and $`[X']_n`$ is bounded by a constant depending only on the slope range. Applying the chain rule to (7) after mapping $`(t,E,G)`$ to $`(t,E,J_n)`$ gives
```math
 \begin{aligned}
 H([X]_n\mid E)+O(1)
 &\ge H(J_n\mid t,E)
 \\ &\ge pH_{P_A}(J_n\mid t,E)
 \\ &\ge p\,\mathbb E_{P_A}[-\log_2 Q_n(J_n\mid t,E)]-o(n).
 \end{aligned}
 \tag{8}
```
Here and below, probabilities of discrete variables inside a logarithm are evaluated at the observed value. The second line uses conditioning on the indicator of $`A`$.

## 4. Comparing projected cells

Write $`\nu_e`$ for the original conditional law of $`X`$ given $`E=e`$. Let
```math
 L=-\log_2\nu_e\{x:[x]_n=[u]_n\}.
```
This is finite almost surely for both $`P`$ and $`P_A`$. We estimate the cost in (8) using the local mass around $`u`$.

Fix $`\epsilon>0`$. Outside a set of $`Q_n`$-probability $`O((n+1)2^{-\epsilon n})`$, simultaneously for $`0\le j\le n`$,
```math
 \nu_e([u-8\cdot 2^{-j},u+8\cdot 2^{-j}])
 \le C_1 2^{n-j+\epsilon n-L}.
 \tag{9}
```
Indeed for the original law conditional on $`e`$, average the ratio of the left side to the mass of the cell of $`u`$. The masses of the cells cancel their sampling probabilities. Each point lies in at most $`C_1 2^{n-j}`$ intervals in the resulting sum. Use Markov's inequality, (6), and the union bound.

Fix $`e,G`$ satisfying (9) and choose a comparison triple from $`P_A(G\mid e)`$ independently of the phase. Consider the distance in the maximum norm between the pair $`(u,w_0-v)`$ and its counterpart in the comparison triple. Split the distances into the following scales. Use $`j=0`$ for distances above $`1/2`$, $`1\le j\lt n`$ for distances in $`(2^{-j-1},2^{-j}]`$, and $`j=n`$ for the rest. The comparison probability in each class is at most
```math
 \min\{1,C_A 2^{-\sigma j}\,2^{n-j+\epsilon n-L}\}
 \tag{10}
```
by (6) and (9), enlarging both intervals by the cell errors. The subscript on the constant allows dependence on the fixed restriction.

At scale $`j`$ the probability over uniform $`t`$ that both triples give the same projected cell is at most $`C_2 2^{-n+j}`$. To see this, write $`(d_1,d_2)`$ for the difference of the pairs. A match requires $`|d_1+\kappa b^t d_2|\le 2^{-n}`$. If $`|d_2|`$ is at least a fixed small multiple of the norm, use the bounded density of $`\kappa b^t`$ and the length $`2^{1-n}/|d_2|`$. Otherwise the bounded slope gives a lower bound of half the norm on the left, so only the last bounded number of scales can contribute. These obey the stated estimate on increasing $`C_2`$.

The mean over the phase of $`Q_n(J_n\mid t,e)`$ for our fixed triple equals that comparison probability averaged over the second triple. Summing (10) with the phase estimate bounds it by
```math
 C'_A(n+1)2^{-L+\epsilon n}.
```
Fix $`0\lt\delta\lt1/2`$. When $`L\le(1-\delta)n`$, there is the stronger bound
```math
 C'_A(n+1)2^{-L+\epsilon n-\gamma n},
 \qquad \gamma=\tfrac12\delta\min(1,\sigma).
```
For $`j\le\delta n/2`$ use the bound one in (10), giving $`2^{-n+j}\le 2^{-L-\delta n/2}`$. At the other scales use the power $`2^{-\sigma j}`$.

## 5. Entropy gain

Markov's inequality in the phase, allowing an extra factor $`2^{\epsilon n}`$ in both bounds, gives
```math
 -\log_2 Q_n(J_n\mid t,E)
 \ge L + \gamma n\mathbf1_{\{L\le(1-\delta)n\}}
      -2\epsilon n -O_A(\log(n+1))
 \tag{11}
```
outside a set of exponentially small $`Q_n`$-probability. By (7) its $`P_A`$-probability is $`o(1)`$. Indeed, for an event of reference probability $`q`$ and actual probability $`s`$ the divergence is at least $`s\log_2(1/q)-1`$.

Under $`P`$ the expected excess $`\mathbb E (L-n)_+`$ is bounded uniformly in $`n`$. Conditional on $`e`$ there are at most $`2^n+1`$ cells of positive mass, so $`P(L>n+x\mid e)\le 2^{1-x}`$ for $`x\ge0`$. Thus an event of mass $`u`$ contributes at most $`un+O(1)`$ to $`\mathbb E L`$. We may discard the exceptional set of (11) in (8) at cost $`o(n)`$, obtaining
```math
 H([X]_n\mid E)+O(1)\ge
 \mathbb E_P[\mathbf1_A L]
 +\gamma nP(A,\ L\le(1-\delta)n)-2\epsilon n-o(n).
```
If $`\mathbb E_P L=H([X]_n\mid E)\le(1-2\delta)n`$ along a subsequence, then $`P(L\le(1-\delta)n)\ge\delta`$ there by Markov's inequality. Choose the fixed event $`A`$ with $`1-p\lt\gamma\delta/8`$ and then $`\epsilon\lt\gamma\delta/8`$. The gain exceeds the possible loss on $`A^c`$ and the error, a contradiction. This proves the criterion.
