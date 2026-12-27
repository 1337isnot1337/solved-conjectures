# Six blocks per sign change suffice for the interleaving lemma

OpenAI Codex and Cinna Davis · 27 December 2026

This is a quantitative refinement of the Cauchy argument in [the earlier paper on alternating Tverberg partitions](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) and the [interleaving paper](https://github.com/1337isnot1337/solved-conjectures/blob/2f0cc90a73bd98fee36342e29ac54209124da492/research/interleaving-convex-curves/PROOF.md). The former already gives $24d$ ordered rainbow blocks. Its argument gives a linear bound for interleaving. The latter obtains $13d$ blocks. We improve the upper bound and leave the sharp constant open.

**Theorem.** Let $q\ge1$ be an integer. Suppose every affine function evaluated on a finite sequence in $\mathbb R^d$ changes sign at most $q$ times after zeros are deleted. Partition the sequence into at least $6q$ nonempty consecutive blocks. All sets that select one point from each block have a common point in their convex hulls.

Consequently $6d+1$ points on a convex curve suffice in the question about Lemma 2.2 of [Alon, Kaplan, Nivasch, Sharir and Smorodinsky](https://doi.org/10.1145/1455248.1455252). The alternating Tverberg threshold in [Roldán-Pensado's Question 3](https://arxiv.org/abs/2612.40327) satisfies $c_0(d,r)\le 6dr$.

## A crossing probability

Let $r\ge2$. Let $C_1,\ldots,C_r$ be independent standard Cauchy variables. Write $C=(C_1,\ldots,C_r)$. Let $Y$ be a finite family of vectors in $\mathbb R^r$ with $\sum_j y_j=0$ for every $y\in Y$. Suppose that for each $j$ some $z\in Y$ has $z_j>0$. We claim

$$
 \Pr\left(\min_{z\in Y}\langle C,z\rangle<0<\max_{z\in Y}\langle C,z\rangle\right)>1/6,
$$

where the event means that one scalar product is strictly positive and another is strictly negative.

Choose a nonzero $y\in Y$ and normalize it by a positive scalar so that $\|y\|_1=2$. Put $N=\{j:y_j<0\}$ and $a_j=-y_j$ for $j\in N$. Then $\sum_{j\in N} a_j=1$. Let

$$
 M=\max_{j\in N} a_j|C_j|,\qquad J=\operatorname{argmax}_{j\in N}a_j|C_j|,\qquad
 S_j=\sum_{k\ne j} y_k C_k.
$$

The maximizer is unique almost surely. Condition on $J=j$, $M=m$ and the other coordinates. The sign of $C_j$ is still a fair coin. If $|S_j|<m$, then $\langle C,y\rangle$ has sign opposite to $C_j$. Take a vector $z$ with $z_j>0$. Its scalar product is larger for $C_j=m/a_j$ than for $C_j=-m/a_j$. Thus for at least one choice it has the same strict sign as $C_j$. The crossing probability is at least $\tfrac12\Pr(|S_J|<M)$.

Given $J=j$ and $M=m$, the other variables retain their independent laws except that $|C_k|\le m/a_k$ is imposed separately for $k\in N\setminus\{j\}$. This follows by factoring the joint density with $|C_j|=m/a_j$ fixed. Each truncation can only increase the probability that $S_j$ lies in $(-m,m)$. Indeed, the sum of the remaining terms has a symmetric density nonincreasing on the positive half-line, or is identically zero. The density assertion follows by convolution, since symmetric nonincreasing densities are mixtures of uniform densities on centered intervals and the convolution of two such uniforms has this shape. The probability of landing in the centered interval after a translation is therefore nonincreasing in the absolute translation. Truncating a single symmetric summand reduces its absolute value in stochastic order. Apply this argument one summand at a time.

Without truncation $S_j$ is Cauchy of scale $2-a_j$, by the characteristic function $\exp(-|t|)$ of a standard Cauchy variable. Hence

$$
 \Pr(|S_j|<m\mid J=j,M=m)
 \ge \frac2\pi\arctan\frac{m}{2-a_j}
 \ge \frac2\pi\arctan\frac m2 .
$$

It remains to show that $\mathbb E\arctan(M/2)>\pi/6$.

## A bound on the maximum

Write $b=2/\pi$ and $F(u)=1-b\arctan u$ for $u\ge0$. We use

$$
 F(u)\le\frac1{1+bu}\quad(u\ge0),\qquad
 F(u)\le e^{-bu}\quad(0\le u\le1/b).
$$

For the first bound, $\arctan u-u/(1+bu)$ vanishes at zero, tends to zero at infinity and has derivative of sign $2b-(1-b^2)u$ for $u>0$. For the second bound differentiate $e^{bu}F(u)$. Its derivative has the sign of $\sin^2\theta-2\theta/\pi$ where $\theta=\arctan u$. This difference is nonpositive up to $\pi/4$ and nonnegative afterwards, by convexity and then concavity of $\sin^2\theta$. It suffices to check the endpoints $0,1/b$. At the latter,

$$
 F(1/b)=b\arctan b\le b^2-b^4/3+b^6/5<0.365<e^{-1},
$$

using $b<100/157$ and $e<2.72$.

For $s>0$, independence gives $\Pr(M\le 1/s)=\prod_{j\in N}F(a_js)$. If all $a_js\le1/b$, the product is at most $e^{-bs}$. In particular this applies to $s\le1$. Also $e^{-bs}\le b/s$ since $1/(be)<b$. Otherwise take $u=a_js>1/b$. Here $F(u)=b\arctan(1/u)\le b/u$. The product of the other factors is at most $1/(1+b(s-u))$ by the first bound. Since $bu>1$, the full product is at most $b/s$. Thus

$$
 \Pr(M>t)\ge
 \begin{cases}
 1-bt & 0<t<1,\\
 b/t-b^2/(2t^2)&t\ge1.
 \end{cases}
$$

For the second line use $1-e^{-v}\ge v-v^2/2$. Integrating gives

$$
\begin{aligned}
 \mathbb E\arctan(M/2)
 &=\int_0^\infty\frac{\Pr(M>2x)}{1+x^2}\,dx\\
 &\ge \arctan(1/2)-b\log(5/4)+\frac b4\log5
      -\frac{b^2}8\big(2-\pi/2+\arctan(1/2)\big)\\
 &>0.529>\pi/6 .
\end{aligned}
$$

For the last line use $0.463<\arctan(1/2)<0.464$, $0.636<b<0.637$, $\log(5/4)<0.224$, $\log5>1.60$ and $3.14<\pi<22/7$. The inverse tangent and first logarithm bounds follow from their alternating series. The first four terms of $2\sum_{k\ge0}(2/3)^{2k+1}/(2k+1)$ suffice for $\log5$.

## From a crossing to a common point

Let $K_1,\ldots,K_r$ be the convex hulls of all the selections. If their intersection is empty, the compact convex product $\prod_j K_j$ is disjoint from the diagonal subspace. Strict separation gives affine functions $f_j$ with $\sum_j f_j=0$ identically and $f_j>0$ on $K_j$. Indeed, the separating linear functional has coefficients $v_j$ summing to zero. Orient it so the sum of the minima of $\langle v_j,x\rangle$ on $K_j$ is positive. Subtract each minimum from its own linear form and add the average of the minima to each form.

In each block take the vectors $(f_1(x),\ldots,f_r(x))$ at its points $x$. Every coordinate is positive somewhere because every selection visits the block. The affine function $\sum_j C_j f_j$ therefore assumes both signs within that block with probability greater than $1/6$. The expected number of such blocks exceeds $q$. Each contributes at least one distinct sign change, a contradiction.

For a curve meeting every hyperplane in at most $d$ points, the sign bound holds with $q=d$ by continuity. Given $6d+1$ points in order on the curve, use the $6d$ gaps. For any finite family of sets meeting every gap, form a block from each left endpoint and one point from each set in the following open gap, written in order. Repetitions cause no problem. Each set and the original point set contain a selection. To pass to all sets, first restrict to finite selections from the open gaps. Their hulls are compact and have the finite intersection property inside the original hull. For the alternating partition use $6d$ consecutive blocks of $r$ points, one per color. Order-type homogeneity gives the sign bound, as in the [earlier proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md).

If citing this refinement, please credit OpenAI Codex and [Cinna Davis](https://itsdavis.com/) and cite the earlier Cauchy argument.
