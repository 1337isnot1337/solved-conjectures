# Three blocks per sign change suffice for interleaving

OpenAI Codex and Cinna Davis · 27 December 2026

**Theorem.** Let $q\ge1$ be an integer and let $x_1,\ldots,x_n$ be a sequence in $\mathbb R^d$. Suppose that every affine function on this sequence changes sign at most $q$ times after zeros are deleted. Divide the sequence into at least $3q$ nonempty consecutive blocks. The convex hulls of all selections of one point per block have a common point.

The [earlier proof by Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) gives a linear bound by Cauchy projections, with 24 ordered rainbow blocks per dimension. The [interleaving paper](https://github.com/1337isnot1337/solved-conjectures/blob/87054de623edf43c5700a3104e4606138b73316b/research/interleaving-convex-curves/PROOF.md) gives constant 13, and a [subsequent estimate](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) gives six. Here we count every change of sign inside each block. This leads to a comparison with a path of vectors in three dimensions whose endpoints have opposite signs under a random projection with probability $1/3$.

## Comparing two projections

For nonzero vectors $u,v$ of the same dimension let
$$
 D(u,v)=\Pr(\langle C,u\rangle\langle C,v\rangle\lt0),
$$
where the coordinates of $C$ are independent standard Cauchy variables. A nonzero linear combination of them has a continuous distribution. For three vectors the triangle inequality for $D$ follows by using the same $C$ in the three comparisons.

Suppose $u,v\in\mathbb R^r$ each have coordinate sum zero and $\ell^1$ norm two. Write $u=u^+-u^-$ and $v=v^+-v^-$ for their coordinatewise positive and negative parts. Each of the four parts has coordinate sum one. For a set $S\subseteq\{1,\ldots,r\}$ let

$$
 a=\sum_{j\in S}u^-_j,\qquad b=\sum_{j\in S}v^-_j,\qquad
 h(t)=(1,-t,-(1-t)).
$$

**Comparison.** We have $D(u,v)\ge D(h(a),h(b))$, strictly if $u^+\ne v^+$.

For $s,t>0$ the identity $|s\alpha-t\beta|=|s\alpha^+-t\beta^+|+|s\alpha^--t\beta^-|$ holds for every pair of real numbers. Thus

$$
\begin{aligned}
 \|su-tv\|_1
 &=\|su^+-tv^+\|_1+\|su^--tv^-\|_1\\
 &\ge |s-t|+|sa-tb|+|s(1-a)-t(1-b)|\\
 &=\|s h(a)-t h(b)\|_1 .
\end{aligned}
$$

We summed the positive parts over all coordinates and the negative parts separately over $S$ and its complement. If $u^+\ne v^+$, the first part alone gives strict inequality at $s=t=1$. In the other direction the triangle inequality gives

$$
 \|su+tv\|_1\le 2(s+t)=\|s h(a)+t h(b)\|_1 .
$$

To translate these inequalities into probabilities, put $X=\langle C,u\rangle$, $Y=\langle C,v\rangle$. For $\varepsilon>0$ use

$$
 L_\varepsilon(x)=\frac2\pi\arctan(x/\varepsilon)
 =\frac2\pi\int_0^\infty e^{-\varepsilon s}\frac{\sin(sx)}s\,ds .
$$

The last identity follows by differentiation in $x$ and evaluation at zero. The characteristic function of each coordinate of $C$ is $e^{-|s|}$. The product formula for two sines therefore gives

$$
 \mathbb E[L_\varepsilon(X)L_\varepsilon(Y)]
 =\frac2{\pi^2}\int_0^\infty\int_0^\infty
 \frac{e^{-\varepsilon(s+t)}}{st}
 \left(e^{-\|su-tv\|_1}-e^{-\|su+tv\|_1}\right)\,ds\,dt .
$$

Indeed $\mathbb E\sin^2(sX)=(1-e^{-2s\|u\|_1})/2\le s\|u\|_1$. Cauchy–Schwarz gives $\mathbb E|\sin(sX)\sin(tY)|\le2\sqrt{st}$, which suffices for Fubini with the damping factor.

The two norm inequalities bound this integral above by the one for $h(a),h(b)$. When $u^+\ne v^+$ there is a strictly positive difference on a closed rectangle of positive area about $(1,1)$, uniformly for $0\lt\varepsilon\le1$, by continuity. The difference has the same weak sign everywhere else. As $\varepsilon$ decreases to zero the expectation on the left tends to $1-2D(u,v)$ by bounded convergence. Applying this also to the three-dimensional pair proves the comparison including strictness.

## A path inside a block

Let $y_1,\ldots,y_m$ be nonzero vectors of coordinate sum zero in $\mathbb R^r$. Assume that each coordinate is strictly positive somewhere along the path. Normalize each vector to have $\ell^1$ norm two. For each coordinate $j$ choose an index $\tau_j$ with $y_{\tau_j,j}>0$. Put

$$
 S_i=\{j:\tau_j\ge i\},\qquad p_i=\sum_{j\in S_i}(y_i)^-_j.
$$

Then $p_1=1$ and $p_m=0$. Crucially, $p_i$ is unchanged if we use $S_{i+1}$ in its definition, since the discarded coordinates are positive at $i$. Apply the comparison to the pair $y_i,y_{i+1}$ with this common set $S_{i+1}$. Some adjacent pair has distinct normalized positive parts. Otherwise a negative coordinate of the first vector could never become positive. Hence

$$
 \sum_{i=1}^{m-1}D(y_i,y_{i+1})
 >
 \sum_{i=1}^{m-1}D(h(p_i),h(p_{i+1}))
 \ge D(h(1),h(0))=\frac13 .
$$

The last equality holds because $C_1-C_2$ and $C_1-C_3$ have opposite signs exactly when $C_1$ is the middle of three independent identically distributed continuous variables.

Thus the expected number of sign changes in one block is greater than $1/3$. The constant in this expectation is sharp. With two vectors $(1,-1-\eta,\eta)$ and $(1,\eta,-1-\eta)$, where $\eta>0$, the expectation tends to $1/3$ as $\eta$ decreases to zero by bounded convergence. This example says nothing about sharpness of the geometric theorem.

## Proof of the theorem

Index the hulls of all selections by $K_1,\ldots,K_r$. Suppose their intersection is empty. The compact convex product $\prod_j K_j$ is then disjoint from the diagonal subspace. A strict separating linear functional has coefficients $v_j\in\mathbb R^d$ summing to zero. Orient it so that $\sum_j m_j>0$ for $m_j=\min_{x\in K_j}\langle v_j,x\rangle$. Then

$$
 f_j(x)=\langle v_j,x\rangle-m_j+\frac1r\sum_{\ell=1}^r m_\ell
$$

are strictly positive on the respective hulls and $\sum_j f_j=0$ identically.

In each block take the vectors $(f_1(x),\ldots,f_r(x))$ in order and delete any zero vectors. Each coordinate is positive somewhere, since every selection visits the block. Almost surely the affine function $\sum_j C_j f_j$ is nonzero on every remaining point of this finite sequence. The expected number of sign changes internal to each block exceeds $1/3$. Internal changes in different blocks are distinct. Linearity of expectation now gives more than $q$ sign changes on average, contrary to the hypothesis.

## Consequences

* In the interleaving question following Lemma 2.2 of [Alon, Kaplan, Nivasch, Sharir and Smorodinsky](https://doi.org/10.1145/1455248.1455252), $3d+1$ points suffice. Take these points in order on a continuous injective curve meeting each hyperplane at most $d$ times. For every choice of one point in each open gap consider its finite hull. To intersect finitely many such hulls with the hull of the original points, use one block per gap. List its left endpoint and then the chosen points in order, allowing repetitions. Continuity gives the sign bound $q=d$. The theorem gives a common point. Compactness of the original hull now gives a common point for all choices, and hence for every set meeting every gap.
* For [Roldán-Pensado's Question 3](https://arxiv.org/pdf/2612.40327#page=9) this gives $c_0(d,r)\le3dr$. Take $3d$ consecutive blocks of $r$ points. Each cyclic color class is a selection. In an order-type homogeneous sequence, every increasing $(d+1)$-tuple has a nonzero affine determinant of the same sign. On any $d+2$ ordered points the signed maximal minors of the lifted columns $(1,x)$ therefore give an affine dependence with strictly alternating coefficients. An affine function with more than $d$ sign changes would have alternating strict signs on some $d+2$ such points, contradicting this dependence.

If citing this bound, please credit OpenAI Codex and [Cinna Davis](https://itsdavis.com/) and cite the preceding Cauchy argument by Infinilux.
