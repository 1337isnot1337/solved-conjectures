# Five blocks per sign change suffice

OpenAI Codex and Cinna Davis · 27 December 2026

The [earlier proof by Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) gives a linear bound by using independent Cauchy variables. The [interleaving paper](https://github.com/1337isnot1337/solved-conjectures/blob/87054de623edf43c5700a3104e4606138b73316b/research/interleaving-convex-curves/PROOF.md) gives constant 13. We improve the estimate in the [six-block argument](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) by splitting each of the negative contributions into many independent pieces. This is a quantitative refinement. We leave the best constant open.

**Claim.** Suppose a finite sequence of points in $\mathbb R^d$ has at most $q$ sign changes for every affine function, ignoring zeros, where $q\ge 1$ is an integer. Divide the sequence into $5q$ nonempty consecutive blocks. The convex hulls of all selections of one point per block have a common point.

In particular $5d+1$ points suffice in the question about interleaving on convex curves in [Alon, Kaplan, Nivasch, Sharir and Smorodinsky](https://doi.org/10.1145/1455248.1455252). We also get $c_0(d,r)\le 5dr$ in [Roldán-Pensado's Question 3](https://arxiv.org/pdf/2612.40327#page=9).

## The crossing estimate

Let $Y$ be a finite family in $\mathbb R^r$ with $r\ge2$. Each member has coordinate sum zero, and for each coordinate there is some member positive in that coordinate. Write $C$ for a vector of independent standard Cauchy variables. We show

$$
 p:=\Pr\left(\min_{z\in Y}\langle C,z\rangle\lt 0\lt\max_{z\in Y}\langle C,z\rangle\right)>1/5.
$$

Fix a nonzero $y\in Y$ and rescale it by a positive factor to have $\|y\|_1=2$. The positive coordinates sum to one. For $j\in N:=\{j:y_j\lt0\}$ put $a_j=-y_j$, so $\sum_{j\in N}a_j=1$. Fix any positive integer $k$. For each $j\in N$ realize $C_j$ as $k^{-1}\sum_{i=1}^k X_{ji}$ with all the $X_{ji}$ standard Cauchy and independent of one another and of the coordinates outside $N$. This leaves the joint law of $C$ unchanged by the characteristic function $\exp(-|t|)$. In every scalar product use the same realization.

Put $w_{ji}=a_j/k$. Let $M$ be the largest of the absolute values $w_{ji}|X_{ji}|$ and $J$ its almost surely unique index. If $J=(j,i)$, write

$$
 \langle C,y\rangle=A-B-w_{ji}X_{ji},\qquad
 A=\sum_{y_l>0}y_l C_l,\qquad B=\sum_{(h,s)\ne J,\ h\in N}w_{hs}X_{hs}.
$$

The variable $A$ is standard Cauchy and independent of the negative contributions. Given the magnitudes of the negative contributions, all signs other than the winning sign, and all coordinates outside $N$, the winning sign is fair. If $|A-B|\lt M$, the scalar product with $y$ has sign opposite to $X_{ji}$. For a fixed $z\in Y$ with $z_j>0$, the scalar product with $z$ is strictly larger at the positive sign than at the negative sign. Hence at least one of these choices gives it the same strict sign as $X_{ji}$. Thus

$$
 p\ge\tfrac12\Pr(|A-B|\lt M).
$$

Given $J$ and $M=m$, the other pieces in $B$ are independent, each restricted to absolute value at most $m$. This follows by factoring the joint density at the winning magnitude, since the only restrictions on the others are the separate bounds. Put $b=2/\pi$. For a single piece $wX$ with $w>0$, direct integration gives

$$
 \mathbb E[(wX)^2\mid |wX|\le m]
 =\frac{wm}{\arctan(m/w)}-w^2\le bwm .
$$

Indeed $1/\arctan x-1/x$ is increasing to $b$ on the positive axis. Its derivative is nonnegative because $\arctan x\ge x/\sqrt{1+x^2}$, which is $\theta\ge\sin\theta$ at $\theta=\arctan x$. The truncated pieces are centered and their weights sum to at most one, so $\mathbb E[B^2\mid J,M=m]\le bm$.

For $u\ge0$ put

$$
 g_m(u)=\Pr(|A-\sqrt u|\lt m)
 =\frac{\arctan(m-\sqrt u)+\arctan(m+\sqrt u)}{\pi}.
$$

The derivative for $u>0$ satisfies

$$
 g'_m(u)=-\frac{bm}{(1+u-m^2)^2+4m^2}\ge-\frac b{4m}.
$$

Consequently $\Pr(|A-B|\lt M\mid J,M=m)\ge b\arctan m-b^2/4$ by symmetry and independence of $A$. In particular, for every $k$,

$$
 p\ge \frac1\pi\mathbb E\arctan M-\frac{1}{2\pi^2}.
$$

## Passing to small pieces

For every $x>0$,

$$
 \Pr(M\le 1/x)=\prod_{j\in N}\big(1-b\arctan(a_j x/k)\big)^k
 \longrightarrow e^{-bx}
$$

since the $a_j$ sum to one. Apply dominated convergence to the integral of $\Pr(M>t)/(1+t^2)$ over $t>0$, then substitute $t=1/x$. As $p$ is independent of $k$ we obtain

$$
 p\ge \frac12-\frac1{2\pi^2}-\frac1\pi\int_0^\infty\frac{e^{-bx}}{1+x^2}\,dx.
$$

Here is a rational check that the integral is less than $0.782$. Set $a=0.6366\lt b$. On $[0,4]$ bound the exponential from above by the Taylor polynomial of degree eight for $e^{-a x}$ at zero. On $[4,\infty)$ use $e^{-a x}/17$ for the whole integrand. Writing $I_j=\int_0^4 x^j/(1+x^2)\,dx$, we have

$$
 I_0=\arctan4,\qquad I_1=\tfrac12\log17,\qquad I_j=\frac{4^{j-1}}{j-1}-I_{j-2}\quad(j\ge2).
$$

The intervals $1.32581\lt I_0\lt1.32582$ and $1.41660\lt I_1\lt1.41661$ give, by the recurrence,

$$
 \sum_{j=0}^8\frac{(-a)^jI_j}{j!}\lt0.77387,\qquad
 \frac{e^{-4a}}{17a}\lt\frac{0.079}{17a}\lt0.00731.
$$

For the first interval use $\arctan4=\pi/2-\arctan(1/4)$, the alternating series through degree nine with its next-term bound, and $3.1415926\lt\pi\lt3.1415927$. For the second, use $\log17=4\log2+\log(17/16)$ and $\log((1+t)/(1-t))=2\sum_{j\ge0}t^{2j+1}/(2j+1)$ at $t=1/3,1/33$, keeping six terms each and bounding the rest by a geometric series. For the exponential use $\sum_{j=0}^8 (4a)^j/j!>1000/79$. Thus

$$
 p>\frac12-\frac1{2(3.1415)^2}-\frac{0.782}{3.1415}>0.2004.
$$

## Application

If the hulls of the selections had no common point, their compact product would be strictly separable from the diagonal. Index the hulls by $j$. The separating linear functional has vector coefficients summing to zero, and we choose the sign so the sum of its coordinatewise minima on the hulls is positive. Subtract each minimum from the corresponding linear form and add the average of the minima. This gives affine functions $f_j$ with $\sum_j f_j=0$ and $f_j$ strictly positive on the corresponding hull.

In a block, the vectors $(f_j(x))_j$ at its points satisfy the conditions on $Y$. If there is just one selection the conclusion is immediate. Otherwise $\sum_j C_j f_j$ takes both signs within each given block with probability greater than $1/5$. The expected number of these blocks exceeds $q$, while every such block requires its own sign change. This proves the claim.

For the convex curve, take one block per gap, using the left endpoint and the points chosen in the open gap by each of finitely many interleaving sets. The hull of the original points is compact, so the finite intersection property gives the conclusion for all finite selections in these gaps and hence all interleaving sets. For the alternating partition take $5d$ successive blocks of $r$ points. Each color is a selection. The sign bound $q=d$ in the two applications follows respectively by continuity and by the alternating signs of the affine dependence on any $d+2$ ordered points, as detailed in the [six-block reading record](https://github.com/1337isnot1337/solved-conjectures/blob/fbcba10d594d7be045b14cdacef440a49b7bd013/research/interleaving-convex-curves/SIX-REVIEW.md).

If citing the estimate, please credit OpenAI Codex and [Cinna Davis](https://itsdavis.com/) and cite the earlier argument by Infinilux.
