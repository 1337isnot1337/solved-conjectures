# Interleaving sets on convex curves: linearly many points are enough

**Prior work (noted 27 December 2026).** The repository [xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) of Infinilux answered Question 3 of Roldán-Pensado on 26 December 2026, before this text, with the constants [257](https://github.com/Infinilux/xiaoti-kuangzuo/blob/254d3696dbd8b97a4caaf311e5c5c1a428abce83/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md), then [128](https://github.com/Infinilux/xiaoti-kuangzuo/blob/713210879cbc65c9f8e9246b5df271d1c795556a/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md), then [24](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md). The version with constant 24 proves the statement of Theorem 3 for order-type homogeneous sequences with $`24d`$ blocks, by the same method of Cauchy coefficients. The linear bound in Theorem 1 follows from it with $`j=24d+1`$, as the [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/REVIEW.md#earlier-answer) shows. The constant 13 and Theorem 2 are not in that text.

## Result

A *convex curve* here is a continuous injective curve $`\gamma:T\to\mathbb R^d`$ on an interval $`T\subseteq\mathbb R`$ such that every hyperplane contains at most $`d`$ points of it. The moment curve $`(t,t^2,\dots,t^d)`$ is the standard example. Points of the curve are ordered by their parameters. Two finite sets $`A,B`$ on the curve are *interleaving* if there is a point of $`B`$ strictly between any two points of $`A`$ and a point of $`A`$ strictly between any two points of $`B`$.

Alon, Kaplan, Nivasch, Sharir and Smorodinsky proved the following with $`j=(d^2+d+2)/2`$ for even $`d`$ and $`j=(d^2+1)/2`$ for odd $`d`$ ([Weak ε-nets and interval chains](https://doi.org/10.1145/1455248.1455252), Lemma 2.2). For every set $`A`$ of $`j`$ points on the moment curve there is a point $`x\in\mathop{\mathrm{conv}}A`$ that lies in $`\mathop{\mathrm{conv}}B`$ for every $`B`$ interleaving with $`A`$ (of size $`j`$ or $`j+1`$, according to the parity of $`d`$). In Section 5 they ask: “does $`j`$ really have to be quadratic in $`d`$ in Lemma 2.2?”

**Theorem 1.** For every $`d\ge1`$, $`j=13d+1`$ is enough. Let $`\gamma`$ be a convex curve in $`\mathbb R^d`$ and let $`A`$ be a set of $`13d+1`$ points on it. There is a point $`x\in\mathop{\mathrm{conv}}A`$ that lies in $`\mathop{\mathrm{conv}}B`$ for every set $`B`$ of points on $`\gamma`$ that has a point in each of the $`13d`$ open arcs between consecutive points of $`A`$. In particular this holds for every $`B`$ that is interleaving with $`A`$, whatever its size.

**Theorem 2.** Linear order is optimal. For every $`d\ge1`$ there is a set $`A`$ of $`\lfloor 3d/2\rfloor-1`$ points on the moment curve and there are three sets $`B_1,B_2,B_3`$, each with a point in every one of the $`\lfloor 3d/2\rfloor`$ open arcs into which $`A`$ cuts the curve, such that $`\mathop{\mathrm{conv}}B_1\cap\mathop{\mathrm{conv}}B_2\cap\mathop{\mathrm{conv}}B_3=\varnothing`$.

The sets $`B_i`$ of Theorem 2 can be taken with exactly one point in each arc, and then they are interleaving with $`A`$. They have $`j+1`$ points, where $`j=|A|`$. For $`d\ge2`$ we can drop the leftmost point of each $`B_i`$. This leaves interleaving sets of size $`j`$ with smaller convex hulls. So the statement of Lemma 2.2 fails for $`j=\lfloor3d/2\rfloor-1`$, whichever of the two sizes is prescribed.

Theorem 1 follows from a statement about blocks. A finite sequence $`x_1,\dots,x_n`$ of points in $`\mathbb R^d`$ has *order* at most $`q`$ if for every affine function $`f`$ the sequence $`f(x_1),\dots,f(x_n)`$, with zeros left out, changes sign at most $`q`$ times.

**Theorem 3.** Let $`q\ge1`$ and let $`x_1,\dots,x_n`$ be a sequence of order at most $`q`$, divided into $`m`$ consecutive blocks. If $`m\ge13q`$, then the sets $`\mathop{\mathrm{conv}}\{x_i:i\in B\}`$, over all $`B\subseteq\{1,\dots,n\}`$ that contain an index from every block, have a common point.

Two consequences are given in Section 4: smaller weak $`\varepsilon`$-nets for points on convex curves, and a positive answer to a question of Roldán-Pensado on alternating Tverberg partitions.

## 1. A lemma on random sign changes

Let $`c=(c_1,\dots,c_r)`$ have independent standard Cauchy coordinates, with density $`\frac1{\pi(1+s^2)}`$. We use two facts. For $`a\in\mathbb R^r`$ the sum $`\langle c,a\rangle`$ is distributed as $`\|a\|_1c_1`$. For $`\sigma,t>0`$ we have $`P(|\sigma c_1|>t)=\frac2\pi\arctan\frac\sigma t\le\frac{2\sigma}{\pi t}`$.

**Lemma.** Let $`r\ge1`$ and let $`Y`$ be a finite nonempty set of vectors in $`\mathbb R^r`$. Suppose that $`y_1+\dots+y_r=0`$ for each $`y\in Y`$, and that for each $`j\in\{1,\dots,r\}`$ some $`y\in Y`$ has $`y_j>0`$. Let $`E`$ be the event that $`\langle c,y\rangle>0`$ for some $`y\in Y`$ and $`\langle c,y\rangle<0`$ for some $`y\in Y`$. Then

```math
P(E)\ge\delta:=\frac1\pi\Bigl(\arctan\frac\pi6-\frac3\pi\ln\Bigl(1+\frac{\pi^2}{36}\Bigr)\Bigr)>0.0798 .
```

*Proof.* Take $`y\in Y`$ with $`y_1>0`$. Scaling $`y`$ by a positive number does not change $`E`$, so let $`\|y\|_1=2`$. Let $`N=\{j:y_j<0\}`$. Since the coordinates of $`y`$ have sum 0,

```math
\sum_{j\in N}|y_j|=1 . \tag{1}
```

*Step 1.* For $`j\in N`$ put

```math
S_j=\sum_{l\ne j}c_ly_l,\qquad M_j=\max_{l\ne j}|c_ly_l|,\qquad R_j=\max(M_j,|S_j|),\qquad A_j=\{|c_jy_j|>M_j\}.
```

The events $`A_j`$ are pairwise disjoint. We claim that

```math
P(E\cap A_j)\ge P\bigl(c_j|y_j|>R_j\bigr). \tag{2}
```

Fix all $`c_l`$ with $`l\ne j`$ and let $`s=c_j`$ vary. Then $`\langle c,y\rangle=S_j-|y_j|s`$ is strictly decreasing in $`s`$, with zero $`s_0=S_j/|y_j|`$. By assumption there is a $`y'\in Y`$ with $`y'_j>0`$. So $`\langle c,y'\rangle`$ is strictly increasing in $`s`$, with some zero $`s_1`$. If $`s>\max(s_0,s_1)`$ or $`s<\min(s_0,s_1)`$, the two numbers have opposite signs and $`E`$ occurs. If $`s_1\le s_0`$, then $`E`$ occurs for all $`s>s_0`$, in particular whenever $`s|y_j|>R_j`$. If $`s_1\ge s_0`$, then $`E`$ occurs for all $`s\lt s_0`$, in particular whenever $`s|y_j|<-R_j`$. In both cases $`A_j`$ occurs as well. The two conditions $`s|y_j|>R_j`$ and $`s|y_j|<-R_j`$ have the same conditional probability, because $`c_j`$ is symmetric and independent of $`R_j`$. This proves (2).

*Step 2.* Let $`t>0`$ and $`j\in N`$. We claim that

```math
P(R_j\le t)\ge1-\frac6{\pi t}. \tag{3}
```

The variable $`S_j`$ is distributed as $`(2-|y_j|)c_1`$, so $`P(|S_j|>t)\le\frac4{\pi t}`$. Next, suppose that $`M_j>t`$ and let $`l\ne j`$ be the smallest index with $`|c_ly_l|>t`$. This index depends only on the absolute values of the coordinates of $`c`$. Given these absolute values and all signs except that of $`c_l`$, the two possible values of $`S_j`$ differ by $`2|c_ly_l|>2t`$, so at most one of them lies in $`[-t,t]`$. The two signs are equally likely. Hence

```math
P(M_j>t,\ |S_j|\le t)\le\tfrac12P(M_j>t)\le\tfrac12\sum_{l\ne j}\frac{2|y_l|}{\pi t}\le\frac2{\pi t},
```

and (3) follows from $`P(R_j>t)=P(|S_j|>t)+P(M_j>t,|S_j|\le t)`$.

*Step 3.* The variable $`c_j|y_j|`$ is independent of $`R_j`$. On $`t>0`$ it has the density $`\frac1\pi\frac{|y_j|}{t^2+y_j^2}\ge\frac{|y_j|}{\pi(1+t^2)}`$, since $`|y_j|\le1`$. By (2) and (3), and then by (1),

```math
P(E)\ge\sum_{j\in N}\int_0^\infty P(R_j\le t)\,\frac{|y_j|}{\pi(1+t^2)}\,dt\ge\frac1\pi\int_{6/\pi}^\infty\Bigl(1-\frac6{\pi t}\Bigr)\frac{dt}{1+t^2}.
```

The integral is elementary, because $`\int_a^\infty\frac{dt}{1+t^2}=\arctan\frac1a`$ and $`\int_a^\infty\frac{dt}{t(1+t^2)}=\frac12\ln(1+a^{-2})`$. Its value is $`\delta`$. With $`x=\pi/6`$ this is $`\frac1\pi\bigl(\arctan x-\frac{\ln(1+x^2)}{2x}\bigr)=\frac16\bigl(\frac12-\frac{x^2}{12}+\frac{x^4}{30}-\frac{x^6}{56}+\cdots\bigr)`$, an alternating series with decreasing terms, and the four terms shown give $`\delta>0.0798`$. ∎

## 2. Proof of Theorem 3

A set that contains an index from every block contains a set with exactly one index from every block, so it is enough to consider these. There are finitely many of them. Call them $`B_1,\dots,B_r`$, and suppose that the sets $`K_i=\mathop{\mathrm{conv}}\{x_l:l\in B_i\}`$ have no common point.

*Separation.* There are affine functions $`f_1,\dots,f_r`$ on $`\mathbb R^d`$ with

```math
f_1+\dots+f_r=0,\qquad f_i>0\ \text{on}\ K_i\quad(1\le i\le r). \tag{4}
```

Indeed, the compact convex set $`K_1\times\dots\times K_r`$ is disjoint from the linear subspace $`\{(z,\dots,z):z\in\mathbb R^d\}`$ of $`(\mathbb R^d)^r`$. So there are linear functions $`g_i`$ with $`\sum_ig_i=0`$ and $`\sum_ig_i(z_i)>0`$ for all $`z_i\in K_i`$. Let $`\mu_i=\min_{K_i}g_i`$ and $`\mu=\sum_i\mu_i>0`$. The functions $`f_i=g_i-\mu_i+\mu/r`$ satisfy (4).

*Random combination.* Let $`c`$ be as in Section 1 and put $`f_c=\sum_ic_if_i`$. For the $`k`$-th block let $`l_{ik}`$ be the index of $`B_i`$ in this block, let

```math
y_{ik}=\bigl(f_1(x_{l_{ik}}),\dots,f_r(x_{l_{ik}})\bigr)\in\mathbb R^r,
```

and let $`Y_k=\{y_{1k},\dots,y_{rk}\}`$. By (4) the coordinates of each $`y_{ik}`$ have sum 0, and the $`i`$-th coordinate of $`y_{ik}`$ is positive. So the Lemma applies to $`Y_k`$. Since $`\langle c,y_{ik}\rangle=f_c(x_{l_{ik}})`$, with probability at least $`\delta`$ the function $`f_c`$ takes a positive and a negative value on the $`k`$-th block. In that case the sequence $`f_c(x_1),\dots,f_c(x_n)`$ has a sign change between two indices of this block. Sign changes for different blocks are different. So the expected number of sign changes is at least $`m\delta`$. It is at most $`q`$, because $`f_c`$ is affine. This gives $`m\le q/\delta<12.54\,q`$, against $`m\ge13q`$. ∎

## 3. Proofs of Theorems 1 and 2

*Proof of Theorem 1.* Let $`\gamma`$ be a convex curve and let $`f`$ be an affine function on $`\mathbb R^d`$. If $`f`$ is not constant, then $`f\circ\gamma`$ has at most $`d`$ zeros. As $`f\circ\gamma`$ is continuous, it changes sign at most $`d`$ times. So every finite sequence of points in order along $`\gamma`$ has order at most $`d`$. Repeated points do no harm.

Let $`A=\{\gamma(a_1),\dots,\gamma(a_j)\}`$ with $`a_1<\dots\lt a_j`$ and $`j=13d+1`$. A set $`B`$ interleaving with $`A`$ has a point in each of the $`13d`$ arcs $`\gamma((a_k,a_{k+1}))`$. So it is enough to find a point $`x\in\mathop{\mathrm{conv}}A`$ that lies in $`\mathop{\mathrm{conv}}B`$ for every set $`B`$ with exactly one point in each of these arcs. Let $`\mathcal B`$ be the family of these sets. Given finitely many members of $`\mathcal B`$, list all their points in order along $`\gamma`$. The points on the $`k`$-th arc form the $`k`$-th block. By Theorem 3 with $`q=d`$ the convex hulls of these members have a common point. All the sets $`\mathop{\mathrm{conv}}B`$ are compact, so all of them, for $`B\in\mathcal B`$, have a common point $`x`$. Finally let $`B_\varepsilon=\{\gamma(a_k+\varepsilon):1\le k\le13d\}`$. Then $`x\in\mathop{\mathrm{conv}}B_\varepsilon`$ for all small $`\varepsilon>0`$. For $`\varepsilon\to0`$ we get $`x\in\mathop{\mathrm{conv}}A`$. ∎

*Proof of Theorem 2.* Let $`m=\lfloor3d/2\rfloor`$. We use the parameter $`u=-\cot\theta`$, which increases from $`-\infty`$ to $`\infty`$ for $`0<\theta<\pi`$. For $`i=1,2,3`$ let

```math
F_i(u)=-\mathop{\mathrm{Re}}\bigl(e^{-2\pi\sqrt{-1}\,i/3}(-u+\sqrt{-1})^d\bigr)=-\frac{\cos(d\theta-2\pi i/3)}{\sin^d\theta},
```

because $`-u+\sqrt{-1}=e^{\sqrt{-1}\,\theta}/\sin\theta`$. These are polynomials in $`u`$ of degree at most $`d`$ with $`F_1+F_2+F_3=0`$. So $`F_i(u)=f_i(u,u^2,\dots,u^d)`$ with affine functions $`f_i`$ of sum 0. For $`k=0,\dots,m-1`$ let $`J_k`$ be the open interval $`2\pi k<3d\theta<2\pi(k+1)`$. It is contained in $`(0,\pi)`$. As $`\theta`$ tends to the left or right end of $`J_k`$, the value of $`\cos(d\theta-2\pi i/3)`$ tends to $`\cos\frac{2\pi(k-i)}3`$ or $`\cos\frac{2\pi(k+1-i)}3`$. At least one of these two numbers is $`-\frac12`$. So each $`J_k`$ contains a $`\theta`$ with $`F_i>0`$. Let $`B_i`$ consist of one such point for each $`k`$, and let $`A`$ consist of the points of the moment curve at the $`m-1`$ common ends of $`J_{k-1}`$ and $`J_k`$, $`1\le k\le m-1`$. Then $`f_i>0`$ on $`\mathop{\mathrm{conv}}B_i`$. A common point of the three hulls would give $`0=f_1+f_2+f_3>0`$. ∎

The construction with three rotated copies of $`\mathop{\mathrm{Re}}(-u+\sqrt{-1})^d`$ is the one used for three sets in [arXiv:2612.40327](https://arxiv.org/abs/2612.40327), Section 3.1.

## 4. Consequences

**Weak nets.** A weak $`\frac1r`$-net for a finite set $`S\subset\mathbb R^d`$ is a set that meets $`\mathop{\mathrm{conv}}S'`$ for every $`S'\subseteq S`$ with $`|S'|\ge|S|/r`$. Let $`\alpha`$ be the inverse Ackermann function. For real $`r\ge1`$ we use $`\alpha(r)=\alpha(\lceil r\rceil)`$. The proof of Theorem 1.2 in the paper of Alon et al. uses the number $`j`$ only through Lemma 2.2. We state what it gives with Theorem 1.

**Corollary 4.** Let $`d\ge2`$ be fixed, let $`J=13d+1`$ and $`s=\lfloor(J-2)/2\rfloor\le\frac{13d}2`$. For every real $`r\ge1`$, every nonempty finite set on a convex curve in $`\mathbb R^d`$ has a weak $`\frac1r`$-net of size $`r\cdot2^{O(\alpha(r)^s\log\alpha(r))}`$.

The earlier bound has the same form with $`s=\lfloor(j'-2)/2\rfloor`$, where $`j'=(d^2+d)/2`$ for even $`d`$ and $`j'=(d^2+1)/2`$ for odd $`d`$. So its degree in $`\alpha(r)`$ is about $`d^2/4`$. In the other direction, Bukh, Matoušek and Nivasch ([Lower bounds for weak epsilon-nets and stair-convexity](https://arxiv.org/abs/0812.5039), Theorem 1.6 and Lemma 4.1) found for every $`d\ge3`$ finite sets on convex curves in $`\mathbb R^d`$ for which every weak $`\frac1r`$-net has at least $`r\cdot2^{(1-o(1))\alpha(r)^t/t!}`$ points, $`t=\lfloor d/2\rfloor-1`$, with a further factor $`\log_2\alpha(r)`$ in the exponent for odd $`d`$. So the best possible degree in $`\alpha(r)`$ grows linearly with $`d`$.

*Proof.* This is the reduction of Alon et al., Lemma 2.3 and Theorem 1.2, with Theorem 1 in place of their Lemma 2.2. A $`J`$-tuple of integers $`p_1<\dots\lt p_J`$ stabs a chain $`I_1,\dots,I_k`$ of consecutive disjoint nonempty intervals of integers if its members lie in different intervals. Let $`z_k^{(J)}(N)`$ be the smallest number of $`J`$-tuples that stab all such chains of length $`k`$ in $`[1,N]`$. By their Theorem 1.5 there are a constant $`c=c(J)`$ and numbers $`P(m)=2^{O(m^s\log m)}`$ with

```math
z_{P(m)}^{(J)}(N)\le c\,N\alpha_m(N)\qquad(m\ge2,\ N\ge1).
```

Here $`\alpha_2(x)=\lceil\log_2x\rceil`$ and $`\alpha_k(x)=1+\alpha_k(\alpha_{k-1}(x))`$ for $`x>1`$, and $`\alpha(x)`$ is the least $`k`$ with $`\alpha_k(x)\le3`$.

Let $`r`$ be large, $`m=\alpha(r)`$, $`P=P(m)`$ and $`\ell=\lceil2r(1+P)\rceil`$. If $`|S|<\ell`$, then $`S`$ is a net of size less than $`\ell`$. Otherwise divide $`S`$, in the order of the curve, into $`\ell`$ consecutive blocks of at most $`\lceil|S|/\ell\rceil\le2|S|/\ell`$ points, and choose separators $`\gamma(u_1),\dots,\gamma(u_{\ell-1})`$ between them. For each tuple $`p`$ of an optimal family for $`z_P^{(J)}(\ell-1)`$ take the point $`x(p)`$ of Theorem 1 for $`A=\{\gamma(u_{p_1}),\dots,\gamma(u_{p_J})\}`$. Let $`S'\subseteq S`$ have at least $`|S|/r`$ points. It meets at least $`\ell/(2r)\ge P+1`$ blocks. Choose $`P+1`$ of them. The separators between consecutive chosen blocks form a chain of length $`P`$. Some $`p`$ in the family stabs it. Then $`S'`$ has a point in each open arc between consecutive points of $`A`$, so $`x(p)\in\mathop{\mathrm{conv}}S'`$. The points $`x(p)`$ thus form a weak $`\frac1r`$-net with at most $`c\,\ell\,\alpha_m(\ell)`$ points.

For large $`r`$ we have $`m\ge3`$ and $`\alpha_{m-1}(\ell)\le\lceil\log_2\ell\rceil\le r`$. Hence $`\alpha_m(\ell)\le1+\alpha_m(r)\le4`$, and the net has at most $`4c\ell=r\cdot2^{O(\alpha(r)^s\log\alpha(r))}`$ points. For bounded $`r`$ the number of points is bounded, because a net for a larger $`r`$ can be used. ∎

**Alternating Tverberg partitions.** Call points $`x_1,\dots,x_n\in\mathbb R^d`$ *order-type homogeneous* if all $`(d+1)`$-tuples $`(x_{i_1},\dots,x_{i_{d+1}})`$ with $`i_1<\dots\lt i_{d+1}`$ have the same nonzero orientation. For $`r\ge2`$ let $`c_0(d,r)`$ be the smallest $`n`$ such that for all such sequences of length $`n`$ the convex hulls of the $`r`$ sets $`\{x_i:i\equiv j\pmod r\}`$ have a common point. With $`c_t(d,r)`$ this is required after the removal of any $`t`$ points. The problem of finding $`c_0(d,r)`$ was posed by García-Colín, Raggi and Roldán-Pensado ([arXiv:1606.01559](https://arxiv.org/abs/1606.01559), Problem 3.3). The known upper bounds have order $`\min(dr^2,d^2r)`$. Roldán-Pensado asked whether $`c_0(d,r)\le Cdr`$ for an absolute constant $`C`$ ([arXiv:2612.40327](https://arxiv.org/abs/2612.40327), Question 3).

An earlier positive answer is in the [text](https://github.com/Infinilux/xiaoti-kuangzuo/blob/254d3696dbd8b97a4caaf311e5c5c1a428abce83/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) named at the top of this page. Our constant is smaller.

**Corollary 5.** $`c_0(d,r)\le13dr`$ and $`c_t(d,r)\le r(t+13d)`$ for all $`d\ge1`$, $`r\ge2`$, $`t\ge0`$.

*Proof.* An order-type homogeneous sequence has order at most $`d`$. Suppose an affine function $`f`$ had alternating signs at $`d+2`$ of the points, $`x_{i_1},\dots,x_{i_{d+2}}`$ with $`i_1<\dots\lt i_{d+2}`$. The affine dependence $`\sum_k\lambda_kx_{i_k}=0`$, $`\sum_k\lambda_k=0`$ is unique up to a factor, and by Cramer's rule its coefficients are nonzero with alternating signs. So all terms of $`\sum_k\lambda_kf(x_{i_k})=0`$ would have the same sign, a contradiction. Now divide $`13dr`$ points into $`13d`$ consecutive blocks of length $`r`$. Each of the $`r`$ sets has an index in each block, and Theorem 3 gives the common point. For $`t\ge1`$ use $`r(t+13d)`$ points and blocks of length $`r`$. After the removal of $`t`$ points at least $`13d`$ blocks are intact. ∎

The order $`dr`$ is right, since $`c_0(d,r)\ge r(d+2)-(d-4)`$ for $`d\ge4`$, $`r\ge5`$ by Theorem 4 of the same paper.

## 5. Remarks

1. Theorem 3 and its proof hold for curves in a finite-dimensional real normed space that meet each hyperplane at most $`q`$ times, where $`q\ge1`$, with $`13q`$ blocks. Alon et al. treat these curves in a remark after their Lemma 2.3.
2. The constant 13 is not optimal. A later [research note](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) by OpenAI Codex and Cinna Davis proves Theorem 3 with $`6q`$ blocks and Theorem 1 with $`j=6d+1`$. For $`d\le25`$ the bound of Alon et al. is smaller than $`13d+1`$. Between $`\lfloor3d/2\rfloor`$ and $`6d+1`$ the right number is not known.
3. The Cauchy distribution fits because $`\langle c,y\rangle`$ then has scale $`\|y\|_1`$, and in a vector with coordinate sum 0 the negative coordinates carry exactly half of this norm, however many there are. With independent signs $`\pm1`$ or Gaussian coordinates the Lemma fails for every fixed $`\delta>0`$. For $`2\le j\le r`$ let $`y^{(j)}`$ have the coordinate 1 at 1, the coordinate $`b=1/\log r`$ at $`j`$, and $`-\frac{1+b}{r-2}`$ at all other places. Then for $`r\to\infty`$ all the numbers $`\langle c,y^{(j)}\rangle`$ have the sign of $`c_1`$ with probability tending to 1.
