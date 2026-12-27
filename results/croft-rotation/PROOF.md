# Rotating a body inside a convex Kakeya set: a counterexample in every dimension at least three

## Statement

Let $`S,K\subset\mathbb R^d`$ be convex bodies. Say that $`K`$ is $`S`$-Kakeya if for every $`\rho\in SO(d)`$ some translate of $`\rho(S)`$ lies in $`K`$. Two copies $`\rho_0(S)+w_0`$ and $`\rho_1(S)+w_1`$ in $`K`$ *can be rotated into each other* within $`K`$ if there are continuous $`\gamma:[0,1]\to SO(d)`$ and $`\delta:[0,1]\to\mathbb R^d`$ with $`\gamma(i)=\rho_i`$, $`\delta(i)=w_i`$ for $`i=0,1`$, and $`\gamma(t)(S)+\delta(t)\subseteq K`$ for all $`t`$.

**Theorem.** For every $`d\ge3`$ there are convex bodies $`S,K\subset\mathbb R^d`$ such that $`K`$ is $`S`$-Kakeya and the following holds. If $`\gamma,\delta`$ are continuous, $`\gamma(0)e_1=e_1`$, and $`\gamma(t)(S)+\delta(t)\subseteq K`$ for all $`t\in[0,1]`$, then $`\gamma(t)e_1=e_1`$ for all $`t`$.

In particular, a copy $`S+w_0\subseteq K`$ cannot be rotated within $`K`$ into any copy $`\rho(S)+w_1\subseteq K`$ with $`\rho e_1\ne e_1`$, and both kinds of copy exist. The body $`S`$ is a body of revolution about the line $`\mathbb Re_1`$ and can be taken as close to the unit ball as desired.

For $`d=3`$ this answers Question 5.1 of Janzer, *Rotation inside convex Kakeya sets*, https://arxiv.org/pdf/2209.09728v2 . Janzer proved that no such example exists for $`d=2`$ and gave one for each $`d\ge4`$.

**Idea.** Write $`v`$ for the axis of a copy of $`S`$ and $`R`$ for the angle between $`v`$ and $`e_1`$. The support function of $`S`$ is $`1-\varepsilon f`$, where $`f`$ depends only on the angle to the axis and has a self-similar pattern at the scales $`r_n=16^{-n}`$ near both poles. When $`R=r_n`$, the copy is wedged between a half-space of $`K`$ at $`-e_1`$ and two half-spaces of $`K`$ at angles $`\pm2r_n`$ from $`e_1`$. The two half-spaces are tilted by a tiny amount, upwards for even $`n`$ and downwards for odd $`n`$, so the wedged copy must be low for even $`n`$ and high for odd $`n`$. A path along which $`v`$ leaves $`e_1`$ passes $`R=r_n`$ for all large $`n`$, so its height cannot be continuous.

## 1. The profile function

Put $`r_n=16^{-n}`$ for $`n\ge0`$.

**The function $`p`$.** Let $`p:[0,1]\to[0,\infty)`$ have $`p(0)=0`$ and continuous derivative

```math
p'(t)=\begin{cases}4\min(t-3r_{n+1},\,r_n-t), & 3r_{n+1}\le t\le r_n,\ n\ge0,\\ 0,& r_n\le t\le 3r_n,\ n\ge1,\\ 0,&t=0.\end{cases}
```

Then $`p'`$ is Lipschitz with constant 4, $`0\le p'(t)\le4t`$, and $`p`$ is nondecreasing with $`p(t)\le2t^2`$. Put $`s_n=p(r_n)`$. The integral of $`p'`$ over $`[3r_{n+1},r_n]`$ is $`(r_n-3r_{n+1})^2=\frac{169}{256}r_n^2`$, so

```math
s_n=\frac{169}{256}\sum_{k\ge n}r_k^2=\frac{169}{255}\,r_n^2 .
```

We use four consequences.

* (p1) $`p=s_n`$ and $`p'=0`$ on $`[r_n,3r_n]`$ for $`n\ge1`$, and $`\frac12r_n^2\le s_n\le r_n^2`$, $`s_{n+1}=s_n/256`$.
* (p2) $`p(t)\ge s_n-2(r_n-t)^2`$ for $`0\le t\le r_n`$. Indeed $`p'(t)\le4(r_n-t)`$ on $`[0,r_n]`$, because on a lower interval $`[3r_{m+1},r_m]`$ with $`m>n`$ we have $`p'(t)\le4(r_m-t)`$.
* (p3) The midpoint of $`[3r_{n+1},r_n]`$ is $`\frac{19}{32}r_n`$, and $`p`$ equals $`\frac12(s_n+s_{n+1})`$ there. So $`p(t)\le\frac34s_n`$ for $`t\le\frac12r_n`$, and $`p(t)\ge\frac12s_n`$ for $`t\ge\frac{19}{32}r_n`$.
* (p4) $`p(6r_n)=s_n+2(3r_n)^2=s_n+18r_n^2`$ for $`n\ge1`$, since $`[3r_n,6r_n]`$ lies in the left half of $`[3r_n,r_{n-1}]`$.

**The function $`q`$.** Put $`h=2^{-12}`$ and, for $`0<t\le1`$,

```math
g(t)=40\,t^2\sin^2(\pi\log_{16}t),\qquad g(0)=0,\qquad q=g-hp .
```

Since $`g(t)=t^2G(\log t)`$ with $`G`$ smooth and periodic, $`g'(t)=t(2G+G')`$ and $`g''=2G+3G'+G''`$ is bounded. So $`g`$ and $`q`$ are $`C^{1,1}`$ on $`[0,1]`$ with vanishing derivative at 0. Also $`g\ge0`$ and $`g(r_n)=0`$, so $`q(r_n)=-hs_n`$.

**Lemma 1.** Let $`n\ge2`$, let $`R,\theta\in[0,\frac14]`$ satisfy $`|\theta-R|\le2r_n\le\theta+R`$, and let $`\frac12\le c\le1`$. Put

```math
X=q(R)+hs_n,\qquad Y=p(\theta)-s_n,\qquad \lambda_n=\tfrac18hs_n .
```

Then $`Y+cX\ge0`$. If moreover $`R\notin(\frac12r_n,2r_n)`$, then $`Y+cX\ge\lambda_n`$.

*Proof.* We have $`X=g(R)+h(s_n-p(R))`$ and $`|R-2r_n|\le\theta\le R+2r_n`$.

*Case* $`R\le r_n`$. Then $`\theta\in[r_n,3r_n]`$, so $`Y=0`$. Also $`X\ge h(s_n-p(R))\ge0`$. If $`R\le\frac12r_n`$, then (p3) gives $`X\ge\frac14hs_n`$, so $`cX\ge\lambda_n`$.

*Case* $`r_n\le R\le3r_n`$. Here $`p(R)=s_n`$ and $`X=g(R)`$. Put $`x=\log_{16}(R/r_n)`$. Since $`g`$ involves only $`\log_{16}`$ modulo 1, $`g(R)=40R^2\sin^2(\pi x)`$, and $`0\le x\le\log_{16}3<\frac12`$. So $`\sin\pi x\ge2x`$. The logarithm is concave, so on $`[1,3]`$ it lies above its chord and $`2x\ge\frac{\ln3}{\ln16}(R/r_n-1)\ge0.39\,(R-r_n)/r_n`$. As $`R\ge r_n`$ and $`40\cdot0.39^2>6`$, we get $`X\ge6(R-r_n)^2`$.

Next, $`Y\ge-2(R-r_n)^2`$. If $`R\le2r_n`$, this is (p2) at $`t=2r_n-R\le\theta`$. If $`R\ge2r_n`$, then $`Y\ge-s_n\ge-r_n^2\ge-2(R-r_n)^2`$. Hence $`Y+cX\ge(R-r_n)^2\ge0`$, and for $`R\ge2r_n`$ this is at least $`r_n^2\ge\lambda_n`$.

*Case* $`3r_n\le R\le8r_n`$. Now $`\theta\ge R-2r_n\ge r_n`$, so $`Y\ge0`$. Also $`\log_{16}(R/r_n)\in[\log_{16}3,\frac34]\subset[\frac14,\frac34]`$, so $`g(R)\ge20R^2`$, while $`hp(R)\le2hR^2\le R^2`$. Hence $`cX\ge\frac{19}2R^2\ge\lambda_n`$.

*Case* $`8r_n\le R\le\frac14`$. Then $`\theta\ge R-2r_n\ge\frac34R\ge6r_n`$. By (p4), $`p(\frac34R)\ge s_n+18r_n^2\ge19s_n`$, so $`Y\ge\frac{18}{19}p(\frac34R)`$. Choose $`k\ge0`$ with $`r_{k+1}<R\le r_k`$. Then $`p(R)\le s_k=256s_{k+1}`$, and $`\frac34R\ge\frac{19}{32}r_{k+1}`$ gives $`p(\frac34R)\ge\frac12s_{k+1}`$ by (p3). So $`hp(R)\le512h\,p(\frac34R)=\frac18p(\frac34R)`$, and $`cX\ge-hp(R)`$. Therefore $`Y+cX\ge\frac12p(\frac34R)\ge9r_n^2\ge\lambda_n`$. $`\square`$

**The function $`f`$.** Choose a $`C^{1,1}`$ function $`f:[0,\pi]\to\mathbb R`$ with

```math
f(t)=p(t)-1,\qquad f(\pi-t)=q(t)\qquad(0\le t\le\tfrac14),
```

```math
f(t)+f(\pi-t)+1>0\qquad(\tfrac18\le t\le\pi-\tfrac18).\tag{1}
```

This is possible. For $`\frac18\le t\le\frac14`$ the left side of (1) is $`p(t)+q(t)=g(t)+(1-h)p(t)>0`$. Take any $`C^{1,1}`$ extension to $`[\frac14,\pi-\frac14]`$. The left side of (1) is symmetric about $`\pi/2`$ and positive near both ends of this interval. Adding a large multiple of a nonnegative smooth symmetric bump supported in $`(\frac14,\pi-\frac14)`$ makes it positive throughout.

Note $`f'(0)=f'(\pi)=0`$, and by (p1)

```math
f=s_n-1\ \text{ and }\ f'=0\ \text{ on }[r_n,3r_n],\qquad f(\pi-r_n)=-hs_n\qquad(n\ge2).\tag{2}
```

## 2. The key inequality

Write $`\angle(x,y)\in[0,\pi]`$ for the angle between nonzero vectors. For $`n\ge2`$ put

```math
c_n=\cos2r_n,\qquad u_n^\pm=\cos(2r_n)\,e_1\pm\sin(2r_n)\,e_2 .
```

For a unit vector $`v`$ put $`R=\angle(v,e_1)`$, $`\theta_n^\pm=\angle(v,u_n^\pm)`$ and

```math
\Lambda_n^\pm(v)=f(\theta_n^\pm)+c_nf(\pi-R)+c_nhs_n-s_n+1 .
```

**Lemma 2.** There is $`n_1\ge2`$ such that for all $`n\ge n_1`$, all unit $`v`$ and both signs, $`\Lambda_n^\pm(v)\ge0`$. If $`R\notin(\frac12r_n,2r_n)`$, then $`\Lambda_n^\pm(v)\ge\lambda_n`$.

*Proof.* Write $`\theta=\theta_n^\pm`$. The angle between $`e_1`$ and $`u_n^\pm`$ is $`2r_n`$, so $`|\theta-R|\le2r_n\le\theta+R`$. Since $`-e_1`$ and $`-u_n^\pm`$ also form the angle $`2r_n`$, the same holds for $`\theta'=\pi-\theta`$ and $`R'=\pi-R`$. We have $`c_n\ge\frac12`$ and $`2r_n\le\frac18`$.

*Case* $`R\le\frac18`$. Then $`\theta\le\frac14`$ and $`\Lambda_n^\pm(v)=\bigl(p(\theta)-s_n\bigr)+c_n\bigl(q(R)+hs_n\bigr)`$. Lemma 1 with $`c=c_n`$ gives both claims.

*Case* $`R'\le\frac18`$. Then $`\theta'\le\frac14`$, $`f(\theta)=q(\theta')`$ and $`f(\pi-R)=f(R')=p(R')-1`$, so

```math
\Lambda_n^\pm(v)=\bigl(q(\theta')+hs_n\bigr)+\bigl(p(R')-s_n\bigr)+(1-c_n)\bigl(1-p(R')-hs_n\bigr).
```

Lemma 1, applied with $`(\theta',R')`$ in place of $`(R,\theta)`$ and $`c=1`$, shows that the first two terms have nonnegative sum. Also $`p(R')\le2/64`$, so the last factor is at least $`\frac12`$. Finally $`1-\cos2r_n\ge2r_n^2-\frac23r_n^4\ge r_n^2`$. So $`\Lambda_n^\pm(v)\ge\frac12r_n^2\ge\lambda_n`$.

*Case* $`\frac18\le R\le\pi-\frac18`$. Let $`\eta>0`$ be the minimum in (1), and let $`L`$ bound $`|f|`$ and $`|f'|`$. Then

```math
\Lambda_n^\pm(v)\ge\bigl(f(R)+f(\pi-R)+1\bigr)-2r_nL-(1-c_n)L-s_n\ge\eta/2\ge\lambda_n
```

for all $`n`$ at least some $`n_1`$ independent of $`v`$. $`\square`$

## 3. The body $`S`$

For a unit vector $`v`$ and small $`\varepsilon\in(0,1]`$ define the positively homogeneous function

```math
H_v(y)=|y|\bigl(1-\varepsilon f(\angle(y,v))\bigr)\quad(y\ne0),\qquad H_v(0)=0 .
```

**Smoothness.** On the unit sphere, $`\tilde f(u)=f(\angle(u,v))`$ has gradient $`\varphi(\theta)Z(u)`$, where $`\theta=\angle(u,v)`$, $`\varphi=f'/\sin`$ and $`Z(u)=\cos\theta\,u-v`$ is a smooth field with $`|Z|=\sin\theta`$. As $`f'`$ is Lipschitz and vanishes at $`0`$ and $`\pi`$, $`\varphi`$ is bounded and $`|\varphi'|\le C/\sin\theta`$ almost everywhere. So the gradient $`\varphi Z`$ is Lipschitz, also across the poles, where it is 0. Hence $`H_v`$ is $`C^1`$ away from 0, and there is a constant $`M`$ with the following properties, uniformly in $`v`$ and $`\varepsilon\in(0,1]`$.

* $`\nabla H_v`$ is $`M`$-Lipschitz on $`\{y:1\le|y|\le2\}`$ along segments.
* Along each unit-speed great circle the derivative of $`\tilde f`$ is $`M`$-Lipschitz, and $`|f|,|f'|\le M`$.

**Convexity.** Let $`\varepsilon\le1/(8M)`$, taking $`M\ge1`$. A positively homogeneous continuous function is convex if its restriction to every two-dimensional subspace is convex. This holds if along every unit-speed great circle its restriction $`k`$ satisfies $`k''+k\ge0`$ in the sense of distributions. Here $`k=1-\varepsilon\tilde f`$, so $`k''+k\ge1-2\varepsilon M>0`$. So $`H_v`$ is convex and is the support function of a compact convex set $`S_v`$. As $`H_v(u)\ge\frac12`$ for unit $`u`$, $`S_v`$ has interior points. Put $`S=S_{e_1}`$. Since $`H_{\rho v}(\rho y)=H_v(y)`$, we have $`\rho(S)=S_{\rho e_1}`$ for $`\rho\in SO(d)`$.

**Contact points.** $`H_v`$ is differentiable at each unit $`u`$, so $`\nabla H_v(u)\in S_v`$. With $`\theta=\angle(u,v)`$,

```math
\nabla H_v(u)=(1-\varepsilon f(\theta))u-\varepsilon\varphi(\theta)Z(u).\tag{3}
```

If $`f'(\theta)=0`$, then $`(1-\varepsilon f(\theta))u\in S_v`$.

**Tilted directions.** Let $`u`$ be a unit vector orthogonal to $`e_3`$ and $`|\kappa|\le1`$. The segment from $`u`$ to $`u+\kappa e_3`$ lies in $`\{1\le|y|\le2\}`$. By (3), $`|\langle\nabla H_v(u),e_3\rangle|\le\varepsilon|f'(\theta)|\le\frac18`$, so

```math
H_v(u+\kappa e_3)\le1-\varepsilon f(\angle(u,v))+\tfrac18|\kappa|+\tfrac12M\kappa^2 .\tag{4}
```

## 4. The body $`K`$

Fix $`\varepsilon`$ as above and $`n_1`$ from Lemma 2. For $`n\ge n_1`$ let

```math
\kappa_n=\min\left\{\frac1{4M},\ \frac{\varepsilon\lambda_n}2\right\},\qquad U_n^\pm=u_n^\pm+(-1)^n\kappa_ne_3,\qquad b_n=1+\varepsilon(1-s_n+c_nhs_n).
```

Let $`K`$ be the set of all $`y\in\mathbb R^d`$ with $`|y|\le3`$ and

```math
\langle y,e_1\rangle\ge-1,\qquad \langle y,U_n^\pm\rangle\le b_n-\tfrac12\kappa_n\quad(n\ge n_1,\ \text{both signs}).
```

$`K`$ is compact and convex. By the next lemma it contains translates of $`S`$, so it has interior points.

**Lemma 3.** $`K`$ is $`S`$-Kakeya.

*Proof.* Let $`v`$ be a unit vector and $`R=\angle(v,e_1)`$. The intervals $`(\frac12r_n,2r_n)`$ are disjoint. If $`R\in(\frac12r_m,2r_m)`$ for some $`m\ge n_1`$, put $`\zeta=(-1)^{m+1}`$. Otherwise put $`\zeta=0`$. Let

```math
w=-\varepsilon f(\pi-R)\,e_1+\zeta e_3 .
```

We show $`S_v+w\subseteq K`$.

* Points of $`S_v+w`$ have norm at most $`(1+\varepsilon M)+(\varepsilon M+1)\le3`$.
* The minimum of $`\langle y,e_1\rangle`$ over $`S_v+w`$ is $`-H_v(-e_1)+\langle w,e_1\rangle=-(1-\varepsilon f(\pi-R))-\varepsilon f(\pi-R)=-1`$.
* Let $`n\ge n_1`$. By (4) with $`\frac12M\kappa_n\le\frac18`$, the maximum of $`\langle y,U_n^\pm\rangle`$ over $`S_v+w`$ satisfies

```math
H_v(U_n^\pm)+\langle w,U_n^\pm\rangle\le1-\varepsilon f(\theta_n^\pm)+\tfrac14\kappa_n-\varepsilon c_nf(\pi-R)+(-1)^n\kappa_n\zeta .
```

This is at most $`b_n-\frac12\kappa_n`$ if and only if

```math
\varepsilon\Lambda_n^\pm(v)\ge\kappa_n\bigl(\tfrac34+(-1)^n\zeta\bigr).\tag{5}
```

If $`R\in(\frac12r_n,2r_n)`$, then $`(-1)^n\zeta=-1`$, the right side of (5) is negative, and $`\Lambda_n^\pm(v)\ge0`$ by Lemma 2. Otherwise $`\Lambda_n^\pm(v)\ge\lambda_n`$ by Lemma 2, and the right side is at most $`2\kappa_n\le\varepsilon\lambda_n`$. So (5) holds for every $`n\ge n_1`$. $`\square`$

**Lemma 4 (barriers).** Let $`n\ge n_1`$, let $`v`$ be a unit vector with $`\angle(v,e_1)=r_n`$, and let $`S_v+w\subseteq K`$. Then $`(-1)^n\langle w,e_3\rangle\le-\frac12`$.

*Proof.* Write $`w_i=\langle w,e_i\rangle`$. The constraint $`\langle y,e_1\rangle\ge-1`$ gives $`-H_v(-e_1)+w_1\ge-1`$, that is $`w_1\ge-\varepsilon f(\pi-r_n)=\varepsilon hs_n`$ by (2).

The angles $`\theta_n^\pm=\angle(v,u_n^\pm)`$ lie in $`[2r_n-r_n,2r_n+r_n]=[r_n,3r_n]`$. By (2), $`f(\theta_n^\pm)=s_n-1`$ and $`f'(\theta_n^\pm)=0`$. So the points $`x^\pm=(1+\varepsilon(1-s_n))u_n^\pm`$ lie in $`S_v`$, by the remark after (3). Hence $`x^\pm+w\in K`$ and

```math
1+\varepsilon(1-s_n)+c_nw_1\pm\sin(2r_n)w_2+(-1)^n\kappa_nw_3=\langle x^\pm+w,U_n^\pm\rangle\le1+\varepsilon(1-s_n)+\varepsilon c_nhs_n-\tfrac12\kappa_n .
```

Average over the two signs and use $`w_1\ge\varepsilon hs_n`$ and $`c_n>0`$. This leaves $`(-1)^n\kappa_nw_3\le-\frac12\kappa_n`$. $`\square`$

## 5. Proof of the theorem

$`K`$ is $`S`$-Kakeya by Lemma 3. Let $`\gamma,\delta`$ be continuous with $`\gamma(0)e_1=e_1`$ and $`\gamma(t)(S)+\delta(t)\subseteq K`$ for all $`t`$. Put $`v(t)=\gamma(t)e_1`$ and $`R(t)=\angle(v(t),e_1)`$, so $`R`$ is continuous, $`R(0)=0`$ and $`\gamma(t)(S)=S_{v(t)}`$.

Suppose $`R(t_1)>0`$ for some $`t_1`$. Let $`t_0`$ be the largest $`t\in[0,t_1]`$ with $`R(t)=0`$. For each large $`n`$ the intermediate value theorem gives a smallest $`\tau_n\in(t_0,t_1]`$ with $`R(\tau_n)=r_n`$. The $`\tau_n`$ decrease to a limit $`\tau\ge t_0`$ with $`R(\tau)=0`$, so $`\tau=t_0`$. By Lemma 4 the third coordinate of $`\delta(\tau_n)`$ is at most $`-\frac12`$ for even $`n`$ and at least $`\frac12`$ for odd $`n`$. So $`\delta(\tau_n)`$ does not converge, which contradicts the continuity of $`\delta`$ at $`t_0`$. Hence $`R\equiv0`$. $`\blacksquare`$

## Remarks

1. With Janzer's Theorem 1.4 for $`d=2`$, the theorem settles Croft's question in every dimension. Copies can always be rotated into each other for $`d=2`$, and there are counterexamples for every $`d\ge3`$. The proof above covers $`d\ge4`$ as well and does not use Janzer's construction.
2. As $`\varepsilon\to0`$, $`S`$ converges to the unit ball, for which any two copies can trivially be rotated into each other. So this property is not stable under small perturbations of $`S`$.
3. The convex hull of any compact family of balls centred on a line can always be rotated in this sense. See the [companion proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/BALLS-ON-A-LINE.md), which answers Janzer's Question 5.2.
