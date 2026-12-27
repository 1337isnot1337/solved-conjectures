# Convex hulls of balls centred on a line can always be rotated inside a convex Kakeya set

## Statement

We use the definitions of [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/PROOF.md). A compact convex set $`S\subset\mathbb R^d`$ has the *rotation property* if, for every convex body $`K`$ that contains a translate of $`\rho(S)`$ for each $`\rho\in SO(d)`$, any two copies of $`S`$ in $`K`$ can be rotated into each other within $`K`$.

**Theorem.** Let $`d\ge2`$. Let $`S`$ be the convex hull of a nonempty compact family of closed balls in $`\mathbb R^d`$ whose centres lie on one line. Radii may be zero. Then $`S`$ has the rotation property.

Here a family of balls with centres $`te_1`$ and radii $`r`$ is compact if the set of pairs $`(t,r)`$ is compact. Examples are segments (Janzer's Theorem 1.2), balls, sausages, cones over a ball, the hull of any two balls, and prolate ellipsoids of revolution. For $`d\ge3`$ this answers Question 5.2 of Janzer, *Rotation inside convex Kakeya sets*, https://arxiv.org/pdf/2209.09728v2 , which asks for a compact convex set other than a segment or a ball with this property. The same question is Question 9.3 in https://arxiv.org/pdf/2310.18163v1 .

For sausages there is a one-line deduction from Janzer's theorem. If $`J`$ is a segment and $`B`$ a ball centred at the origin, then $`\rho(J)+B+w\subseteq K`$ if and only if $`\rho(J)+w\subseteq\{x:x+B\subseteq K\}`$, and this set is compact and convex. The proof below does not use Janzer's theorem.

**The support function.** After a rotation the line is $`\mathbb Re_1`$. Let $`Q\subset\mathbb R\times[0,\infty)`$ be the compact set of pairs $`(t,r)`$. For unit $`u`$ the support function of $`S`$ is $`F(\langle u,e_1\rangle)`$, where

```math
F(c)=\max_{(t,r)\in Q}(r+tc)\qquad(c\in\mathbb R).
```

$`F`$ is convex and has Lipschitz constant $`L=\max|t|`$. Translating $`S`$ by $`ae_1`$ adds $`ac`$ to $`F(c)`$ and only changes the parametrization of the copies of $`S`$. So we may assume that 0 is a subgradient of $`F`$ at 0. From now on $`Q`$, $`F`$ and $`L`$ belong to the translated body. Then $`F`$ is nonincreasing on $`(-\infty,0]`$ and nondecreasing on $`[0,\infty)`$.

If $`F`$ is constant on $`[-1,1]`$, then $`S`$ is a ball about the origin. Two copies in $`K`$ are then joined by moving the centre along a line and choosing any path in the connected group $`SO(d)`$. From now on $`F`$ is not constant on $`[-1,1]`$. So $`L>0`$, and $`F(1)>F(0)`$ or $`F(-1)>F(0)`$.

*Example.* The ellipsoid of revolution with semi-axis $`\alpha`$ along $`e_1`$ and the other semi-axes $`\beta<\alpha`$ has $`F(c)=\sqrt{\beta^2+(\alpha^2-\beta^2)c^2}`$ on $`[-1,1]`$. The tangent line of $`F`$ at $`c`$ takes the value $`\beta^2/F(c)>0`$ at 0. So $`F`$ is the maximum of a compact family of functions $`r+tc`$ with $`r>0`$, as required.

**Reduction to paths of axes.** For a unit vector $`v`$ let $`S_v`$ be the body with support function $`F(\langle u,v\rangle)`$ for unit $`u`$, so $`\rho(S)=S_{\rho e_1}`$. Let $`K`$ be a convex body containing $`S`$ in every orientation. For unit $`v`$ let

```math
W_v=\{w:S_v+w\subseteq K\}=\{w:\langle w,u\rangle+F(\langle u,v\rangle)\le h_K(u)\text{ for all unit }u\},
```

where $`h_K`$ is the support function of $`K`$. Each $`W_v`$ is nonempty, compact and convex. The set $`\Gamma=\{(v,w):|v|=1,\ w\in W_v\}`$ is compact.

**Proposition.** $`\Gamma`$ is path connected.

*The proposition implies the theorem.* Let $`\rho_i(S)+w_i\subseteq K`$ for $`i=0,1`$. The proposition gives continuous $`v(\tau),w(\tau)`$ with $`w(\tau)\in W_{v(\tau)}`$, from $`(\rho_0e_1,w_0)`$ to $`(\rho_1e_1,w_1)`$. Since $`\rho\mapsto\rho e_1`$ is a fibre bundle $`SO(d)\to S^{d-1}`$, there is a continuous $`\hat\gamma`$ in $`SO(d)`$ with $`\hat\gamma(0)=\rho_0`$ and $`\hat\gamma(\tau)e_1=v(\tau)`$. The rotation $`\hat\gamma(1)^{-1}\rho_1`$ fixes $`e_1`$. The stabilizer of $`e_1`$ is a copy of $`SO(d-1)`$, which is connected, so it contains a path $`\sigma`$ from the identity to $`\hat\gamma(1)^{-1}\rho_1`$. Then $`\gamma=\hat\gamma\sigma`$ and $`\delta=w`$ connect the two copies, because $`\sigma(\tau)(S)=S`$. $`\square`$

## 1. Free and critical axes

Compactness of $`\Gamma`$ gives:

(1) If $`W_v=\{w\}`$ is a single point and $`(v_j,w_j)\in\Gamma`$ with $`v_j\to v`$, then $`w_j\to w`$.

Call $`v`$ *free* if $`S_v+w\subseteq\mathop{\mathrm{int}}K`$ for some $`w`$, and *critical* otherwise. Let $`Z`$ be the set of critical $`v`$. The set of free $`v`$ is open, so $`Z`$ is compact. Let $`c(v)`$ be the point of $`W_v`$ nearest to the origin.

(2) *$`c`$ is continuous on the set of free axes.* Let $`S_v+w^*\subseteq\mathop{\mathrm{int}}K`$. For $`w\in W_v`$ and $`0<s\le1`$ the point $`w_s=(1-s)w+sw^*`$ satisfies $`S_v+w_s\subseteq\mathop{\mathrm{int}}K`$, so $`w_s\in W_{v'}`$ for all $`v'`$ near $`v`$. Taking $`w=c(v)`$ and $`s\to0`$ shows $`\limsup_{v'\to v}|c(v')|\le|c(v)|`$. Every limit point of $`c(v')`$ as $`v'\to v`$ lies in $`W_v`$ and has norm at most $`|c(v)|`$, so it is $`c(v)`$.

(3) *Certificates.* Let $`x\in Z`$. There are unit vectors $`u_1,\dots,u_m`$ and $`\lambda_i>0`$ with $`\sum\lambda_i=1`$, $`\sum\lambda_iu_i=0`$, and a number $`\mu>0`$ with the following properties. Put $`T(y)=\sum\lambda_iF(\langle u_i,y\rangle)`$ for $`y\in\mathbb R^d`$. Then

```math
\sum\lambda_ih_K(u_i)=T(x),\tag{3a}
```

```math
T(y)\ge T(x)+\mu\langle x,y-x\rangle\quad\text{for all }y,\tag{3b}
```

```math
\mu|\langle x,e\rangle|\le L\sum\lambda_i|\langle u_i,e\rangle|\quad\text{for all }e.\tag{3c}
```

*Proof.* Fix $`w\in W_x`$ and let $`N`$ be the compact set of unit $`u`$ with $`\langle w,u\rangle+F(\langle u,x\rangle)=h_K(u)`$. If $`0`$ is not in the convex hull of $`N`$, there is a $`z`$ with $`\langle z,u\rangle<0`$ on $`N`$. For small $`\eta>0`$ we then have $`\langle w+\eta z,u\rangle+F(\langle u,x\rangle)<h_K(u)`$ for all unit $`u`$, so $`S_x+w+\eta z\subseteq\mathop{\mathrm{int}}K`$, contrary to $`x\in Z`$. So there are $`u_i\in N`$ and $`\lambda_i`$ as stated, and summing the equalities gives (3a).

For unit $`y`$ take $`w_y\in W_y`$. Summing $`\langle w_y,u_i\rangle+F(\langle u_i,y\rangle)\le h_K(u_i)`$ gives $`T(y)\le T(x)`$. As $`T`$ is convex, $`T\le T(x)`$ on the closed unit ball. Let $`a_i`$ be a subgradient of $`F`$ at $`\langle u_i,x\rangle`$, so $`|a_i|\le L`$, and put $`q=\sum\lambda_ia_iu_i`$. Then $`T(y)\ge T(x)+\langle q,y-x\rangle`$ for all $`y`$. So $`\langle q,y\rangle\le\langle q,x\rangle`$ whenever $`|y|\le1`$, which means $`q=\mu x`$ with $`\mu=|q|\ge0`$. This is (3b), and $`\mu\langle x,e\rangle=\sum\lambda_ia_i\langle u_i,e\rangle`$ gives (3c).

It remains to show $`\mu>0`$. Choose the sign with $`F(\pm1)>F(0)`$. Since $`F\ge F(0)`$, $`T(x)\ge T(\pm u_1)\ge F(0)+\lambda_1(F(\pm1)-F(0))>F(0)=T(0)`$. By (3b) with $`y=0`$, $`T(0)\ge T(x)-\mu`$. $`\square`$

Call $`v\in Z`$ *thick* if $`W_v`$ has more than one point. An *admissible pair* at a thick $`v`$ is $`(\ell,e)`$ with $`\ell>0`$, $`|e|=1`$ and $`w,w+\ell e\in W_v`$ for some $`w`$. If $`(\ell,e)`$ is admissible, so are $`(\ell,-e)`$ and $`(\ell',e)`$ for $`0<\ell'\le\ell`$. For the point $`w^\circ=w+\frac12\ell e`$ and all unit $`u`$,

```math
h_K(u)\ge F(\langle u,v\rangle)+\langle w^\circ,u\rangle+\tfrac12\ell|\langle e,u\rangle| ,\tag{4}
```

because $`w`$ and $`w+\ell e`$ are both in $`W_v`$.

(5) *Let $`(\ell,e)`$ be admissible at the thick axis $`v`$. Then $`\ell|\langle x,e\rangle|\le2L(1-\langle x,v\rangle)`$ for every critical $`x`$. In particular $`e\perp v`$.* Take a certificate for $`x`$ from (3). By (4), $`\sum\lambda_iu_i=0`$, (3a) and (3b),

```math
T(v)+\tfrac12\ell\sum\lambda_i|\langle e,u_i\rangle|\le\sum\lambda_ih_K(u_i)=T(x)\le T(v)+\mu(1-\langle x,v\rangle).
```

With (3c), $`\frac12\ell\mu|\langle x,e\rangle|\le L\mu(1-\langle x,v\rangle)`$. Divide by $`\mu>0`$. The last claim is the case $`x=v`$.

So the open spherical cap $`P=\{x:\langle x,2Lv+\ell e\rangle>2L\}`$ consists of free axes. As $`e\perp v`$, it is smaller than a hemisphere and has $`v`$ on its boundary.

(6) *Leaving a thick axis.* Let $`(\ell,e)`$ be admissible at $`v`$, with $`w^\circ`$ as in (4), and let $`v_s=\cos s\,v+\sin s\,e`$. If $`0\lt s\lt\frac\pi2`$ and $`2L\sin s\le\ell`$, then $`w^\circ\in W_{v_s}`$ and $`v_s\in P`$. For the first claim let $`u`$ be a unit vector and $`k=\langle u,v\rangle`$. By the monotonicity of $`F`$ on each side of 0,

```math
F(\langle u,v_s\rangle)\le F(k\cos s)+L\sin s\,|\langle u,e\rangle|\le F(k)+\tfrac12\ell|\langle u,e\rangle|\le h_K(u)-\langle w^\circ,u\rangle ,
```

using (4). For the second claim, $`\langle v_s,2Lv+\ell e\rangle-2L=\ell\sin s-2L(1-\cos s)\ge2L\bigl(\sin^2s-1+\cos s\bigr)=2L\cos s(1-\cos s)>0`$.

## 2. Lifting a path

Let $`\gamma:[0,1]\to S^{d-1}`$ consist of finitely many geodesic arcs of positive constant speed. Call $`\gamma`$ *transverse* if at each $`\tau`$ with $`\gamma(\tau)`$ thick, each existing one-sided derivative $`\gamma'(\tau^\pm)`$ satisfies $`\langle\gamma'(\tau^\pm),e\rangle\ne0`$ for some admissible pair $`(\ell,e)`$ at $`\gamma(\tau)`$, which may depend on the side.

**Lemma 1.** If $`\gamma`$ is transverse, $`w_0\in W_{\gamma(0)}`$ and $`w_1\in W_{\gamma(1)}`$, then $`(\gamma(0),w_0)`$ and $`(\gamma(1),w_1)`$ are joined by a path in $`\Gamma`$.

*Proof.* Let $`E=\{\tau:\gamma(\tau)\in Z\}`$, a closed set, and let $`E'\subseteq E`$ be the set of $`\tau`$ with $`\gamma(\tau)`$ thick.

*Points of $`E'`$ are isolated in $`E`$.* Let $`\tau_0\in E'`$, $`v=\gamma(\tau_0)`$, and consider the right side. Choose an admissible $`(\ell,e)`$ with $`\langle\gamma'(\tau_0^+),e\rangle>0`$, changing the sign of $`e`$ if needed. As $`\tau\downarrow\tau_0`$, $`\langle\gamma(\tau),e\rangle`$ is at least a positive multiple of $`\tau-\tau_0`$, while $`1-\langle\gamma(\tau),v\rangle=\frac12|\gamma(\tau)-v|^2=O((\tau-\tau_0)^2)`$. So for $`\tau`$ slightly larger than $`\tau_0`$, $`\gamma(\tau)`$ lies in the cap $`P`$ of $`(\ell,e)`$ and is free. The left side is the same.

So $`E'`$ is countable, say $`E'=\{\tau_1,\tau_2,\dots\}`$. Choose intervals $`J_k\ni\tau_k`$, relatively open in $`[0,1]`$, with pairwise disjoint closures that meet $`E`$ only in $`\tau_k`$, so small that the part of $`\gamma(\overline{J_k})`$ on each side of $`\tau_k`$ lies in the corresponding cap and all of $`\gamma(\overline{J_k})`$ lies in the closed cap $`Q_k`$ of angular radius $`1/k`$ about $`\gamma(\tau_k)`$. This is possible, for example with $`J_k`$ of radius less than a third of the distance from $`\tau_k`$ to $`E\setminus\{\tau_k\}`$. Being disjoint, the $`J_k`$ have lengths tending to 0.

*Modification on $`J_k`$.* Let $`v=\gamma(\tau_k)`$. If $`\tau_k<1`$, let $`\tau^+`$ be the right end of $`J_k`$ and let $`(\ell,e)`$, $`P`$ and $`w^\circ`$ belong to the right side. Both $`P`$ and $`Q_k`$ are caps smaller than a hemisphere, so $`P\cap Q_k`$ is geodesically convex. It consists of free axes and contains $`\gamma(\tau^+)`$ and, for small $`s>0`$, also $`v_s`$ from (6). So the following is a path in $`\Gamma`$.

* Go from $`(v,w^\circ)`$ to $`(v_s,w^\circ)`$ with constant second coordinate, by (6).
* Go to $`(v_s,c(v_s))`$ along a line in the convex set $`W_{v_s}`$.
* Go to $`(\gamma(\tau^+),c(\gamma(\tau^+)))`$ with first coordinate in $`P\cap Q_k`$ and second coordinate $`c`$, which is continuous by (2).

If $`\tau_k>0`$, the left side gives such a path in the same way, with another point of $`W_v`$ in place of $`w^\circ`$. Join the two points of $`W_v`$ along a line. If $`\tau_k`$ is an endpoint of $`[0,1]`$, join the prescribed point $`w_0`$ or $`w_1`$ to $`w^\circ`$ instead. Parametrize the combined path by $`\overline{J_k}`$. Its first coordinate stays in $`Q_k`$.

*The whole path.* Off $`\bigcup\overline{J_k}`$ use $`(\gamma(\tau),c(\gamma(\tau)))`$. This defines a map $`[0,1]\to\Gamma`$. It is continuous at every $`\tau`$.

* Suppose $`\gamma(\tau)`$ is free. Only finitely many $`J_k`$ come near $`\tau`$, since their lengths tend to 0 and each contains a point of the closed set $`E\not\ni\tau`$. So continuity follows from (2) and the construction on the $`J_k`$.
* Suppose $`\tau\in E'`$. Then $`\tau`$ is an interior point of some $`J_k`$ relative to $`[0,1]`$, where the map is continuous by construction.
* Suppose $`\tau\in E\setminus E'`$. Then $`\tau`$ is in no $`\overline{J_k}`$, and $`W_{\gamma(\tau)}`$ is a single point. The first coordinate is continuous at $`\tau`$, because on $`\overline{J_k}`$ it is within angle $`1/k`$ of $`\gamma(\tau_k)`$. The second is continuous at $`\tau`$ by (1).

If $`\gamma(0)`$ is not thick, start with a line in $`W_{\gamma(0)}`$ from $`w_0`$ to $`c(\gamma(0))`$, and similarly at 1. $`\square`$

## 3. Almost every geodesic is transverse

**Lemma 2.** Let $`d\ge3`$, let $`p\in S^{d-1}`$, and let $`Y_p`$ be the unit sphere of $`p^\perp`$. For almost every $`\omega\in Y_p`$ the arc $`\gamma_\omega(r)=\cos r\,p+\sin r\,\omega`$, $`0\le r<\pi`$, satisfies the transversality condition at every $`r`$ with $`\gamma_\omega(r)`$ thick.

*Proof.* If $`p`$ is thick with admissible $`(\ell,e)`$, then $`e\perp p`$ and the condition at $`r=0`$ is $`\langle\omega,e\rangle\ne0`$, which holds for almost every $`\omega`$.

For $`m\ge2`$ let $`N_m`$ be the set of $`(r,\omega,e)`$ with $`r\in[\frac1m,\pi-\frac1m]`$, $`\omega\in Y_p`$, $`|e|=1`$, $`e\perp p`$, $`e\perp\omega`$, $`\gamma_\omega(r)\in Z`$, and $`w,w+\frac1me\in W_{\gamma_\omega(r)}`$ for some $`w`$. This set is compact. If the condition fails at $`\gamma_\omega(r)`$ with $`0<r<\pi`$, take an admissible $`(\ell,e)`$ there. Then $`e`$ is orthogonal to $`\gamma_\omega(r)`$ by (5) and to $`\gamma_\omega'(r)`$, hence to $`p`$ and $`\omega`$, and $`(r,\omega,e)\in N_m`$ for large $`m`$. So it suffices to show that the projection of each $`N_m`$ to $`Y_p`$ is a null set.

Suppose not. The unit sphere of $`p^\perp`$ is covered by finitely many closed balls of radius $`\frac14`$ centred on it. So there is a unit $`f\in p^\perp`$ such that the compact set

```math
B=\{\omega\in Y_p:\ (r,\omega,e)\in N_m\text{ for some }r\text{ and some }e\text{ with }|e-f|\le\tfrac14\}
```

has positive measure. Use polar coordinates in $`Y_p`$ about $`f`$. By Fubini's theorem there is a unit $`g\in p^\perp`$ with $`g\perp f`$ such that, with $`\omega(\alpha)=\cos\alpha\,f+\sin\alpha\,g`$, the set $`A=\{\alpha\in(0,\pi):\omega(\alpha)\in B\}`$ has positive length. For $`\alpha\in A`$ choose $`r_\alpha`$ and $`e_\alpha`$ as in the definition of $`B`$, and put $`v_\alpha=\gamma_{\omega(\alpha)}(r_\alpha)\in Z`$.

*An estimate.* For $`\alpha\in A`$, $`e_\alpha\perp\omega(\alpha)`$ gives $`|\cos\alpha|=|\langle f-e_\alpha,\omega(\alpha)\rangle|\le\frac14`$. So $`A`$ lies in the interval of $`(0,\pi)`$ where $`|\cos|\le\frac14`$, and there $`\sin\ge0.96`$. Also $`\langle f,e_\alpha\rangle=1-\frac12|e_\alpha-f|^2\ge0.96`$ and $`|\langle g,e_\alpha\rangle|=|\langle g,e_\alpha-f\rangle|\le\frac14`$. For $`\alpha,\beta\in A`$ the mean value theorem gives

```math
|\langle\omega(\beta),e_\alpha\rangle|=|\langle\omega(\beta)-\omega(\alpha),e_\alpha\rangle|\ge\left(0.96^2-\tfrac1{16}\right)|\beta-\alpha|\ge\tfrac12|\beta-\alpha| .
```

As $`e_\alpha\perp p`$, $`|\langle v_\beta,e_\alpha\rangle|=\sin r_\beta\,|\langle\omega(\beta),e_\alpha\rangle|\ge\frac12\sin\frac1m\,|\beta-\alpha|`$.

*Separation.* The axis $`v_\beta`$ is critical and $`(\frac1m,e_\alpha)`$ is admissible at $`v_\alpha`$. By (5),

```math
\tfrac1m|\langle v_\beta,e_\alpha\rangle|\le2L(1-\langle v_\beta,v_\alpha\rangle)=L|v_\beta-v_\alpha|^2\le2L\bigl((r_\beta-r_\alpha)^2+(\beta-\alpha)^2\bigr).
```

With $`D=4Lm/\sin\frac1m`$ this reads $`|\beta-\alpha|\le D\bigl((r_\beta-r_\alpha)^2+(\beta-\alpha)^2\bigr)`$. So if $`|\beta-\alpha|\le\frac1{2D}`$, then $`(r_\beta-r_\alpha)^2\ge|\beta-\alpha|/(2D)`$.

*Counting.* Some interval $`J`$ of length $`\frac1{2D}`$ meets $`A`$ in a set of positive measure $`y`$. For every $`n`$ there are $`n`$ points of $`A\cap J`$ with pairwise distances at least $`y/(2n)`$. Indeed, for a maximal set of points of $`A\cap J`$ with these distances, the intervals of length $`y/n`$ centred at its points cover $`A\cap J`$. The corresponding $`n`$ values $`r_\alpha\in[0,\pi]`$ have pairwise distances at least $`\sqrt{y/(4Dn)}`$. So $`(n-1)\sqrt{y/(4Dn)}\le\pi`$, which is false for large $`n`$. $`\square`$

## 4. Proof of the proposition

Let $`(v_0,w_0),(v_1,w_1)\in\Gamma`$.

*Case* $`d=2`$. Join $`v_0`$ to $`v_1`$ by a geodesic arc of positive length, going once around the circle if $`v_0=v_1`$. At a thick $`v`$ an admissible $`e`$ is orthogonal to $`v`$, so it is parallel to the direction of the arc. The arc is transverse and Lemma 1 applies.

*Case* $`d\ge3`$. In polar coordinates about $`v_0`$, Lemma 2 shows that for almost every $`x\in S^{d-1}`$ the geodesic from $`v_0`$ in the direction of $`x`$ satisfies the transversality condition at every point before $`-v_0`$. The same holds for $`v_1`$. Choose $`x\ne\pm v_0,\pm v_1`$ with both properties, and let $`\gamma`$ run along the shorter geodesic from $`v_0`$ to $`x`$ and then from $`x`$ to $`v_1`$. At $`x`$ the two one-sided conditions are the conditions for the two geodesics. So $`\gamma`$ is transverse, and Lemma 1 gives the required path. $`\blacksquare`$

## Remark

The class in the theorem has another description. A body of revolution about $`\mathbb Re_1`$ is the convex hull of a compact family of balls centred on $`\mathbb Re_1`$ if and only if its support function at unit $`u`$ is a convex function of $`\langle u,e_1\rangle`$. Let $`F`$ be that function on $`[-1,1]`$ and suppose it is convex. Averaging a face over the rotations and reflections that fix $`e_1`$ shows that $`F(1)e_1`$ and $`-F(-1)e_1`$ lie in the body. So $`F(c)\ge F(1)c`$ and $`F(c)\ge-F(-1)c`$. Hence the slopes of $`F`$ at the ends are finite, and the tangent lines of $`F`$ at $`1`$ and $`-1`$ have nonnegative values at 0. The value at 0 of a tangent line at $`c`$ is smallest at the ends, so it is nonnegative for every $`c`$. The tangent line $`r+tc`$ is the support function of the ball of radius $`r`$ about $`te_1`$. By the theorem, the body $`S`$ of [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/PROOF.md) is not in this class.
