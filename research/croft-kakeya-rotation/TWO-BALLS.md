# The convex hull of two balls can always be rotated inside a convex Kakeya set

## Statement

We use the definitions of [PROOF.md](PROOF.md). Say that a convex body or segment $`S\subset\mathbb R^d`$ has the *rotation property* if, for every convex body $`K`$ that contains a translate of $`\rho(S)`$ for each $`\rho\in SO(d)`$, any two copies of $`S`$ in $`K`$ can be rotated into each other within $`K`$.

**Theorem A.** Let $`d\ge2`$. The convex hull of any two closed balls in $`\mathbb R^d`$, of radii $`a,b\ge0`$, has the rotation property.

This covers segments ($`a=b=0`$, Janzer's Theorem 1.2), balls, sausages ($`a=b>0`$) and ice-cream cones ($`a>b=0`$). For $`d\ge3`$ the sausages and cones answer Question 5.2 of Janzer, *Rotation inside convex Kakeya sets*, https://arxiv.org/pdf/2209.09728v2 , which asks for a compact convex set $`S`$ other than a segment or a ball with this property. The same question is Question 9.3 in https://arxiv.org/pdf/2310.18163v1 .

For sausages there is a one-line deduction from Janzer's theorem. If $`J`$ is a segment and $`B`$ a ball centred at the origin, then $`\rho(J)+B+w\subseteq K`$ if and only if $`\rho(J)+w\subseteq K\ominus B=\{x:x+B\subseteq K\}`$, and $`K\ominus B`$ is compact and convex. The proof below is self-contained and handles all cases together.

**Theorem B.** Let $`d\ge2`$ and $`t>0`$. Let $`A\subseteq C\subset\mathbb R^d`$ be compact convex sets such that $`C`$ has interior points and, for every unit vector $`v`$,

```math
I_v=\{w\in A:\ w+tv\in C\}\ne\varnothing .\tag{H}
```

If $`w_0\in I_{v_0}`$ and $`w_1\in I_{v_1}`$, there are continuous maps $`v:[0,1]\to S^{d-1}`$ and $`w:[0,1]\to\mathbb R^d`$ with $`w(\tau)\in I_{v(\tau)}`$ for all $`\tau`$, $`(v,w)(0)=(v_0,w_0)`$ and $`(v,w)(1)=(v_1,w_1)`$.

**Theorem B implies Theorem A.** Let $`S`$ be the hull of two balls. If the centres coincide or one ball contains the other, $`S`$ is a ball. Any copy of it is determined by its centre, which can move along a line in the convex set of admissible centres, and $`SO(d)`$ is connected. Otherwise, after a rigid motion of $`S`$, which only changes the parametrization of its copies, $`S`$ is the hull of the ball of radius $`a`$ about $`0`$ and the ball of radius $`b\le a`$ about $`te_1`$, with $`t>0`$.

Let $`K`$ be a convex body containing $`S`$ in every orientation. Let $`A`$ and $`C`$ be the sets of $`x`$ such that the closed ball of radius $`a`$, respectively $`b`$, about $`x`$ lies in $`K`$. They are compact and convex, and $`A\subseteq C`$. With $`v=\rho e_1`$, $`\rho(S)+w\subseteq K`$ if and only if $`w\in A`$ and $`w+tv\in C`$. So (H) holds. Also $`C`$ contains a segment in every direction, so it is not contained in a hyperplane and has interior points.

Theorem B gives paths $`v(\tau),w(\tau)`$ between the axes and translations of two given copies $`\rho_i(S)+w_i`$. Since $`\rho\mapsto\rho e_1`$ is a fibre bundle $`SO(d)\to S^{d-1}`$, there is a continuous $`\hat\gamma`$ in $`SO(d)`$ with $`\hat\gamma(0)=\rho_0`$ and $`\hat\gamma(\tau)e_1=v(\tau)`$. The rotation $`\hat\gamma(1)^{-1}\rho_1`$ fixes $`e_1`$. The stabilizer of $`e_1`$ is a copy of $`SO(d-1)`$, which is connected, so there is a path $`\sigma`$ in it from the identity to $`\hat\gamma(1)^{-1}\rho_1`$. Then $`\gamma=\hat\gamma\sigma`$ and $`\delta=w`$ connect the two copies, because $`\sigma(\tau)(S)=S`$. $`\square`$

## 1. Free and critical directions

Fix $`A,C,t`$ as in Theorem B. Write $`h_X(u)=\max_{x\in X}\langle x,u\rangle`$. The set $`\Gamma=\{(v,w):|v|=1,\ w\in I_v\}`$ is compact, and each $`I_v`$ is compact and convex. Hence:

(1) If $`I_v=\{w\}`$ is a single point and $`(v_j,w_j)\in\Gamma`$ with $`v_j\to v`$, then $`w_j\to w`$.

Call $`v`$ *free* if some $`w\in A`$ has $`w+tv\in\operatorname{int}C`$, and *critical* otherwise. Let $`G`$ be the set of free directions and $`Z`$ the set of critical ones. $`G`$ is open. Let $`c(v)`$ be the point of $`I_v`$ nearest to the origin.

(2) *$`c`$ is continuous on $`G`$.* Let $`v\in G`$ and $`w^*\in A`$ with $`w^*+tv\in\operatorname{int}C`$. For $`w\in I_v`$ and $`0<s\le1`$, the point $`w_s=(1-s)w+sw^*`$ lies in $`A`$ and $`w_s+tv\in\operatorname{int}C`$. So $`w_s\in I_{v'}`$ for all $`v'`$ near $`v`$. Taking $`w=c(v)`$ shows $`\limsup_{v'\to v}|c(v')|\le|c(v)|`$. Every limit point of $`c(v')`$ as $`v'\to v`$ lies in $`I_v`$, as $`\Gamma`$ is closed, and has norm at most $`|c(v)|`$, so it is $`c(v)`$.

(3) *If $`v\in Z`$, then $`h_C(v)+h_A(-v)=t`$ and $`I_v`$ lies in a hyperplane orthogonal to $`v`$.* The convex sets $`A`$ and $`\operatorname{int}C-tv`$ are disjoint, so there is a unit $`u`$ with $`h_C(u)-t\langle v,u\rangle\le-h_A(-u)`$. By (H) there is $`x\in A`$ with $`x+tu\in C`$, so

```math
h_C(u)+h_A(-u)\ge\langle x+tu,u\rangle-\langle x,u\rangle=t .
```

Hence $`t\le t\langle v,u\rangle`$, so $`u=v`$ and equality holds. For $`w\in I_v`$, $`\langle w+tv,v\rangle\le h_C(v)`$ and $`-\langle w,v\rangle\le h_A(-v)`$ add up to an equality, so $`\langle w,v\rangle=-h_A(-v)`$.

Call $`v\in Z`$ *thick* if $`I_v`$ has more than one point. An *admissible pair* at a thick $`v`$ is $`(\ell,e)`$ with $`\ell>0`$, $`|e|=1`$ and $`w,w+\ell e\in I_v`$ for some $`w`$. By (3), $`e\perp v`$. If $`(\ell,e)`$ is admissible, so are $`(\ell,-e)`$ and $`(\ell',e)`$ for $`0<\ell'\le\ell`$.

(4) *Let $`(\ell,e)`$ be admissible at the thick direction $`v`$. Then every unit $`x`$ with $`\ell\langle x,e\rangle>t(1-\langle x,v\rangle)`$ is free.* Let $`w,w+\ell e\in I_v`$. Then $`w+\ell e+tv\in C`$ and $`w\in A`$, so

```math
h_C(x)+h_A(-x)\ge\langle w+\ell e+tv,x\rangle-\langle w,x\rangle=\ell\langle e,x\rangle+t\langle v,x\rangle>t ,
```

and $`x\notin Z`$ by (3).

The set in (4) is the open spherical cap $`P=\{x:\langle x,tv+\ell e\rangle>t\}`$. It is smaller than a hemisphere and has $`v`$ on its boundary.

(5) *Leaving a thick direction.* Let $`w,w+\ell e\in I_v`$ and, for $`0\le s\le\ell`$, let $`v_s=(tv+se)/|tv+se|`$. Then $`w\in I_{v_s}`$ for all $`s`$, and $`v_s\in P`$ for $`0<s\le\ell`$. Indeed $`w+tv+se\in C`$ by convexity and $`w\in A\subseteq C`$. Since $`|tv+se|\ge t`$, the point $`w+tv_s`$ lies on the segment between them. Also $`\langle v_s,tv+\ell e\rangle=(t^2+s\ell)/\sqrt{t^2+s^2}\ge\sqrt{t^2+s^2}>t`$ for $`0<s\le\ell`$.

## 2. Lifting a path

Let $`\gamma:[0,1]\to S^{d-1}`$ consist of finitely many geodesic arcs of positive constant speed. Call $`\gamma`$ *transverse* if at each $`\tau`$ with $`\gamma(\tau)`$ thick, each existing one-sided derivative $`\gamma'(\tau^\pm)`$ satisfies $`\langle\gamma'(\tau^\pm),e\rangle\ne0`$ for some admissible pair $`(\ell,e)`$ at $`\gamma(\tau)`$, which may depend on the side.

**Lemma 1.** If $`\gamma`$ is transverse, $`w_0\in I_{\gamma(0)}`$ and $`w_1\in I_{\gamma(1)}`$, then $`(\gamma(0),w_0)`$ and $`(\gamma(1),w_1)`$ are joined by a path in $`\Gamma`$.

*Proof.* Let $`T=\{\tau:\gamma(\tau)\in Z\}`$, a closed set, and let $`T'\subseteq T`$ be the set of $`\tau`$ with $`\gamma(\tau)`$ thick.

*Points of $`T'`$ are isolated in $`T`$.* Let $`\tau_0\in T'`$, $`v=\gamma(\tau_0)`$, and consider the right side. Choose an admissible $`(\ell,e)`$ with $`\langle\gamma'(\tau_0^+),e\rangle>0`$, changing the sign of $`e`$ if needed. As $`\tau\downarrow\tau_0`$, $`\langle\gamma(\tau),e\rangle`$ is at least a positive multiple of $`\tau-\tau_0`$, while $`1-\langle\gamma(\tau),v\rangle=\frac12|\gamma(\tau)-v|^2=O((\tau-\tau_0)^2)`$. By (4), $`\gamma(\tau)`$ lies in the cap $`P`$ of $`(\ell,e)`$ and is free for $`\tau`$ slightly larger than $`\tau_0`$. The left side is the same.

So $`T'`$ is countable, say $`T'=\{\tau_1,\tau_2,\dots\}`$. Choose disjoint intervals $`J_k\subseteq[0,1]`$, relatively open neighbourhoods of $`\tau_k`$ with closures disjoint from each other and meeting $`T`$ only in $`\tau_k`$, such that the part of $`\gamma(J_k)`$ on each side of $`\tau_k`$ lies in the corresponding cap, and every point of $`\gamma(J_k)`$ is within angle $`\frac1{2k}`$ of $`\gamma(\tau_k)`$. Such intervals exist: take $`J_k`$ of radius at most a third of the distance from $`\tau_k`$ to $`T\setminus\{\tau_k\}`$. Being disjoint, the $`J_k`$ have lengths tending to 0.

*Modification on $`J_k`$.* Let $`v=\gamma(\tau_k)`$ and let $`\tau^+`$ be the right end of $`J_k`$. Shrinking $`J_k`$, we may assume that $`\gamma(\tau^+)`$ lies in $`P`$ too. Let $`Q_k`$ be the closed cap of angular radius $`1/k`$ about $`v`$. Both $`P`$ and $`Q_k`$ are caps smaller than a hemisphere, so $`P\cap Q_k`$ is geodesically convex. For small $`s>0`$ it contains both $`v_s`$ from (5) and $`\gamma(\tau^+)`$, and it consists of free directions. So there is a path in $`\Gamma`$ that runs as follows.

* It starts at $`(v,w^+)`$, where $`w^+`$ is the point $`w`$ of (5) for the pair chosen on the right.
* It goes to $`(v_s,w^+)`$ with the second coordinate constant.
* It goes to $`(v_s,c(v_s))`$ along a line in the convex set $`I_{v_s}`$.
* It goes to $`(\gamma(\tau^+),c(\gamma(\tau^+)))`$ with first coordinate in $`P\cap Q_k`$ and second coordinate $`c`$, continuous by (2).

The left side gives such a path with a point $`w^-\in I_v`$. Join $`(v,w^-)`$ to $`(v,w^+)`$ along a line in $`I_v`$. If $`\tau_k`$ is an endpoint of $`[0,1]`$, join the prescribed point $`w_0`$ or $`w_1`$ to $`w^\pm`$ instead. Parametrize the combined path by $`J_k`$. Its first coordinate stays in $`Q_k`$.

*The whole path.* Off $`\bigcup J_k`$ use $`(\gamma(\tau),c(\gamma(\tau)))`$. This defines a map $`[0,1]\to\Gamma`$. It is continuous.

* On each $`J_k`$ and its ends this holds by construction.
* Let $`\tau\notin\bigcup\overline{J_k}`$ with $`\gamma(\tau)`$ free. Only finitely many $`J_k`$ come near $`\tau`$, since their lengths tend to 0 and each contains a point of the closed set $`T\not\ni\tau`$. So (2) applies.
* Let $`\tau\in T\setminus T'`$. Then $`I_{\gamma(\tau)}`$ is a single point. The first coordinate is continuous at $`\tau`$, because $`\tau\notin\overline{J_k}`$ for each $`k`$ and the first coordinate on $`J_k`$ is within angle $`1/k`$ of $`\gamma(\tau_k)`$. The second is continuous at $`\tau`$ by (1).

If $`\gamma(0)`$ is free, start with a line in $`I_{\gamma(0)}`$ from $`w_0`$ to $`c(\gamma(0))`$. If $`\gamma(0)`$ is critical but not thick, then $`w_0=c(\gamma(0))`$. The same applies at $`1`$. $`\square`$

## 3. Almost every geodesic is transverse

**Lemma 2.** Let $`d\ge3`$, let $`p\in S^{d-1}`$, and let $`W`$ be the unit sphere of $`p^\perp`$. For almost every $`\omega\in W`$ the arc $`\gamma_\omega(r)=\cos r\,p+\sin r\,\omega`$, $`0\le r<\pi`$, satisfies the transversality condition at every $`r`$ with $`\gamma_\omega(r)`$ thick.

*Proof.* If $`p`$ is thick with admissible $`(\ell,e)`$, the condition at $`r=0`$ is $`\langle\omega,e\rangle\ne0`$, which holds for almost every $`\omega`$.

For $`m\ge2`$ let $`N_m`$ be the set of $`(r,\omega,e)`$ with $`r\in[\frac1m,\pi-\frac1m]`$, $`\omega\in W`$, $`|e|=1`$, $`e\perp p`$, $`e\perp\omega`$, $`\gamma_\omega(r)\in Z`$, and $`w,w+\frac1me\in I_{\gamma_\omega(r)}`$ for some $`w`$. This set is compact. If the condition fails at $`\gamma_\omega(r)`$ with $`0<r<\pi`$, take an admissible $`(\ell,e)`$ there. Then $`e`$ is orthogonal to $`\gamma_\omega(r)`$ and to $`\gamma_\omega'(r)`$, hence to $`p`$ and $`\omega`$, and $`(r,\omega,e)\in N_m`$ for large $`m`$. So it suffices to show that the projection of each $`N_m`$ to $`W`$ is a null set.

Suppose not. Finitely many balls of radius $`\frac14`$ cover the unit sphere of $`p^\perp`$. We may take their centres on the sphere. So there is a unit $`f\in p^\perp`$ such that the compact set

```math
B=\{\omega\in W:\ (r,\omega,e)\in N_m\text{ for some }r\text{ and some }e\text{ with }|e-f|\le\tfrac14\}
```

has positive measure. Use polar coordinates in $`W`$ about $`f`$. By Fubini's theorem there is a unit $`g\in p^\perp`$ with $`g\perp f`$ such that, with $`\mu(\alpha)=\cos\alpha\,f+\sin\alpha\,g`$, the set $`Y=\{\alpha\in(0,\pi):\mu(\alpha)\in B\}`$ has positive length. For $`\alpha\in Y`$ choose $`r_\alpha`$ and $`e_\alpha`$ as in the definition of $`B`$, and put $`v_\alpha=\gamma_{\mu(\alpha)}(r_\alpha)\in Z`$.

*An estimate.* For $`\alpha\in Y`$, $`e_\alpha\perp\mu(\alpha)`$ gives $`|\cos\alpha|=|\langle f-e_\alpha,\mu(\alpha)\rangle|\le\frac14`$. So $`Y`$ lies in the interval where $`|\cos|\le\frac14`$ and $`\sin\ge0.96`$. Also $`\langle f,e_\alpha\rangle=1-\frac12|e_\alpha-f|^2\ge0.96`$ and $`|\langle g,e_\alpha\rangle|=|\langle g,e_\alpha-f\rangle|\le\frac14`$. For $`\alpha,\beta\in Y`$ the mean value theorem gives

```math
|\langle\mu(\beta),e_\alpha\rangle|=|\langle\mu(\beta)-\mu(\alpha),e_\alpha\rangle|\ge\left(0.96^2-\tfrac1{16}\right)|\beta-\alpha|\ge\tfrac12|\beta-\alpha| .
```

As $`e_\alpha\perp p`$, $`|\langle v_\beta,e_\alpha\rangle|=\sin r_\beta\,|\langle\mu(\beta),e_\alpha\rangle|\ge\frac12\sin\frac1m\,|\beta-\alpha|`$.

*Separation.* The direction $`v_\beta`$ is critical and $`(\frac1m,\pm e_\alpha)`$ is admissible at $`v_\alpha`$. By (4),

```math
\tfrac1m|\langle v_\beta,e_\alpha\rangle|\le t(1-\langle v_\beta,v_\alpha\rangle)=\tfrac t2|v_\beta-v_\alpha|^2\le t\bigl((r_\beta-r_\alpha)^2+(\beta-\alpha)^2\bigr).
```

With $`D=2tm/\sin\frac1m`$ this reads $`|\beta-\alpha|\le D\bigl((r_\beta-r_\alpha)^2+(\beta-\alpha)^2\bigr)`$. So if $`|\beta-\alpha|\le\frac1{2D}`$, then $`(r_\beta-r_\alpha)^2\ge|\beta-\alpha|/(2D)`$.

*Counting.* Some interval $`J`$ of length $`\frac1{2D}`$ meets $`Y`$ in a set of positive measure $`y`$. For every $`N`$ there are $`N`$ points of $`Y\cap J`$ with pairwise distances at least $`y/(2N)`$, because a maximal set of points of $`Y\cap J`$ with these distances has intervals of length $`y/N`$ about its points covering $`Y\cap J`$. The corresponding $`N`$ values $`r_\alpha\in[0,\pi]`$ have pairwise distances at least $`\sqrt{y/(4DN)}`$. So $`(N-1)\sqrt{y/(4DN)}\le\pi`$, which is false for large $`N`$. $`\square`$

## 4. Proof of Theorem B

*Case* $`d=2`$. Join $`v_0`$ to $`v_1`$ by a geodesic arc of positive length, going once around the circle if $`v_0=v_1`$. At a thick $`v`$ an admissible $`e`$ is orthogonal to $`v`$, so it is parallel to the direction of the arc. The arc is transverse and Lemma 1 applies.

*Case* $`d\ge3`$. In polar coordinates about $`v_0`$, Lemma 2 shows that for almost every $`x\in S^{d-1}`$ the geodesic from $`v_0`$ in the direction of $`x`$ satisfies the transversality condition at every point before $`-v_0`$. The same holds for $`v_1`$. Choose $`x\ne\pm v_0,\pm v_1`$ with both properties, and let $`\gamma`$ run along the shorter geodesic from $`v_0`$ to $`x`$ and then from $`x`$ to $`v_1`$. At $`x`$ the two one-sided conditions are the conditions for the two geodesics. So $`\gamma`$ is transverse, and Lemma 1 gives the required path. $`\blacksquare`$
