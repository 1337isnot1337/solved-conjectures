# Non-symmetric t-convexity implies t-convexity for every algebraic t

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3605)

Let $`I\subseteq\mathbb R`$ be an interval of positive length and $`t\in(0,1)`$. A function $`f:I\to\mathbb R`$ is *non-symmetric $`t`$-convex* if

```math
f(tx+(1-t)y)\le t f(x)+(1-t)f(y)\qquad\text{for all }x\le y\text{ in }I, \tag{1}
```

and *$`t`$-convex* if the inequality holds for all $`x,y\in I`$. No regularity of $`f`$ is assumed.

> **Theorem.** Let $`t\in(0,1)`$ be algebraic. Then every non-symmetric $`t`$-convex function $`f:I\to\mathbb R`$ is $`t`$-convex.

Lewicki and Olbryś proved that the implication fails on $`\mathbb R`$ for transcendental $`t`$. We recall the reason at the end. So it holds on $`\mathbb R`$ if and only if $`t`$ is algebraic.

**Prior work.** [Paolo Leonetti, Theorem 1.3, July 2026](https://arxiv.org/pdf/2608.00067v1#page=2) answered Páles’s question for $`t=1/3`$ on the real line and [proved density of the admissible parameters](https://arxiv.org/pdf/2608.00067v1#page=4). The theorem here treats every algebraic parameter in the interval and works on arbitrary nondegenerate real intervals.

Throughout, $`s=1-t`$.

## 0. Reduction and notation

Let $`a\lt b`$ be points of $`I`$. We must show

```math
f(sa+tb)\le s f(a)+t f(b). \tag{2}
```

Let $`K=\mathbb Q(t)\subset\mathbb R`$ and $`F(z)=f(a+(b-a)z)`$ for $`z\in K\cap[0,1]`$. Since $`b-a\gt 0`$, the function $`F`$ satisfies (1) for points $`x\le y`$ of $`K\cap[0,1]`$, and (2) says $`F(t)\le sF(0)+tF(1)`$. If $`F`$ satisfies (1), then so does $`\max(F,-M)`$ for every real $`M`$. For $`M`$ larger than $`|F(0)|`$, $`|F(t)|`$ and $`|F(1)|`$ this changes none of the three values. Hence **we assume that $`F`$ is bounded below**. Put $`J=(0,1)\subset\mathbb R`$.

**The space.** Let $`O`$ be the ring of integers of $`K`$ and $`E=K\otimes_{\mathbb Q}\mathbb R`$. Then $`E=\mathbb R\times E'`$, where the first factor belongs to the given embedding $`K\subset\mathbb R`$ and $`E'`$ is the product of the other archimedean completions of $`K`$, each equal to $`\mathbb R`$ or $`\mathbb C`$. If $`K=\mathbb Q`$ then $`E'=0`$. We regard $`K`$ as a subset of $`E`$ and write $`X=(X_1,X')`$ for points of $`E`$. So $`z_1=z`$ for $`z\in K`$, and $`O`$ is a lattice in $`E`$. Let $`|X|`$ be the maximum of the absolute values of the components of $`X`$.

Multiplication by $`t`$ is the linear map $`TX=(tX_1,T'X')`$ of $`E`$, where $`T'`$ multiplies the components by the other conjugates $`t_i`$ of $`t`$. Let $`S=1-T=(s,S')`$. All these maps are invertible. Because $`K=\mathbb Q(t)`$, all $`t_i`$ in $`T'`$ differ from $`t`$, so

```math
T'-t\quad\text{and}\quad S'-s=-(T'-t)\quad\text{are invertible on }E'. \tag{3}
```

**The ring.** Let $`P`$ be the finite set of primes $`\mathfrak p`$ of $`K`$ with $`|t|_{\mathfrak p}\lt1`$ or $`|s|_{\mathfrak p}\lt1`$. Since $`s+t=1`$, for each $`\mathfrak p\in P`$ exactly one of $`|t|_{\mathfrak p},|s|_{\mathfrak p}`$ is less than 1 and the other is 1. Let

```math
A=\{z\in K:\ |z|_{\mathfrak p}\le1\text{ for all }\mathfrak p\in P\}.
```

This is a ring which contains $`O`$, $`t`$ and $`s`$.

**Density.** Given $`a_{\mathfrak p}\in K`$ and $`r_{\mathfrak p}\gt 0`$ for $`\mathfrak p\in P`$, the set of all $`z\in K`$ with $`|z-a_{\mathfrak p}|_{\mathfrak p}\le r_{\mathfrak p}`$ for all $`\mathfrak p\in P`$ is dense in $`E`$. Indeed, weak approximation gives one such point $`z_0`$. Choose a positive integer $`m`$ with $`|m|_{\mathfrak p}\le r_{\mathfrak p}`$ for all $`\mathfrak p\in P`$, and let $`N`$ run through the positive integers that are divisible by no prime of $`P`$. The points $`z_0+(m/N)o`$ with $`o\in O`$ lie in the set, and the lattices $`(m/N)O`$ become arbitrarily fine. We use two consequences.

- **(D1)** *Let $`z\in A`$ and $`X\in E`$. There are $`u\in A`$ arbitrarily close to $`X`$ with $`(z-tu)/s\in A`$.* We ask for $`|u|_{\mathfrak p}\le1`$ if $`|t|_{\mathfrak p}\lt1`$, and for $`|u-z/t|_{\mathfrak p}\le|s|_{\mathfrak p}`$ if $`|s|_{\mathfrak p}\lt1`$. In the first case $`|s|_{\mathfrak p}=1`$ and $`|z-tu|_{\mathfrak p}\le1`$. In the second case $`|t|_{\mathfrak p}=1`$, so $`|u|_{\mathfrak p}\le1`$ and $`|z-tu|_{\mathfrak p}\le|s|_{\mathfrak p}`$.
- **(D2)** *Let $`z,z_0\in A`$ and $`\varepsilon\gt0`$. There is $`v\in A`$ with $`z\lt v\lt z+\varepsilon`$, $`v\in tz_0+sA`$ and $`(z-sv)/t\in A`$.* We ask for $`|v-tz_0|_{\mathfrak p}\le|s|_{\mathfrak p}`$ if $`|s|_{\mathfrak p}\lt1`$, and for $`|v-z/s|_{\mathfrak p}\le|t|_{\mathfrak p}`$ if $`|t|_{\mathfrak p}\lt1`$. In both cases $`|v|_{\mathfrak p}\le1`$. At a prime with $`|s|_{\mathfrak p}\lt1`$ we have $`|t|_{\mathfrak p}=1`$, so $`(z-sv)/t`$ is integral there. At a prime with $`|t|_{\mathfrak p}\lt1`$ we have $`|s|_{\mathfrak p}=1`$, so $`(v-tz_0)/s`$ is integral there and $`|z-sv|_{\mathfrak p}\le|t|_{\mathfrak p}`$.

## 1. F is locally bounded above on A

> **Lemma 1.** Every point of $`J\times E'`$ has a neighbourhood $`U`$ in $`J\times E'`$ such that $`F`$ is bounded above on $`A\cap U`$.

*Proof.* Let $`\Lambda`$ be the set of all $`\lambda\in O`$ with $`t\lambda/s\in O`$ and $`s\lambda/t\in O`$. It contains $`dO`$ for some positive integer $`d`$, so it is a lattice in $`E`$. Choose $`\rho\gt0`$ such that every closed ball of radius $`\rho`$ in $`E`$ meets every coset of $`\Lambda`$. Let $`\kappa\ge1`$ be an upper bound for the absolute values of all conjugates of $`t/s`$ and $`s/t`$, including $`t/s`$ and $`s/t`$ themselves. Put

```math
B=\{X\in E:\ |X_1|\le3\kappa\rho,\ |X'|\le\kappa\rho\},\qquad
B^*=\{X\in E:\ |X_1|\le3\kappa\rho+3\rho,\ |X'|\le\kappa\rho+\kappa^2\rho+\rho\}.
```

Let $`X^0\in J\times E'`$. Choose a positive integer $`N`$ which is divisible by no prime of $`P`$ and so large that the interval of radius $`(4\kappa\rho+3\rho)/N`$ around $`X^0_1`$ lies in $`J`$. Choose $`z_0\in A`$ with $`|z_0-X^0|\lt\kappa\rho/N`$. Then $`z_0+B/N`$ is a neighbourhood of $`X^0`$, and

```math
h(x)=F(z_0+x/N)
```

is defined for all $`x\in K`$ with $`|x_1|\le3\kappa\rho+3\rho`$, and it satisfies (1) for such points. For $`x\in K`$ we have $`x\in A`$ if and only if $`z_0+x/N\in A`$. So it suffices to show

```math
h(x)\le M_0:=\max_{O\cap B^*}h\qquad\text{for all }x\in A\cap B. \tag{4}
```

The set $`O\cap B^*`$ is finite and contains 0. It does not depend on $`x`$.

Fix $`x\in A\cap B`$ and let $`L=O+Ox`$. This is a finitely generated $`O`$-module with $`O\subseteq L\subseteq A`$. It is a lattice in $`E`$, so $`L\cap B`$ is finite. Let $`y`$ be a point of $`L\cap B`$ where $`h`$ takes its maximum $`m`$ over $`L\cap B`$. We show $`m\le M_0`$. This gives (4) because $`x\in L\cap B`$.

*Case $`y_1\le0`$.* First, $`y\in tO+sL`$. This can be checked at each prime $`\mathfrak p`$. If $`|s|_{\mathfrak p}\lt1`$, then $`\mathfrak p\in P`$, so $`L_{\mathfrak p}=O_{\mathfrak p}`$, and $`|t|_{\mathfrak p}=1`$, so $`y\in O_{\mathfrak p}=tO_{\mathfrak p}`$. If $`|s|_{\mathfrak p}\ge1`$, then $`y\in L_{\mathfrak p}\subseteq sL_{\mathfrak p}`$. Hence there is $`u\in O`$ with $`(y-tu)/s\in L`$. By the definition of $`\Lambda`$ we may replace $`u`$ by any element of $`u+\Lambda`$. So we can choose $`u`$ such that $`q=y-u`$ satisfies

```math
|q_1-2\rho|\le\rho,\qquad |q'+(T')^{-1}S'y'|\le\rho .
```

Let $`v=(y-tu)/s=y+(t/s)q`$. Then $`q_1\in[\rho,3\rho]`$, so $`y_1\lt v_1\le y_1+3\kappa\rho\le3\kappa\rho`$. Moreover $`v'=(S')^{-1}T'\bigl(q'+(T')^{-1}S'y'\bigr)`$, so $`|v'|\le\kappa\rho`$. Therefore $`v\in L\cap B`$. Also $`u=y-q`$ satisfies $`|u_1|\le3\kappa\rho+3\rho`$ and $`|u'|\le\kappa\rho+\kappa^2\rho+\rho`$, so $`u\in O\cap B^*`$. Since $`u\lt y\lt v`$ and $`y=tu+sv`$, (1) gives

```math
m=h(y)\le t\,h(u)+s\,h(v)\le tM_0+sm,
```

and therefore $`m\le M_0`$.

*Case $`y_1\gt0`$.* This is symmetric. In the same way $`y\in sO+tL`$, so there is $`v\in O`$ with $`u=(y-sv)/t\in L`$, and $`v`$ may be changed by elements of $`\Lambda`$. Choose $`v`$ such that $`q=v-y`$ satisfies $`|q_1-2\rho|\le\rho`$ and $`|q'-(S')^{-1}T'y'|\le\rho`$. Then $`u=y-(s/t)q`$ satisfies $`-3\kappa\rho\lt u_1\lt y_1`$ and $`|u'|\le\kappa\rho`$, so $`u\in L\cap B`$, and $`v\in O\cap B^*`$ as before. Now $`m\le tm+sM_0`$, so again $`m\le M_0`$. $`\square`$

The bound $`M_0`$ in (4) does not depend on the denominators of $`x`$. This is the point of the lemma. The proof uses that $`h`$ has finite values, so that the maximum $`m`$ is finite.

## 2. The upper regularization

For $`X\in J\times E'`$ let

```math
G(X)=\limsup_{A\ni z\to X}F(z),
```

where $`z=X`$ is allowed if $`X\in A`$. By Lemma 1 and since $`F`$ is bounded below, $`G`$ is a real function which is locally bounded. It is upper semicontinuous, hence Borel measurable, and $`F\le G`$ on $`A\cap J`$.

> **Lemma 2.** If $`X,Y\in J\times E'`$ and $`X_1\lt Y_1`$, then $`G(TX+SY)\le tG(X)+sG(Y)`$.

*Proof.* Let $`Z=TX+SY`$. Then $`Z_1=tX_1+sY_1\in J`$. Choose $`z_n\in A`$ with $`z_n\to Z`$ and $`F(z_n)\to G(Z)`$. By (D1) there are $`u_n\in A`$ with $`|u_n-X|\lt1/n`$ and $`v_n=(z_n-tu_n)/s\in A`$. Then $`u_n\to X`$ and $`v_n\to S^{-1}(Z-TX)=Y`$. For large $`n`$ both points have first coordinate in $`J`$ and $`u_n\lt v_n`$. So $`F(z_n)\le tF(u_n)+sF(v_n)`$, and the limit superior gives the claim. $`\square`$

> **Lemma 3.** There is a convex function $`c:J\to\mathbb R`$ such that $`G(X)=c(X_1)`$ for almost every $`X\in J\times E'`$, and $`G(X)\le c(X_1)`$ for every $`X\in J\times E'`$.

*Proof.* Let $`\varphi_\varepsilon\ge0`$ be a smooth mollifier supported in the ball of radius $`\varepsilon`$ in $`E`$, and let $`g=G*\varphi_\varepsilon`$ on $`J_\varepsilon\times E'`$, where $`J_\varepsilon=(\varepsilon,1-\varepsilon)`$. The inequality of Lemma 2 is preserved when $`X`$, $`Y`$ and $`TX+SY`$ are translated by the same vector, because $`T+S=1`$. So $`g`$ is a smooth function with $`g(TX+SY)\le tg(X)+sg(Y)`$ for $`X_1\lt Y_1`$.

Let $`X\in J_\varepsilon\times E'`$ and $`H\in E`$ with $`H_1\gt0`$. For small $`r\gt0`$ we put $`Y=X+rH`$ and get

```math
g(X+rSH)-g(X)\le s\bigl(g(X+rH)-g(X)\bigr). \tag{5}
```

Divide by $`r`$ and let $`r\to0`$. This gives $`Dg(X)\bigl((S-s)H\bigr)\le0`$. The first coordinate of $`(S-s)H`$ is 0, and its other part is $`(S'-s)H'`$. Here $`H'\in E'`$ is arbitrary, and $`S'-s`$ is invertible by (3). So the linear form $`Dg(X)`$ is nonpositive on all vectors of $`\{0\}\times E'`$, and hence it vanishes on them. Since $`E'`$ is connected, $`g(X)=\gamma_\varepsilon(X_1)`$ for a smooth function $`\gamma_\varepsilon`$ on $`J_\varepsilon`$. Now (5) with $`H_1=1`$ reads $`\gamma_\varepsilon(\xi+rs)-\gamma_\varepsilon(\xi)\le s(\gamma_\varepsilon(\xi+r)-\gamma_\varepsilon(\xi))`$. The second order terms give $`s^2\gamma_\varepsilon''(\xi)\le s\gamma_\varepsilon''(\xi)`$, and $`0\lt s\lt1`$. So $`\gamma_\varepsilon''\ge0`$ and $`\gamma_\varepsilon`$ is convex.

As $`\varepsilon\to0`$, $`g\to G`$ in $`L^1_{\mathrm{loc}}`$. Along a sequence the convergence holds almost everywhere. By Fubini's theorem the convex functions $`\gamma_\varepsilon`$ converge along this sequence at almost every point of $`J`$. They are locally bounded uniformly in $`\varepsilon`$. So they converge locally uniformly on $`J`$ to a convex function $`c`$, and $`G(X)=c(X_1)`$ almost everywhere.

For the second claim let $`Z\in J\times E'`$ and $`\delta\gt0`$. For almost every $`X`$ near $`Z`$ with $`X_1\lt Z_1`$, both $`X`$ and $`Y=S^{-1}(Z-TX)`$ lie in the set where $`G=c`$. Here $`Y_1\gt Z_1`$, and $`Y`$ is close to $`Z`$. By Lemma 2, $`G(Z)\le tc(X_1)+sc(Y_1)`$. This is less than $`c(Z_1)+\delta`$ if $`X`$ is close enough to $`Z`$, because $`c`$ is continuous. $`\square`$

## 3. F is convex on A

> **Lemma 4.** $`F(z)=c(z)`$ for all $`z\in A\cap J`$.

*Proof.* By Lemma 3, $`F(z)\le G(z)\le c(z)`$. Suppose that $`F(z_0)=c(z_0)-\delta`$ for some $`z_0\in A\cap J`$ and $`\delta\gt0`$.

*First step.* Let $`w=tz_0+sy`$ with $`y\in A\cap J`$ and $`y\gt z_0`$. Then $`w\in A`$ and

```math
F(w)\le tF(z_0)+sF(y)\le tc(z_0)+sc(y)-t\delta .
```

Since $`c`$ is continuous, there is $`\varepsilon\gt0`$ with $`(z_0,z_0+\varepsilon)\subset J`$ such that $`F(w)\le c(w)-t\delta/2`$ for all $`w\in tz_0+sA`$ with $`z_0\lt w\lt z_0+\varepsilon`$. Here $`y=(w-tz_0)/s`$ lies between $`z_0`$ and $`z_0+\varepsilon/s`$, and it is in $`J`$ if $`\varepsilon`$ is small.

*Second step.* Let $`z\in A`$ with $`z_0\lt z\lt z_0+\varepsilon`$. By (D2) there are $`v\in A`$ with $`v\gt z`$, arbitrarily close to $`z`$ in $`\mathbb R`$, such that $`v\in tz_0+sA`$ and $`u=(z-sv)/t\in A`$. Then $`u=z-(s/t)(v-z)`$ is less than $`z`$ and close to $`z`$. Since $`z=tu+sv`$, the first step gives

```math
F(z)\le tF(u)+sF(v)\le tc(u)+sc(v)-st\delta/2 .
```

Let $`v\to z`$. We get $`F(z)\le c(z)-st\delta/2`$.

This holds for all $`z\in A`$ with $`z_0\lt z\lt z_0+\varepsilon`$. By the definition of $`G`$ and the continuity of $`c`$, $`G(X)\le c(X_1)-st\delta/2`$ for all $`X`$ in the nonempty open set $`(z_0,z_0+\varepsilon)\times E'`$. This contradicts $`G(X)=c(X_1)`$ almost everywhere. $`\square`$

## 4. End of the proof

We show that the limits of $`c`$ at the end points satisfy $`c(0^+)\le F(0)`$ and $`c(1^-)\le F(1)`$. A convex function on $`J`$ is monotone near 0 and near 1, so both limits exist. They are not $`-\infty`$, because $`c\ge F`$ on $`A\cap J`$ and $`F`$ is bounded below.

For $`v\in A\cap J`$ the point $`sv=t\cdot0+sv`$ is in $`A\cap J`$. By (1) and Lemma 4, $`c(sv)\le tF(0)+sc(v)`$. If $`c`$ is nonincreasing near 0, then $`c(v)\le c(sv)`$ for small $`v`$, hence $`tc(v)\le tF(0)`$, and $`v\to0`$ gives the claim. If $`c`$ is nondecreasing near 0, then $`c(0^+)`$ is finite, and $`v\to0`$ gives $`c(0^+)\le tF(0)+sc(0^+)`$, which is the claim.

For $`u\in A\cap J`$ the point $`tu+s=tu+s\cdot1`$ is in $`A\cap J`$ and larger than $`u`$. By (1), $`c(tu+s)\le tc(u)+sF(1)`$. If $`c`$ is nondecreasing near 1, then $`c(u)\le c(tu+s)`$ for $`u`$ near 1, hence $`sc(u)\le sF(1)`$. If $`c`$ is nonincreasing near 1, then $`c(1^-)`$ is finite and $`c(1^-)\le tc(1^-)+sF(1)`$. In both cases $`c(1^-)\le F(1)`$.

Finally $`t\in A\cap J`$. By Lemma 4 and the convexity of $`c`$,

```math
F(t)=c(t)\le s\,c(0^+)+t\,c(1^-)\le sF(0)+tF(1).
```

This is (2). $`\blacksquare`$

## 5. Remarks

**Transcendental $`t`$** (Lewicki and Olbryś). If $`t`$ is transcendental, there is a derivation $`d:\mathbb R\to\mathbb R`$ with $`d(t)=1`$, that is, an additive function with $`d(xy)=xd(y)+yd(x)`$. Then

```math
d(tx+sy)=t\,d(x)+s\,d(y)+(x-y).
```

So $`d`$ satisfies (1), and the inequality is strictly violated for $`x\gt y`$. Together with the theorem this shows that non-symmetric $`t`$-convexity implies $`t`$-convexity for functions on $`\mathbb R`$ if and only if $`t`$ is algebraic.

**Where algebraicity is used.** For algebraic $`t`$ the space $`E`$ has finite dimension and contains $`O`$ as a lattice. This gives Lemma 1. In Lemma 3 the conjugates of $`t`$ differ from $`t`$, so $`f`$ cannot depend on the other coordinates. For transcendental $`t`$ the derivation $`d`$ plays the role of such a dependence.

**Finite values are needed.** Kiss and Páles ([arXiv:1507.05295](https://arxiv.org/abs/1507.05295), Proposition 7.3) show that for quotients $`t`$ of odd positive integers there are functions with values in $`(-\infty,+\infty]`$ that satisfy (1) but are not $`t`$-convex. They ask whether real-valued functions with this property exist. By the theorem they do not. In our proof finiteness is used in Lemma 1.

**More weights.** Every $`t`$-convex function is $`\lambda`$-convex for all $`\lambda\in\mathbb Q(t)\cap(0,1)`$, by a theorem of N. Kuhn (*A note on t-convex functions*, General Inequalities 4, 1984). So for algebraic $`t`$ the one-sided condition (1) implies midconvexity and $`\lambda`$-convexity for all these $`\lambda`$.
