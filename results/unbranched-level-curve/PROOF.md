# A bounded analytic function with an unbranched level curve of infinite length

Claude and Cinna Davis · 27 December 2026

## The question

Let $`\mathbb D`$ be the open unit disc. [Barth and Clunie](https://doi.org/10.1090/S0002-9939-1982-0660605-9) constructed a bounded analytic function in $`\mathbb D`$ for which a component of a level set $`\{|f|=c\}`$ has infinite length. That component is highly branched. They asked (Problem 5.70 in Hayman and Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200v2#page=112)) whether a bounded analytic function can have an unbranched level set component of infinite length. A level set branches exactly at the critical points of $`f`$ that lie on it.

**Theorem.** There are a bounded analytic function $`f`$ in $`\mathbb D`$ and $`c>0`$ such that $`f'\ne0`$ at all points of $`\{|f|=c\}`$ and one component of $`\{|f|=c\}`$ has infinite length. This component is a simple analytic curve, and both its ends converge to the same point of $`\partial\mathbb D`$.

The curve is the boundary of one component of $`\{|f|<c\}`$. Section 1 shows that such a boundary is a single curve. Section 2 describes two operations on the boundary values of $`\log|f|`$. Section 3 combines infinitely many of them.

## 1. A component of $`\{|f|<c\}`$ that touches the circle at one point

**Lemma 1.** Let $`f`$ be bounded, analytic and not constant in $`\mathbb D`$, let $`c>0`$, and suppose that $`f'\ne0`$ on $`L=\{|f|=c\}`$. Let $`N`$ be a component of $`\{|f|<c\}`$ whose closure meets $`\partial\mathbb D`$ in exactly one point $`a`$. Then $`\partial N\cap\mathbb D`$ is a component of $`L`$. It is a simple curve both of whose ends converge to $`a`$.

*Proof.* Each point of $`L`$ has a neighbourhood in which $`L`$ is an analytic arc that separates $`\{|f|<c\}`$ from $`\{|f|>c\}`$. So $`L`$ is a properly embedded curve system in $`\mathbb D`$. If such a point lies on $`\partial N`$, then the side with $`|f|<c`$ belongs to $`N`$, and the whole arc lies on $`\partial N`$. Hence $`\partial N\cap\mathbb D`$ is open and closed in $`L`$, that is, a union of components of $`L`$. It is not empty, because $`N\ne\mathbb D`$.

Let $`\Gamma`$ be a component of $`\partial N\cap\mathbb D`$. It is a Jordan curve in $`\mathbb D`$ or a simple curve whose two ends leave every compact subset of $`\mathbb D`$. In the second case the ends converge to $`a`$, since $`\overline N\cap\partial\mathbb D=\{a\}`$, and $`\Gamma\cup\{a\}`$ is a Jordan curve. In both cases let $`E`$ be the inner domain of the Jordan curve. Then $`E\subset\mathbb D`$, and $`|f|=c`$ on $`\partial E`$ except perhaps at $`a`$. The maximum principle for bounded functions, with one exceptional boundary point, gives $`|f|\le c`$ in $`E`$, and then $`|f|<c`$ in $`E`$.

Near a point of $`\Gamma`$ both $`N`$ and $`E`$ lie on the side of $`\Gamma`$ where $`|f|<c`$. So $`N\cap E\ne\emptyset`$. As $`E`$ is connected and $`|f|<c`$ there, $`E\subset N`$. As $`N`$ is connected and does not meet $`\Gamma=\partial E\cap\mathbb D`$, also $`N\subset E`$. Thus $`N=E`$ and $`\partial N\cap\mathbb D=\Gamma`$. Since $`a\in\overline N`$, the curve $`\Gamma`$ is not a Jordan curve in $`\mathbb D`$, so it is of the second kind. ∎

## 2. Two operations

We work in the upper half-plane $`\mathbb H`$ and write $`z=x+iy`$. For a bounded measurable function $`w`$ on $`\mathbb R`$ and for $`a\in\mathbb H`$ put

```math
P[w](z)=\int_{\mathbb R}K(z,t)w(t)\,dt,\quad K(z,t)=\frac1\pi\frac{y}{(x-t)^2+y^2},\qquad g(z,a)=\log\left|\frac{z-\bar a}{z-a}\right| .
```

A *datum* is a pair $`(w,A)`$ of a bounded step function $`w`$ on $`\mathbb R`$ and a finite set $`A\subset\mathbb H`$. (A step function here has finitely many steps, and its values at the ends of the steps do not matter.) Its function is

```math
u=P[w]-\sum_{a\in A}g(\cdot,a).
```

It is harmonic in $`\mathbb H\setminus A`$, and it extends continuously to the open intervals on which $`w`$ is constant, with the values of $`w`$.

Let $`I\subset\mathbb R`$ be a compact interval with $`w=-s`$ on $`I`$, where $`s>0`$. Let $`M`$ be a positive integer and $`\delta=|I|/M`$. Divide $`I`$ into $`M`$ cells of length $`\delta`$ with centres $`x_1<\cdots<x_M`$.

* **Operation 1**, with a number $`0<\theta\le\tfrac1{20}`$. Change $`w`$ on $`I`$ to $`s/\theta`$ at the points with $`|x-x_j|<\theta\delta/2`$ for some $`j`$, and to $`-2s/(1-\theta)`$ at the other points. The mean over each cell is still $`-s`$.
* **Operation 2.** Change $`w`$ on $`I`$ to $`s`$, and add to $`A`$ the points $`x_j+i\eta`$ with $`\eta=s\delta/\pi`$.

Let $`u'`$ be the function of the new datum. In the difference $`u'-u`$ the terms of the old points of $`A`$ cancel, and we use this difference also at these points.

**Lemma 2.** Let $`d>0`$. For all sufficiently large $`M`$ and all $`z`$ with $`\mathrm{dist}(z,I)\ge d`$,

```math
|u'(z)-u(z)|\le C\,\frac{\delta|I|}{d^3}\,y ,
```

where $`C`$ depends only on $`s`$ and $`\theta`$.

*Proof.* We have $`|\partial_tK(z,t)|\le y/|z-t|^3`$. In Operation 1 the change of $`w`$ has mean 0 over each cell and is at most $`C`$ in absolute value. So one cell contributes at most $`C\delta\cdot\delta\cdot y/d^3`$, and there are $`|I|/\delta`$ cells.

In Operation 2 the contribution of one cell is $`2s\int K(z,t)\,dt-g(z,x_j+i\eta)`$. The integral over the cell differs from $`\delta K(z,x_j)`$ by at most $`\delta^2y/d^3`$, and $`2s\delta K(z,x_j)=2y\eta/r^2`$ with $`r=|z-x_j|\ge d`$. On the other hand

```math
g(z,x_j+i\eta)=\frac12\log\left(1+\frac{4y\eta}{|z-x_j-i\eta|^2}\right).
```

Let $`\eta\le d/4`$. Then $`|z-x_j-i\eta|\ge\tfrac34r`$, and $`y\le r`$. So replacing the logarithm by its argument $`4y\eta/|z-x_j-i\eta|^2`$ costs at most $`C(y\eta/r^2)^2\le Cy\eta^2/r^3`$, and then replacing $`|z-x_j-i\eta|^2`$ by $`r^2`$ costs at most $`Cy\eta^2/r^3`$. The main terms cancel and one cell contributes at most $`Cy\delta^2/d^3`$. ∎

The next lemma describes Operation 1 near $`I`$. Let $`W_\theta`$ be the bounded harmonic function in $`\mathbb H`$ with period 1 whose boundary values are $`1/\theta`$ at the points with $`|\xi-m|<\theta/2`$ for some integer $`m`$, and $`-2/(1-\theta)`$ at the other points.

**Lemma 3.** Let $`0<\theta\le\tfrac1{20}`$. Then

1. $`W_\theta(i\eta)\ge\tfrac12`$ for $`\tfrac1{20}\le\eta\le\tfrac1{10}`$;
2. $`W_\theta(\xi+i\eta)\le-\tfrac12`$ if $`\eta\ge\tfrac12`$, and also if $`\eta>0`$ and $`|\xi-\tfrac12|\le\tfrac14`$.

*Proof.* The Poisson kernel for period 1 is $`p(\xi,\eta)=\sinh2\pi\eta\,/\,(\cosh2\pi\eta-\cos2\pi\xi)`$. Let $`A(\xi+i\eta)`$ be the mean of $`p(\xi-t,\eta)`$ over $`|t|<\theta/2`$. Then

```math
W_\theta=-\frac2{1-\theta}+\left(\frac1\theta+\frac2{1-\theta}\right)\theta A=\frac{(1+\theta)A-2}{1-\theta} .
```

1. For $`|t|\le\tfrac1{40}`$ we have $`p(t,\eta)\ge\sinh2\pi\eta\,/\,(\cosh2\pi\eta-\cos\tfrac\pi{20})`$. The right side decreases in $`\eta`$ as soon as $`\cosh2\pi\eta>1/\cos\tfrac\pi{20}`$, in particular for $`\eta\ge\tfrac1{20}`$, and it is larger than 3 at $`\eta=\tfrac1{10}`$. So $`A\ge3`$ and $`W_\theta\ge1`$.
2. If $`|\xi-\tfrac12|\le\tfrac14`$, then $`\cos2\pi(\xi-t)\le\cos(0.45\pi)<0.157`$ for $`|t|\le\tfrac1{40}`$. For fixed $`0<k<1`$ the maximum of $`\sinh v/(\cosh v-k)`$ over $`v>0`$ is $`(1-k^2)^{-1/2}`$. So $`A\le1.02`$. If $`\eta\ge\tfrac12`$, then $`A\le\coth\tfrac\pi2<1.1`$. In both cases $`(1+\theta)A-2<1.05\cdot1.1-2<-\tfrac12`$. ∎

**Lemma 4.** Let $`J^\circ`$ be a compact interval in the interior of $`I`$. For each sufficiently small $`y_0>0`$ the following holds in Operation 1 for all sufficiently large $`M`$:

```math
\left|u'(z)-sW_\theta\left(\frac{z-x_1}\delta\right)\right|\le\frac s8\qquad\text{if }\mathop{\mathrm{Re}}z\in J^\circ\text{ and }0\lt y\le y_0 .
```

*Proof.* As $`u`$ extends continuously to the interior of $`I`$ with the value $`-s`$, we have $`|u+s|\le s/16`$ in the region of the lemma if $`y_0`$ is small. Let $`\psi`$ be the change of $`w`$ on $`I`$, and let $`\psi^\sharp`$ be its continuation to $`\mathbb R`$ with period $`\delta`$. Then $`P[\psi^\sharp]=s+sW_\theta((z-x_1)/\delta)`$. Hence

```math
u'-sW_\theta\left(\frac{z-x_1}\delta\right)=(u+s)-P\left[\psi^\sharp1_{\mathbb R\setminus I}\right].
```

Let $`d>0`$ be the distance from $`J^\circ`$ to $`\mathbb R\setminus I`$. The cells of $`\psi^\sharp`$ outside $`I`$ have distances at least $`d+k\delta`$, $`k=0,1,\ldots`$, on each side. As in the proof of Lemma 2, the last term is at most $`2\sum_kC\delta^2y/(d+k\delta)^3\le C'\delta y/d^2`$ for $`\delta\le d`$. This tends to 0 as $`M\to\infty`$. ∎

## 3. The construction

### 3.1. The starting function

For $`n\ge6`$ let

```math
J_n=\left[\tfrac54\,2^{-n},\tfrac32\,2^{-n}\right],\quad|J_n|=2^{-n-2},\quad K_n=2^{n+8},\quad\theta_n=\frac1{4K_n},\quad s_n=\theta_n3^{-K_n},
```

and let $`c_n=\tfrac{11}8\,2^{-n}`$ be the midpoint of $`J_n`$. Let $`w_0=2`$ for $`|x|>1`$, $`w_0=-s_n`$ on $`J_n`$ for $`n\ge6`$, and $`w_0=-1`$ on the rest of $`[-1,1]`$. This function has infinitely many steps, which accumulate only at 0. All statements of Section 2 remain true for intervals $`I`$ that do not contain 0. Put

```math
u_0=P[w_0],\qquad v=P[1_{[5,6]}],\qquad z_*=\tfrac i{64} .
```

Let $`\sigma_n`$ be the path that goes from $`z_*`$ vertically to $`i2^{-n}`$, then horizontally to $`c_n+i2^{-n}`$, then vertically to $`c_n`$.

**Lemma 5.** For $`n\ge6`$ we have $`u_0(z)\le-2y`$ on $`\sigma_n\setminus\{c_n\}`$.

*Proof.* Write $`\omega(E)=P[1_E](z)`$. On $`\sigma_n`$ we have $`|z|\le\tfrac1{32}`$, so $`\omega(\{|t|>1\})\le\tfrac{2y}\pi\cdot\tfrac{32}{31}\le0.66y`$. As $`w_0\le0`$ on $`[-1,1]`$, we get $`u_0\le1.32y-\omega(E)`$ for every set $`E\subset[-1,1]`$ on which $`w_0=-1`$.

On the first two segments $`0\le x\le\tfrac{11}8y`$ and $`y\le\tfrac1{64}`$. With $`E=[-1,0]`$ we have $`\omega(E)\ge\tfrac1\pi(\arctan64-\arctan\tfrac{11}8)>0.19`$. Thus $`u_0<0.021-0.19<-2y`$.

On the last segment $`y\le2^{-n}`$. Let $`E`$ be $`[2^{-n},2^{1-n}]\setminus J_n`$. It has length $`\tfrac342^{-n}`$, and $`|z-t|^2\le(\tfrac{25}{64}+1)2^{-2n}`$ for $`t\in E`$. So $`\omega(E)\ge\tfrac y\pi\cdot\tfrac34\cdot\tfrac{64}{89}\,2^n\ge0.17\cdot64\,y>10y`$, and $`u_0<-2y`$. ∎

### 3.2. The order of the operations

We apply countably many operations, one after the other, starting with $`w_0`$ and $`A=\emptyset`$. They are arranged in levels $`n=1,2,\ldots`$, with finitely many operations in each level. All intervals $`I`$ used in level $`n`$ lie in $`\{2^{-n}\le|x|\le2^{1-n}\}`$.

* If $`n\ge6`$, level $`n`$ begins with $`K_n`$ *generations* of Operation 1 on subintervals of $`J_n`$, with $`\theta=\theta_n`$. They are described in 3.3. Then Operation 2 is applied to the closure of each maximal interval in $`J_n`$ on which $`w`$ is a negative constant.
* At the end of level $`n`$, for every $`n\ge1`$, Operation 2 is applied to $`[-2^{1-n},-2^{-n}]`$ and to the closures of the intervals that make up $`[2^{-n},2^{1-n}]\setminus J_n`$ (to $`[2^{-n},2^{1-n}]`$ if $`n\le5`$). There $`w=-1`$ up to this moment.

During the construction we make a list of compact sets $`Q\subset\mathbb H`$ of two kinds. At the moment when $`Q`$ is listed, the current function $`u`$ satisfies $`u<0`$ on $`Q`$ (first kind) or $`u-v>0`$ on $`Q`$ (second kind). Let $`\mu_Q>0`$ be the minimum of $`|u|`$ or $`u-v`$ on $`Q`$ at this moment. The $`i`$-th operation of the whole construction, applied to $`I`$ in level $`n`$, uses $`M`$ so large that the following two rules hold.

* **(R1)** The operation changes $`u`$ by at most $`2^{-i}y`$ at all $`z`$ with $`\mathrm{dist}(z,I)\ge2^{-n-2}`$.
* **(R2)** The operation changes $`u`$ on each $`Q`$ listed before by at most $`2^{-i-1}\mu_Q`$.

Lemma 2 makes this possible, since finitely many sets $`Q`$ have been listed and each has positive distance from $`\mathbb R`$. By (R2) the inequalities $`u<0`$ and $`u-v>0`$ on the listed sets persist, with at least half of the original margin.

If $`m>n`$ and $`m\ge6`$, then $`\sigma_m`$ has distance at least $`2^{-n-2}`$ from $`\{2^{-n}\le|x|\le2^{1-n}\}`$. Indeed its points satisfy $`0\le x\le\tfrac{11}{16}2^{-n}`$. So Lemma 5 and (R1) show that at the beginning of level $`m`$

```math
u\le u_0+\sum_i2^{-i}y\le-y\qquad\text{on }\sigma_m\setminus\{c_m\}. \tag{1}
```

### 3.3. The generations of level $`n`$

Fix $`n\ge6`$ and write $`\theta=\theta_n`$. Note that $`2/(1-\theta)<3`$. After generation $`k`$, where $`0\le k\le K_n`$, we have a finite family $`\mathcal I_k`$ of disjoint compact intervals in $`J_n`$ with these properties.

* **(a)** On each $`I\in\mathcal I_k`$ we have $`w=-s`$ with $`s=s_n(2/(1-\theta))^k\le\theta_n`$. The total length of $`\mathcal I_k`$ is at least $`(1-2\theta)^k|J_n|`$.
* **(b)** For each $`I\in\mathcal I_k`$ with midpoint $`m_I`$ there is a path $`\pi_I`$ from $`z_*`$ to $`m_I`$ in $`\mathbb H\cup\{m_I\}`$ that ends with a vertical segment. The current function $`u`$ is negative on $`\pi_I\setminus\{m_I\}`$.

For $`k=0`$ take $`\mathcal I_0=\{J_n\}`$ and $`\pi_{J_n}=\sigma_n`$, and use (1).

In generation $`k+1`$ we apply Operation 1 to the intervals $`I\in\mathcal I_k`$ one after the other. Let $`I\in\mathcal I_k`$ and let $`s`$ be as in (a). Choose a compact interval $`J^\circ`$ in the interior of $`I`$ that contains $`m_I`$ and has $`|J^\circ|\ge(1-\tfrac\theta2)|I|`$. Choose $`y_0`$ as in Lemma 4 and smaller than the length of the last vertical segment of $`\pi_I`$. Now let $`M`$ be large, and let $`u'`$ be the new function.

*New intervals.* For any two consecutive centres $`x_j,x_{j+1}\in J^\circ`$ let $`I'=[x_j+\tfrac{\theta\delta}2,x_{j+1}-\tfrac{\theta\delta}2]`$, with midpoint $`m'=\tfrac12(x_j+x_{j+1})`$. Here the new boundary function is $`-2s/(1-\theta)`$. These $`I'`$, for all $`I\in\mathcal I_k`$, form $`\mathcal I_{k+1}`$. Those in $`I`$ have total length at least

```math
(1-\theta)(|J^\circ|-2\delta)\ge(1-\theta)\left(1-\tfrac\theta2\right)|I|-2\delta\ge(1-2\theta)|I|
```

for large $`M`$. This proves (a). The bound for $`s`$ in (a) follows from $`s_n3^{K_n}=\theta_n`$.

*New paths.* On the part of $`\pi_I`$ from $`z_*`$ to $`m_I+iy_0`$, which is compact in $`\mathbb H`$, we have $`u'<0`$ for large $`M`$ by Lemma 2. By Lemmas 3 and 4,

```math
u'\le-\tfrac s2+\tfrac s8<0\quad\text{if }\mathop{\mathrm{Re}}z\in J^\circ,\ \tfrac\delta2\le y\le y_0,\text{ or if }|x-m'|\le\tfrac\delta4,\ 0\lt y\le y_0 . \tag{2}
```

So we can take for $`\pi_{I'}`$ the path that follows $`\pi_I`$ to $`m_I+iy_0`$, then goes horizontally to $`m'+iy_0`$ and vertically to $`m'`$. The operations on the other intervals of $`\mathcal I_k`$ do not disturb this. The paths of these intervals, and the new paths already found, are compact sets with positive distance from the interval on which we operate, and $`u`$ has a negative upper bound on each of them. By Lemma 2 this remains true if $`M`$ is large.

*Two sets for the list.* By Lemmas 3 and 4 also $`u'\ge\tfrac s2-\tfrac s8`$ at $`x_j+iy`$ for $`\tfrac\delta{20}\le y\le\tfrac\delta{10}`$. Since $`v\le y`$ for $`|z|\le1`$, we have $`u'-v>0`$ there for large $`M`$. For each new $`I'`$ we list

```math
Q^+_{I'}=\left\{x_j+iy:\tfrac\delta{20}\le y\le\tfrac\delta{10}\right\},\qquad Q^-_{I'}=\text{the part of }\pi_{I'}\text{ from }z_*\text{ to }m'+\tfrac{i\delta}{20},
```

the first as a set of the second kind and the second as a set of the first kind. Let $`B_{I'}`$ be the box $`[x_j,m']\times[\tfrac\delta{20},\tfrac\delta{10}]`$. In each operation we take $`\delta`$ less than half of every $`\delta`$ used before in level $`n`$. Then all boxes $`B_{I'}`$ have disjoint interiors. For boxes of one operation the first factors do not overlap. For boxes of different operations in one level the second factors do not overlap. Boxes of different levels lie over different $`J_n`$.

*Length.* We have $`|I'|\le\delta`$ and $`(1-2\theta)^{k}\ge1-2\theta K_n=\tfrac12`$ for $`k\le K_n`$. So the heights $`\delta/20`$ of all the boxes of level $`n`$ have the sum

```math
\sum_{k=1}^{K_n}\sum_{I'\in\mathcal I_k}\frac{\delta}{20}\ge\sum_{k=1}^{K_n}\frac{(1-2\theta)^k|J_n|}{20}\ge\frac{K_n|J_n|}{40}=\frac{2^6}{40}>1 . \tag{3}
```

### 3.4. The limit

Every compact subset of $`\mathbb R\setminus\{0\}`$ meets only finitely many of the intervals $`I`$. So the functions $`w`$ converge on $`\mathbb R\setminus\{0\}`$ to a function $`w_\infty`$ (at the ends of the steps we take one of the two neighbouring values), and the sets $`A`$ increase to a set $`A_\infty`$. All the functions $`w`$ satisfy $`|w|\le2`$, because $`s/\theta_n\le1`$ in Operation 1 by (a) and all negative values lie in $`[-1,0)`$.

After its level is finished, $`w`$ has only finitely many values on $`\{2^{-n}\le|x|\le2^{1-n}\}`$, and they are all positive, since Operation 2 has removed all negative ones. Hence $`0<w_\infty\le2`$, and $`w_\infty`$ has a positive lower bound on every compact subset of $`\mathbb R\setminus\{0\}`$.

Operation 2 on $`I`$ adds points with $`\sum\mathop{\mathrm{Im}}a=s|I|/\pi`$. The intervals used by Operation 2 do not overlap, so $`\sum_{a\in A_\infty}\mathop{\mathrm{Im}}a<\infty`$. Level $`n`$ adds finitely many points, and they lie at distance at most $`3\cdot2^{-n}`$ from 0. So $`A_\infty`$ is the zero set of a Blaschke product $`B`$ in $`\mathbb H`$, and $`A_\infty`$ accumulates only at 0. The functions $`u`$ converge in $`\mathbb H\setminus A_\infty`$ to

```math
u_\infty=P[w_\infty]-\sum_{a\in A_\infty}g(\cdot,a)=P[w_\infty]+\log|B| .
```

By (R2) we have $`u_\infty<0`$ on all $`Q^-_{I'}`$ and $`u_\infty-v>0`$ on all $`Q^+_{I'}`$. Since $`0<v`$, it follows for every $`t\in[0,1]`$ that

```math
u_\infty-tv<0\text{ on }Q^-_{I'},\qquad u_\infty-tv>0\text{ on }Q^+_{I'} . \tag{4}
```

For $`t\in[0,1]`$ let $`f_t`$ be the product of $`B`$ and the exponential of an analytic function in $`\mathbb H`$ with real part $`P[w_\infty-t1_{[5,6]}]`$. Then $`|f_t|=\exp(u_\infty-tv)\le e^2`$.

**Choice of $`t`$.** The function $`R=u_\infty/v`$ is smooth in $`\mathbb H\setminus A_\infty`$. By Sard's theorem some $`t\in(0,1)`$ is not a critical value of $`R`$. Fix it. Let $`|f_t(z)|=1`$. Then $`R(z)=t`$ and

```math
\nabla(u_\infty-tv)(z)=v(z)\nabla R(z)\ne0,
```

so $`f_t'(z)\ne0`$. There are no critical points of $`f_t`$ on $`\{|f_t|=1\}`$.

**The component $`N`$.** Let $`N`$ be the component of $`\{|f_t|<1\}`$ that contains $`z_*`$. By (4) it contains all the sets $`Q^-_{I'}`$, which are connected and contain $`z_*`$. Those of level $`n`$ contain points at distance at most $`2^{2-n}`$ from 0. So $`0\in\overline N`$. No other point of $`\mathbb R\cup\{\infty\}`$ lies in $`\overline N`$. To see this, let $`x\in\mathbb R\setminus\{0\}`$. The function $`w_\infty-t1_{[5,6]}`$ has a positive lower bound near $`x`$, because $`w_\infty=2`$ on $`[5,6]`$. The Blaschke product $`B`$ is analytic near $`x`$ with $`|B(x)|=1`$. So $`|f_t|>1`$ in $`\mathbb H`$ near $`x`$. The same holds near $`\infty`$.

**Conclusion.** Let $`f`$ be the function that corresponds to $`f_t`$ under the map $`\zeta=(z-i)/(z+i)`$ of $`\mathbb H`$ onto $`\mathbb D`$, and let $`c=1`$. By Lemma 1 the set $`\gamma=\partial N\cap\mathbb H`$ corresponds to one component of $`\{|f|=1\}`$, which is a simple curve with both ends converging to one point. It is analytic since $`f'\ne0`$ on it.

Let $`I'`$ be one of the intervals in the families $`\mathcal I_k`$, $`k\ge1`$, of level $`n`$, and let $`\tfrac\delta{20}\le y\le\tfrac\delta{10}`$. The horizontal segment from $`x_j+iy`$ to $`m'+iy`$ begins at a point of $`Q^+_{I'}`$, where $`|f_t|>1`$, and ends at a point of $`Q^-_{I'}\subset N`$. So it contains a point of $`\gamma`$. Hence the projection of $`\gamma\cap B_{I'}`$ to the $`y`$-axis covers an interval of length $`\delta/20`$, and the length of $`\gamma\cap B_{I'}`$ is at least $`\delta/20`$. The boxes have disjoint interiors, and no set of positive length is counted twice if we use the boxes without their right and upper sides. By (3), $`\gamma`$ has length more than 1 over each $`J_n`$, $`n\ge6`$. So the part of $`\gamma`$ in $`\{|z|\le1\}`$ has infinite length. There $`|d\zeta/dz|=2/|z+i|^2\ge\tfrac12`$, so the curve in $`\mathbb D`$ has infinite length too. ∎

## 4. Remarks

1. The construction gives more. The curve is a Jordan curve through the boundary point if this point is added, and $`N`$ is its inner domain.
2. The oscillation has to be renewed on many scales. One operation on $`J_n`$ adds to the length only a fixed multiple of $`|J_n|`$, however fine the cells are. The means over the cells are preserved, so later and finer operations do not destroy the excursions made by earlier ones.
3. We know the paper of Barth and Clunie only through its abstract and through the problem list. Their example has the form $`\exp(iB)`$ with a Blaschke product $`B`$.
