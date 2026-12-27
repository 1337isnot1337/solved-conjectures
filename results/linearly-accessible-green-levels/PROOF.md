# Linear accessibility is not inherited by the level sets of Green's function in space

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`n\ge2`$. As in [Problem 7.48 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2), a domain $`D\subset\mathbb R^n`$ is *linearly accessible* if every point of $`\mathbb R^n\setminus D`$ is the starting point of a ray (a closed half-line) that does not meet $`D`$. Let $`g(\cdot,x_0)`$ be Green's function of $`D`$ with pole $`x_0`$. J. Lewis asked whether $`\{x:g(x,x_0)>t\}`$ is linearly accessible for all $`0<t<\infty`$ whenever $`D`$ is. He noted that this is true for $`n=2`$.

**Theorem.** For every $`n\ge3`$ the answer is no. There are a linearly accessible domain $`D\subset\mathbb R^n`$, a pole $`x_0\in D`$ and an open interval of numbers $`t>0`$ such that $`\{x\in D:g(x,x_0)>t\}`$ is not linearly accessible. One can take for $`D`$ the complement of two disjoint closed convex sets, each a union of parallel lines. One can also take $`D`$ bounded.

The two convex sets are thin plates that cross each other like the two strokes of a plus sign, in two parallel hyperplanes at a small distance. Between the plates $`g`$ is extremely small. A ray that starts there has to come out of the gap, and it cannot stay close to one plate, because it starts at a point off both plates.

## 1. The domain

Write $`x=(x',y)`$ with $`x'=(x_1,\dots,x_{n-1})\in\mathbb R^{n-1}`$ and $`y\in\mathbb R`$, and let $`|\cdot|_\infty`$ be the maximum norm. For $`i=1,2`$ let

```math
E_i=\{x'\in\mathbb R^{n-1}:\ |x_j|\le1\ \text{ for all } j\ne i\}.
```

Let $`0<d\le\frac1{10}`$ and

```math
K_1=E_1\times\{d\},\qquad K_2=E_2\times\{-d\},\qquad K=K_1\cup K_2 .
```

Let $`V=\mathbb R^n`$ or $`V=(-4,4)^n`$. The proof is the same for both. Put $`D=V\setminus K`$ and $`x_0=(0,\dots,0,3)`$.

**$`D`$ is a domain.** It is open. The vertical line $`\{((2,2,0,\dots,0),y)\}`$ does not meet $`K`$. Each of the convex sets $`V\cap\{y>d\}`$, $`V\cap\{|y|<d\}`$, $`V\cap\{y<-d\}`$ meets this line and is contained in $`D`$. A point of $`D`$ with $`y=\pm d`$ can be moved vertically into one of them. So $`D`$ is connected.

**$`D`$ is linearly accessible.** A point of $`K_i`$ lies on a line parallel to the $`x_i`$-axis that is contained in $`K_i`$. If $`z\notin V=(-4,4)^n`$, then some coordinate has $`|z_j|\ge4`$, and the ray from $`z`$ along the $`x_j`$-axis away from $`0`$ does not meet $`V`$.

Let $`g=g(\cdot,x_0)`$ be Green's function of $`D`$, normalised so that $`g(x)-|x-x_0|^{2-n}`$ is harmonic in $`D`$. Then $`0<g(x)\le|x-x_0|^{2-n}`$. Another normalisation multiplies $`g`$ and $`t`$ by the same constant.

## 2. Upper bound at the origin

**Lemma 1.** $`g(0)\le\sqrt2\,(n-1)/\cosh\frac{\pi}{4d}`$.

*Proof.* Let $`Q=(-1,1)^{n-1}\times(-d,d)\subset D`$. On $`\overline Q`$ we have $`|x-x_0|\ge3-d>1`$, so $`g\le1`$ on $`\overline Q\cap D`$. Put $`a=\pi/(4d)`$ and

```math
h(x)=\cos(ay)\sum_{j=1}^{n-1}\cosh(ax_j).
```

Then $`h`$ is harmonic, and $`\cos(ay)\ge1/\sqrt2`$ on $`\overline Q`$. So $`h>0`$ on $`\overline Q`$, and $`h\ge\cosh(a)/\sqrt2`$ at the points of $`\overline Q`$ with $`|x'|_\infty=1`$. Let $`u=\sqrt2\,h/\cosh a`$. We claim that $`\limsup(g-u)\le0`$ at every point $`\zeta`$ of $`\partial Q`$. If $`|\zeta'|_\infty=1`$, this holds because $`g\le1\le u(\zeta)`$ and $`u`$ is continuous. Otherwise $`\zeta=(\zeta',\pm d)`$ with $`|\zeta'|_\infty\lt1`$, and $`K`$ contains a neighbourhood of $`\zeta`$ in the hyperplane $`y=\pm d`$. Such a point is regular for the Dirichlet problem in $`D`$, since

```math
b(x)=|x'-\zeta'|^2+A|y\mp d|-(n-1)(y\mp d)^2
```

with large $`A`$ is a barrier near $`\zeta`$: it is harmonic on both sides of the hyperplane, positive near $`\zeta`$ except at $`\zeta`$, and tends to $`0`$ at $`\zeta`$. So $`g\to0\lt u(\zeta)`$ at $`\zeta`$. By the maximum principle $`g\le u`$ in $`Q`$, and $`u(0)=\sqrt2\,(n-1)/\cosh a`$. ∎

## 3. Lower bound outside the gap

Let $`K^*=(E_1\cup E_2)\times[-\frac1{10},\frac1{10}]`$ and $`D^*=V\setminus K^*`$. This set does not depend on $`d`$. It is open and contains $`x_0`$, and it is connected: every point of it can be moved vertically into $`\{y>\frac1{10}\}`$ or $`\{y\lt-\frac1{10}\}`$ inside $`D^*`$, and the vertical line over $`(2,2,0,\dots,0)`$ joins these two parts. Let $`g^*`$ be its Green's function with pole $`x_0`$, normalised in the same way. Since $`D^*\subset D`$, we have $`g\ge g^*`$ on $`D^*`$. The set

```math
F=\bigl\{x:\ |x|_\infty\le3\ \text{ and }\ \bigl(|y|\ge\tfrac25\ \text{ or }\ |x_j|\ge2 \text{ for some } 3\le j\le n-1\bigr)\bigr\}
```

is compact and contained in $`D^*`$. (For $`n=3`$ there is no such $`j`$.) So $`c_0=\min_Fg^*>0`$, with $`g^*(x_0)=\infty`$. The number $`c_0`$ depends only on $`n`$ and on the choice of $`V`$. We have $`g\ge c_0`$ on $`F`$.

**Lemma 2.** Let $`p=(p',y)`$ with $`|p|_\infty\le3`$ satisfy one of these conditions.

* (a) $`p\in F`$.
* (b) $`|p_1|\ge2`$ and $`|y-d|\ge d/5`$.
* (c) $`|p_2|\ge2`$ and $`|y+d|\ge d/5`$.

Then $`p\in D`$ and $`g(p)\ge m_d`$, where $`m_d=2^{2-n}c_0\,d/5`$.

*Proof.* In case (a), $`g(p)\ge c_0\ge m_d`$. The map $`(x_1,x_2,y)\mapsto(x_2,x_1,-y)`$ exchanges $`K_1`$ and $`K_2`$ and the cases (b) and (c). It moves the pole. But the proof of (b) below uses only that $`g\ge c_0`$ on $`F`$, that $`F`$ is invariant under this map, and that $`x_0`$ has $`x_1=x_2=0`$. So it is enough to consider (b).

If $`|y|\ge\frac25`$, then $`p\in F`$. Let $`|y|\lt\frac25`$. Then $`0\lt|y-d|\lt\frac12`$. Let $`\sigma=\pm1`$ be the sign of $`y-d`$, and

```math
q=(p',\,d+\tfrac\sigma2),\qquad B=\{x:|x-q|\lt\tfrac12\}.
```

The ball $`B`$ lies on one side of the hyperplane $`y=d`$, so it does not meet $`K_1`$. In $`B`$ we have $`|x_1|>\frac32`$, so $`B`$ does not meet $`K_2`$ and does not contain $`x_0`$. Clearly $`B\subset(-4,4)^n\subset V`$. So $`g`$ is positive and harmonic in $`B`$. Since $`|d\pm\frac12|\ge\frac25`$ and $`|q|_\infty\le3`$, we have $`q\in F`$ and $`g(q)\ge c_0`$. The point $`p`$ is in $`B`$ with $`|p-q|=\frac12-|y-d|`$. Let $`\rho=2|p-q|=1-2|y-d|`$. Harnack's inequality in $`B`$ gives

```math
g(p)\ \ge\ \frac{1-\rho}{(1+\rho)^{n-1}}\,g(q)\ \ge\ 2^{1-n}\cdot2|y-d|\cdot c_0\ \ge\ 2^{2-n}c_0\,\frac d5 .
```

∎

## 4. Rays from the origin

**Lemma 3.** Every ray that starts at $`0`$ contains a point $`p`$ with $`g(p)\ge m_d`$.

*Proof.* Let the ray be $`\{sv:s\ge0\}`$ with $`v=(v_1,\dots,v_n)`$ and $`|v|_\infty=1`$. We look at the points $`2v`$ and $`3v`$, for which $`|2v|_\infty=2`$ and $`|3v|_\infty=3`$.

* If $`|v_n|=1`$ or $`|v_j|=1`$ for some $`3\le j\le n-1`$, then $`2v\in F`$, and (a) applies.
* If $`|v_1|=1`$, then the first coordinates of $`2v`$ and $`3v`$ have modulus at least $`2`$. The last coordinates are $`2v_n`$ and $`3v_n`$. Since $`2(3v_n-d)-3(2v_n-d)=d`$, we have $`2|3v_n-d|+3|2v_n-d|\ge d`$. So $`|3v_n-d|\ge d/5`$ or $`|2v_n-d|\ge d/5`$, and (b) applies to $`3v`$ or to $`2v`$.
* If $`|v_2|=1`$, then in the same way (c) applies to $`3v`$ or to $`2v`$, because $`3(2v_n+d)-2(3v_n+d)=d`$. ∎

## 5. End of the proof

By Lemma 1, $`g(0)\le\sqrt2\,(n-1)/\cosh\frac\pi{4d}`$, which is smaller than $`m_d=2^{2-n}c_0\,d/5`$ when $`d`$ is small enough, because $`c_0`$ does not depend on $`d`$. Fix such a $`d`$, and let $`g(0)\le t\lt m_d`$. The point $`0`$ does not belong to $`\{x\in D:g(x)>t\}`$, but by Lemma 3 every ray from $`0`$ meets this set. So $`\{g>t\}`$ is not linearly accessible. ∎

For $`g(0)\lt t\lt m_d`$ the same is true for $`\{g\ge t\}`$.

## 6. Remarks

**Smooth boundary.** The failure does not come from the edges of the plates or from their zero thickness. Let $`V=\mathbb R^n`$, let $`K_i^\eta`$ be the closed Euclidean $`\eta`$-neighbourhood of $`K_i`$, and $`D_\eta=\mathbb R^n\setminus(K_1^\eta\cup K_2^\eta)`$. For small $`\eta`$ the sets $`K_1^\eta,K_2^\eta`$ are disjoint, closed, convex and unions of lines, and they have boundaries of class $`C^{1,1}`$. The set $`D_\eta`$ is connected for the same reason as $`D`$: every point of it can be moved vertically, away from the plates, into one of the three slabs between and outside them, and these are joined by the vertical line over $`(2,2,0,\dots,0)`$. The domains $`D_\eta`$ increase to $`D`$ as $`\eta\downarrow0`$, so their Green's functions $`g_\eta`$ increase to $`g`$ at every point of $`D`$. Let $`g(0)\lt t\lt m_d`$. The set $`P`$ of all points that satisfy (a), (b) or (c) of Lemma 2 is a compact subset of $`D`$, and $`g>t`$ on $`P`$. The sets $`\{x\in D_\eta:g_\eta(x)>t\}`$, which contain $`x_0`$, are open and increase as $`\eta\downarrow0`$, and they cover $`P`$. So one of them contains $`P`$. For this $`\eta`$ and all smaller ones, every ray from $`0`$ meets $`\{g_\eta>t\}`$, but $`g_\eta(0)\le g(0)\lt t`$. So $`\{g_\eta>t\}`$ is not linearly accessible.

**Rays with disjoint interiors.** For $`V=\mathbb R^n`$ the complement of $`D`$ is a union of pairwise disjoint lines. Each line consists of two rays with the same starting point. So the answer stays no if one asks in addition that the rays have disjoint interiors.

**The plane.** The proof uses $`n\ge3`$ to place two disjoint plates across each other. In the plane two lines with different directions always meet.
