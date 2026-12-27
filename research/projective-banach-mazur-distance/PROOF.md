# Proof: the projective Banach–Mazur distance

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Let $`n\ge2`$. We write $`\mathcal C^n`$ for the set of convex bodies in $`\mathbb R^n`$, that is, compact convex sets with nonempty interior, and $`\mathcal M^n`$ for the set of all $`M\in\mathcal C^n`$ with $`M=-M`$. Let $`B`$ be the closed unit ball and $`T`$ an $`n`$-dimensional simplex. The *Banach–Mazur distance* $`d_{BM}(C,D)`$ is the least $`\lambda\ge1`$ such that

```math
A(D)\subset C\subset h(A(D))
```

for an affine bijection $`A`$ and a homothety $`h`$ with ratio $`\lambda`$. The minimum exists, and $`d_{BM}(C,D)=1`$ if and only if $`C`$ and $`D`$ are affinely equivalent.

A *projective map* has the form $`\Phi(x)=\frac{Ax+b}{\langle c,x\rangle+d}`$, where the matrix of order $`n+1`$ with the blocks $`A,b,c,d`$ is invertible. We only apply it to convex bodies on which the denominator is positive. Then the image is again a convex body. [Lassak and Szarek](https://arxiv.org/pdf/2611.21947v1.pdf#page=66) define

```math
d_\pi(C,D)=\inf\lbrace\lambda:\ \Phi(D)\subset\Psi(C)\subset h_\lambda(\Phi(D))\rbrace, \tag{1}
```

where $`\Phi,\Psi`$ run over the projective maps and $`h_\lambda`$ over the homotheties with ratio $`\lambda\gt0`$. They normalize the maps by $`d=1`$. This only means that the origin is not sent to infinity, and it does not change the infimum. In the examples below we can choose the position of the origin inside the body.

They ask whether $`d_\pi=d_{BM}`$ on $`\mathcal M^n`$ ([Problem 43](https://arxiv.org/pdf/2611.21947v1.pdf#page=67)), whether the infimum in (1) is always attained (Problem 44), and for the supremum of $`d_\pi`$ on $`\mathcal C^2`$ and its higher-dimensional analogue (Problem 45).

**Theorem 1.** Let $`n\ge2`$.

1. If $`P,P'\subset\mathbb R^n`$ are $`n`$-dimensional polytopes, then $`d_\pi(P,P')=1`$.
2. If $`C,C'\in\mathcal C^n`$ have boundaries of class $`C^2`$, then $`d_\pi(C,C')=1`$.
3. In both cases the infimum in (1) is attained only if the two bodies are projectively equivalent.

**Corollary 2.** The answers to Problems 43 and 44 are negative for every $`n\ge2`$. For $`n\ge3`$ the cube and the cross-polytope are a counterexample to both, and for $`n=2`$ the square and the regular hexagon. Another one is the ball and the body $`\sum_ix_i^4\le1`$.

*Proof.* These pairs are in $`\mathcal M^n`$, and $`d_\pi=1`$ by Theorem 1. Projective maps preserve the number of vertices of a polytope. Every projective image of a ball is an ellipsoid, and the last body is not an ellipsoid. So the two bodies in each pair are not projectively equivalent. Hence $`d_{BM}\gt1`$, and the infimum is not attained. ∎

**Theorem 3.** Let $`n\ge2`$.

1. The set of all pairs $`(C,D)`$ with $`d_\pi(C,D)=1`$ is a dense $`G_\delta`$ set in $`\mathcal C^n\times\mathcal C^n`$ and in $`\mathcal M^n\times\mathcal M^n`$ with the Hausdorff metric.
2. $`d_\pi`$ does not satisfy the multiplicative triangle inequality: for the cube $`Q`$ we have $`d_\pi(T,Q)=1`$ and $`d_\pi(Q,B)\le\sqrt n`$, but $`d_\pi(T,B)=n`$.

So $`d_\pi`$ differs from $`d_{BM}`$ for almost all pairs of symmetric bodies in the sense of category. The next theorem shows that the two also differ in cases in which the infimum is attained.

**Theorem 4.** For every $`n\ge2`$ there are $`K_1,K_2\in\mathcal M^n`$ that are projectively equivalent but not affinely equivalent. So $`d_\pi(K_1,K_2)=1\lt d_{BM}(K_1,K_2)`$, and the infimum in (1) is attained.

For Problem 45 we only have partial results.

**Theorem 5.** Let $`n\ge2`$.

1. The supremum of $`d_\pi`$ over all pairs in $`\mathcal C^n`$ is attained and is at least $`n`$.
2. $`d_\pi(C,B)\le n`$ for all $`C\in\mathcal C^n`$.
3. If each of $`C,D`$ is a polytope or has a boundary of class $`C^2`$, then $`d_\pi(C,D)\le n`$. Equality holds for $`T`$ and $`B`$.

## 1. Degenerations

**Lemma 6.** $`d_\pi(C,D)=\inf_{\Phi,\Psi}d_{BM}(\Psi(C),\Phi(D))`$.

*Proof.* For given $`\Phi,\Psi`$ every $`\lambda`$ allowed in (1) is at least $`d_{BM}(\Psi(C),\Phi(D))`$. Conversely, if $`A`$ is affine with $`A(\Phi(D))\subset\Psi(C)\subset h(A(\Phi(D)))`$, then the projective maps $`A\Phi`$ and $`\Psi`$ are allowed in (1). ∎

We say that $`C`$ *degenerates to* $`K\in\mathcal C^n`$, and write $`C\to K`$, if there are projective maps $`\Psi_i`$ such that $`\Psi_i(C)`$ converges to $`K`$ in the Hausdorff metric. All projective images of $`C`$ are allowed as $`K`$.

**Lemma 7.**

1. If $`C\to K`$ and $`K\to L`$, then $`C\to L`$.
2. If $`C\to K`$ and $`D\to L`$, then $`d_\pi(C,D)\le d_{BM}(K,L)`$.
3. For all $`C,D\in\mathcal C^n`$ there are $`K,L`$ with $`C\to K`$, $`D\to L`$ and $`d_\pi(C,D)=d_{BM}(K,L)`$.

*Proof.* 1. Let $`\Phi`$ be a projective map whose denominator is positive on $`K`$. It is positive on a compact neighbourhood of $`K`$, and $`\Phi`$ is uniformly continuous there. So $`\Psi_i(C)\to K`$ implies $`\Phi(\Psi_i(C))\to\Phi(K)`$. A diagonal sequence gives the claim.

2. This follows from Lemma 6, because $`d_{BM}`$ is continuous on $`\mathcal C^n\times\mathcal C^n`$.

3. Take $`\Psi_i,\Phi_i`$ with $`d_{BM}(\Psi_i(C),\Phi_i(D))\to d_\pi(C,D)`$. By John's theorem we may compose them with affine maps so that $`B\subset\Psi_i(C)\subset nB`$ and $`B\subset\Phi_i(D)\subset nB`$. By Blaschke's selection theorem a subsequence converges to bodies $`K`$ and $`L`$, and $`d_{BM}`$ is continuous. ∎

**Proposition 8.** Every $`n`$-dimensional polytope in $`\mathbb R^n`$ degenerates to a simplex.

*Proof.* For an $`(n-1)`$-dimensional polytope $`F\subset\mathbb R^{n-1}`$ let

```math
\mathrm{pyr}(F)=\lbrace(Yz,Y):\ z\in F,\ 0\le Y\le1\rbrace\subset\mathbb R^{n-1}\times\mathbb R .
```

This is a pyramid with base $`F\times\lbrace1\rbrace`$ and apex 0.

*Step 1: every polytope $`P`$ degenerates to a pyramid.* Choose coordinates $`(x,y)\in\mathbb R^{n-1}\times\mathbb R`$ such that 0 is a vertex of $`P`$ and $`y\gt0`$ on $`P\setminus\lbrace0\rbrace`$. The cone generated by $`P`$ has the form $`\lbrace(yz,y):y\ge0,\ z\in F\rbrace`$ with an $`(n-1)`$-dimensional polytope $`F`$, and there is $`h\gt0`$ such that $`P`$ contains all points $`(yz,y)`$ with $`z\in F`$ and $`0\le y\le h`$. For $`\varepsilon\gt0`$ let

```math
\Psi_\varepsilon(x,y)=\left(\frac x{y+\varepsilon},\frac y{y+\varepsilon}\right).
```

This map takes $`(yz,y)`$ to $`(Yz,Y)`$ with $`Y=\frac y{y+\varepsilon}`$. So

```math
\left\lbrace(Yz,Y):\ z\in F,\ 0\le Y\le\tfrac h{h+\varepsilon}\right\rbrace\subset\Psi_\varepsilon(P)\subset\mathrm{pyr}(F),
```

and $`\Psi_\varepsilon(P)\to\mathrm{pyr}(F)`$ as $`\varepsilon\to0`$.

*Step 2: if $`F\to G`$, then $`\mathrm{pyr}(F)\to\mathrm{pyr}(G)`$.* Let $`\theta(z)=\frac{Az+b}{\langle c,z\rangle+d}`$ be a projective map of $`\mathbb R^{n-1}`$ whose denominator is positive on $`F`$. Consider

```math
\Theta(X,Y)=\frac{(AX+Yb,\ \langle c,X\rangle+dY)}{1-Y+\langle c,X\rangle+dY}.
```

At $`(Yz,Y)`$ with $`z\in F`$ and $`0\le Y\le1`$, put $`s=\langle c,z\rangle+d\gt0`$. The denominator is $`1-Y+Ys\gt0`$, and the value is $`(Y'\theta(z),Y')`$ with $`Y'=\frac{Ys}{1-Y+Ys}`$. For fixed $`z`$ the number $`Y'`$ runs through $`[0,1]`$. So $`\Theta`$ maps $`\mathrm{pyr}(F)`$ onto $`\mathrm{pyr}(\theta(F))`$. It is a projective map, because $`\Theta`$ comes from the linear map $`(X,Y,W)\mapsto(AX+Yb,\langle c,X\rangle+dY,W-Y+\langle c,X\rangle+dY)`$, which is invertible. If $`\theta_i(F)\to G`$, then $`\mathrm{pyr}(\theta_i(F))\to\mathrm{pyr}(G)`$.

Now we use induction on $`n`$. For $`n=1`$ every polytope is a segment. For $`n\ge2`$ we have $`P\to\mathrm{pyr}(F)`$ by Step 1. By induction $`F`$ degenerates to an $`(n-1)`$-dimensional simplex $`G`$, and $`\mathrm{pyr}(G)`$ is a simplex. The claim follows from Step 2 and Lemma 7. ∎

**Proposition 9.** Let $`C\in\mathcal C^n`$ and $`q\in\partial C`$. Suppose that in suitable affine coordinates $`(x,y)\in\mathbb R^{n-1}\times\mathbb R`$ we have $`q=0`$, and near 0 the body $`C`$ is given by $`y\ge f(x)`$ with $`f(x)=\frac12|x|^2+o(|x|^2)`$. Then $`C`$ degenerates to the ball. Every body with a boundary of class $`C^2`$ has such a point.

*Proof.* Since $`f\ge0`$ near 0 and $`C`$ is convex, $`y\ge0`$ on $`C`$. For $`s\gt0`$ let $`G_s=\lbrace(x,y):y\ge\frac s2|x|^2\rbrace`$. Let $`0\lt\delta\lt1`$. Near 0 the set $`C`$ lies in $`G_{1-\delta}`$ and contains $`G_{1+\delta}`$. In particular 0 is the only point of $`C`$ near 0 with $`y=0`$, and by convexity it is the only one at all. So the sets $`C\cap\lbrace y\le h\rbrace`$ shrink to 0 as $`h\to0`$, and for small $`h\gt0`$

```math
G_{1+\delta}\cap\lbrace y\le h\rbrace\subset C\cap\lbrace y\le h\rbrace\subset G_{1-\delta}. \tag{2}
```

For $`\varepsilon\gt0`$ let

```math
\Psi_\varepsilon(x,y)=(X,Y)=\left(\frac{\sqrt\varepsilon\,x}{y+\varepsilon},\frac y{y+\varepsilon}\right).
```

Then $`Y(1-Y)=\frac{\varepsilon y}{(y+\varepsilon)^2}`$ and $`|X|^2=\frac{\varepsilon|x|^2}{(y+\varepsilon)^2}`$. So $`\Psi_\varepsilon`$ maps $`G_s`$ onto $`E_s\setminus\lbrace(0,1)\rbrace`$ with the ellipsoid

```math
E_s=\left\lbrace(X,Y):\ |X|^2\le\tfrac2sY(1-Y)\right\rbrace .
```

By (2), the image of $`C\cap\lbrace y\le h\rbrace`$ lies in $`E_{1-\delta}`$ and contains the part of $`E_{1+\delta}`$ with $`Y\le\frac h{h+\varepsilon}`$. If $`R`$ is an upper bound of $`|x|`$ on $`C`$, then the points of $`C`$ with $`y\ge h`$ have images with $`|X|\le\sqrt\varepsilon R/h`$ and $`\frac h{h+\varepsilon}\le Y\lt1`$. These images converge uniformly to $`(0,1)`$. So every limit of the bodies $`\Psi_\varepsilon(C)`$ for a sequence $`\varepsilon\to0`$ contains $`E_{1+\delta}`$ and lies in $`E_{1-\delta}`$. As $`\delta`$ is arbitrary, $`\Psi_\varepsilon(C)\to E_1`$. An affine map takes $`E_1`$ to $`B`$.

Now let $`\partial C`$ be of class $`C^2`$, and let $`q`$ be a point of $`C`$ with maximal distance $`R\gt0`$ from the origin. Then $`C\subset RB`$ and $`q\in\partial(RB)`$. So $`\partial C`$ is near $`q`$ the graph of a $`C^2`$ function over the common tangent plane, whose second derivative at $`q`$ is at least that of the sphere and hence positive definite. A linear change of the coordinates $`x`$ gives the required form. ∎

*Proof of Theorem 1.* By Propositions 8 and 9 two polytopes both degenerate to $`T`$, and two bodies with $`C^2`$ boundary both degenerate to $`B`$. Lemma 7 gives $`d_\pi=1`$. If the infimum is attained, then (1) holds with $`\lambda=1`$. A homothety of ratio 1 is the identity, so $`\Phi(D)=\Psi(C)`$. ∎

The degeneration to the ball at a point of positive curvature is well known in the theory of convex projective structures and goes back to Benzécri (1960).

## 2. Proof of Theorem 3

1. Let $`\lambda\gt1`$ and $`d_\pi(C_0,D_0)\lt\lambda`$. By Lemma 6 there are $`\Phi,\Psi`$ with $`d_{BM}(\Psi(C_0),\Phi(D_0))\lt\lambda`$. For $`C`$ near $`C_0`$ and $`D`$ near $`D_0`$ the denominators remain positive, and $`\Psi(C),\Phi(D)`$ depend continuously on $`C,D`$. So $`d_\pi(C,D)\lt\lambda`$ for all these pairs. Therefore the set $`\lbrace d_\pi\lt\lambda\rbrace`$ is open. It contains all pairs of polytopes, which are dense in $`\mathcal C^n\times\mathcal C^n`$. The symmetric polytopes are dense in $`\mathcal M^n`$. The set $`\lbrace d_\pi=1\rbrace`$ is the intersection of the open sets $`\lbrace d_\pi\lt1+\frac1k\rbrace`$ and contains the same dense set.

2. Projective images of simplices are simplices, and projective images of balls are ellipsoids. So $`d_\pi(T,B)=d_{BM}(T,B)=n`$. By Theorem 1, $`d_\pi(T,Q)=1`$. Finally $`d_\pi(Q,B)\le d_{BM}(Q,B)=\sqrt n\lt n`$. ∎

## 3. Proof of Theorem 4

Write points of $`\mathbb R^n`$ as $`(x,z)\in\mathbb R\times\mathbb R^{n-1}`$. For $`s\in\mathbb R`$ let

```math
S_s=\left\lbrace\left(\tanh s,\tfrac1{\cosh s}\,\theta\right):\ \theta\in\mathbb R^{n-1},\ |\theta|=1\right\rbrace .
```

These are subsets of the unit sphere. Let $`K_1`$ be the closed convex hull of $`\bigcup_{k\in\mathbb Z}S_{2k}`$, and $`K_2`$ the closed convex hull of $`\bigcup_{k\in\mathbb Z}S_{2k+1}`$. Both are symmetric, because $`-S_s=S_{-s}`$, and both are convex bodies in $`B`$.

*They are projectively equivalent.* Let $`t=\tanh1`$ and

```math
\Phi(x,z)=\left(\frac{x+t}{1+tx},\ \frac{\sqrt{1-t^2}\,z}{1+tx}\right).
```

The denominator is positive on $`B`$. The addition theorems for $`\tanh`$ and $`\cosh`$ show that $`\Phi`$ maps $`S_s`$ onto $`S_{s+1}`$. So $`\Phi`$ maps $`\bigcup_kS_{2k}`$ onto $`\bigcup_kS_{2k+1}`$. A projective map with positive denominator preserves closed convex hulls. So $`\Phi(K_1)=K_2`$.

*They are not affinely equivalent.* The set $`\bigcup_kS_{2k}`$ together with the points $`(\pm1,0)`$ is compact. As a subset of the unit sphere it is the set of extreme points of $`K_1`$. In the same way $`\bigcup_kS_{2k+1}\cup\lbrace(\pm1,0)\rbrace`$ is the set of extreme points of $`K_2`$. Suppose that $`\alpha`$ is an affine bijection with $`\alpha(K_1)=K_2`$. It maps the centre of symmetry 0 to 0, so it is linear, and it maps extreme points to extreme points. So $`|\alpha(v)|=1`$ for all $`v\in\bigcup_kS_{2k}`$. Write

```math
|\alpha(x,z)|^2=\langle Hz,z\rangle+x\langle m,z\rangle+ax^2
```

with a symmetric matrix $`H`$, a vector $`m\in\mathbb R^{n-1}`$ and a number $`a`$. On $`S_0`$ we have $`x=0`$, so $`\langle H\theta,\theta\rangle=1`$ for all unit vectors $`\theta`$, and $`H`$ is the identity. The points $`(x,z)`$ and $`(x,-z)`$ of $`S_2`$ give $`x\langle m,z\rangle=0`$ with $`x=\tanh2`$, so $`m=0`$. Finally $`(1-x^2)+ax^2=1`$ on $`S_2`$ gives $`a=1`$. So $`\alpha`$ is an orthogonal map.

If $`n=2`$, the points $`(\pm1,0)`$ are the only accumulation points of the set of extreme points, for $`K_1`$ and for $`K_2`$. If $`n\ge3`$, the connected components of this set are spheres of dimension $`n-2\ge1`$ and the two sets with one element $`(\pm1,0)`$. In both cases $`\alpha`$ maps the pair $`\lbrace(\pm1,0)\rbrace`$ to itself. As $`\alpha`$ is orthogonal, it maps the hyperplane $`x=0`$ to itself. But $`K_1`$ has the extreme points $`S_0`$ in this hyperplane, and $`K_2`$ has none there, because $`\tanh(2k+1)\ne0`$. This is a contradiction. ∎

## 4. Proof of Theorem 5

1. The function $`d_\pi`$ depends only on the affine classes of $`C`$ and $`D`$. The space of affine classes of bodies in $`\mathcal C^n`$ is compact, and by the first part of Section 2 the sets $`\lbrace d_\pi\lt\lambda\rbrace`$ are open. So $`d_\pi`$ is upper semicontinuous and attains its supremum. It is at least $`d_\pi(T,B)=n`$.

2. $`d_\pi(C,B)\le d_{BM}(C,B)\le n`$ by John's theorem.

3. By Propositions 8 and 9 each of $`C,D`$ degenerates to $`T`$ or to $`B`$. By Lemma 7, $`d_\pi(C,D)`$ is at most the maximum of $`d_{BM}(T,T)=1`$, $`d_{BM}(B,B)=1`$ and $`d_{BM}(T,B)=n`$. ∎

## 5. What remains open

We do not know whether the supremum of $`d_\pi`$ on $`\mathcal C^2`$ is 2. By Lemma 7 and Section 4 the question concerns only pairs in which at least one body degenerates neither to a triangle nor to a disc. Such bodies exist. Kac and Vinberg (1967) found planar convex domains other than triangles and ellipses for which a group of projective automorphisms has a compact fundamental domain. By a theorem of Benzécri (1960) such a domain degenerates only to its own projective images.
