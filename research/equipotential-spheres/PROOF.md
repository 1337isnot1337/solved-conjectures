# Equipotential and equireciprocal spheres

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3628)

I. González-García, J. Jerónimo-Castro, V. Jiménez-Desantiago and E. Morales-Amaya (*Convex bodies with equipotential circles*, American Mathematical Monthly 132 (2025), arXiv:2107.11670) end their paper with five problems. We solve Problems 1, 3, 4 and 5. Problem 2, on solid angles, is not treated here.

A *convex body* is a compact convex set with nonempty interior. Let $`P`$ be an interior point of a planar convex body $`C`$. It is an *equipotential point* of $`C`$ if $`|AP|\cdot|PB|`$ has the same value for all chords $`AB`$ of $`C`$ through $`P`$, and an *equireciprocal point* if $`\frac1{|AP|}+\frac1{|PB|}`$ has the same value for all these chords.

Let $`K\subset\mathbb R^3`$ be a convex body and $`S`$ a sphere in its interior. For $`P\in S`$ let $`T_P`$ be the tangent plane of $`S`$ at $`P`$. The sphere $`S`$ is an *equipotential sphere* of $`K`$ if each $`P\in S`$ is an equipotential point of $`K\cap T_P`$. The constant $`\lambda(P)`$ may depend on $`P`$. *Equireciprocal spheres* are defined in the same way.

A circle $`\Omega`$ in the interior of a planar convex body $`C`$ is an *equipotential circle* if there is one constant $`\lambda`$ such that $`|AP|\cdot|PB|=\lambda`$ for every chord $`AB`$ of $`C`$ that is tangent to $`\Omega`$, where $`P`$ is the point of contact.

## Results

**Theorem A (Problem 4: yes).** A convex body in $`\mathbb R^3`$ with an equipotential sphere is a ball. Conversely, every sphere in the interior of a ball is an equipotential sphere of that ball, concentric or not.

**Theorem B (Problem 5: no).** Let $`S`$ be the unit sphere about the origin. The convex bodies in $`\mathbb R^3`$ that have $`S`$ as an equireciprocal sphere are exactly the ellipsoids of revolution

```math
E_{a,b}=\{x\in\mathbb R^3:\ |x|^2-1\le(a+\langle b,x\rangle)^2\},\qquad a\in\mathbb R,\ b\in\mathbb R^3,\ |b|\lt1,\ |b|\lt a.
```

Such a body is a ball only for $`b=0`$. For example, the ellipsoid $`x^2+y^2+\frac34\left(z-\frac23\right)^2\le\frac73`$, which is $`E_{a,b}`$ for $`a=1`$ and $`b=(0,0,\frac12)`$, has the unit sphere as an equireciprocal sphere and is not a ball.

**Theorem C (Problem 3: no).** Let $`K\subset\mathbb R^3`$ be a convex body with a ball $`B`$ about $`O`$ in its interior. Suppose that for every plane $`H`$ through $`O`$ the circle $`H\cap\partial B`$ is an equipotential circle of $`K\cap H`$. Then $`K`$ is a ball about $`O`$. (Problem 3 asks whether there is an $`O`$-symmetric body other than a ball with this property. Symmetry is not needed.)

**Theorem D (Problem 1: not always).** Let $`0\lt\alpha\lt\pi`$ and $`\alpha\ne\frac\pi2`$. Consider the planar convex bodies $`K`$ with a disc $`B`$ about $`O`$ in the interior such that every chord of $`K`$ tangent to $`B`$ is seen from $`O`$ under the angle $`\alpha`$.

1. If $`\alpha/(2\pi)`$ is irrational, or equals $`p/q`$ in lowest terms with $`q`$ odd, then every such $`K`$ is a disc about $`O`$.
2. If $`\alpha/(2\pi)=p/q`$ in lowest terms with $`q`$ even, then there are infinitely many such $`K`$ that are neither discs nor ellipses, and none of them is an ellipse other than a disc.

Problem 1 asks whether $`K`$ must be a disc or an ellipse. For instance $`\alpha=\frac\pi3`$ has $`q=6`$, so the answer is no there.

Theorems A and B follow from one rigidity theorem.

**Theorem 1.** Let $`S`$ be the unit sphere about the origin and let $`K\subset\mathbb R^3`$ be a convex body with $`S`$ in its interior. Let $`e:\partial K\to\mathbb R`$ be a Lipschitz function and $`m:S\to\mathbb R`$ any function such that

```math
\frac{|PB|\,e(A)+|PA|\,e(B)}{|AB|}=m(P) \tag{1}
```

for every $`P\in S`$ and every chord $`AB`$ of $`K`$ that passes through $`P`$ and lies in $`T_P`$. Then there are $`a\in\mathbb R`$ and $`b\in\mathbb R^3`$ with $`e(A)=a+\langle b,A\rangle`$ on $`\partial K`$ and $`m(P)=a+\langle b,P\rangle`$ on $`S`$.

The left side of (1) is the value at $`P`$ of the linear interpolation of $`e`$ between $`A`$ and $`B`$. So affine functions satisfy (1), and the theorem says that no others do.

## 1. Proof of Theorem 1

**Frames.** Let $`G`$ be the set of positively oriented orthonormal frames $`g=(P,n,q)`$ of $`\mathbb R^3`$, so $`P\in S`$ and $`q=P\times n`$. This is a copy of $`\mathrm{SO}(3)`$. Let $`X,H,V`$ be the vector fields on $`G`$ given by

```math
\begin{aligned}
X&:\ P'=n,\ n'=-P,\ q'=0,\\
H&:\ P'=q,\ q'=-P,\ n'=0,\\
V&:\ n'=q,\ q'=-n,\ P'=0.
\end{aligned}
```

They commute with the action of rotations $`g\mapsto kg=(kP,kn,kq)`$. As differential operators they satisfy

```math
[X,H]=V,\qquad [V,H]=-X,\qquad [V,X]=H. \tag{2}
```

It is enough to check (2) on the coordinates of $`P`$, $`n`$ and $`q`$, for example $`XHn-HXn=0-H(-P)=q=Vn`$.

Let $`R(P,n,q)=(P,-n,-q)`$. This map preserves the invariant measure of $`G`$, and for a function $`f`$ on $`G`$

```math
V(f\circ R)=(Vf)\circ R,\qquad H(f\circ R)=-(Hf)\circ R,\qquad X(f\circ R)=-(Xf)\circ R. \tag{3}
```

We regard functions of $`P`$ alone as functions on $`G`$. For them $`Vf=0`$ and $`f\circ R=f`$.

**The functions.** For $`g=(P,n,q)`$ let $`\tau(g)>0`$ be the number with $`A(g):=P+\tau(g)n\in\partial K`$. Put $`u(g)=e(A(g))`$, $`\tau'=\tau\circ R`$ and $`u'=u\circ R`$. The chord of $`K`$ through $`P`$ in direction $`n`$ has the ends $`P+\tau n`$ and $`P-\tau'n`$, so (1) says

```math
m=\frac{\tau'u+\tau u'}{\tau+\tau'} .
```

Put

```math
\psi=\frac{u-m}{\tau}=\frac{u-u'}{\tau+\tau'},\qquad\text{so}\qquad u=m+\tau\psi,\quad \psi\circ R=-\psi. \tag{4}
```

The function $`\tau`$ is Lipschitz. To see this let $`r>0`$ be such that the closed $`r`$-neighbourhood of $`S`$ lies in $`K`$. For fixed $`P`$ the function $`\tau`$ is the radial function about $`P`$ of the convex body $`K`$, which contains the ball of radius $`r`$ about $`P`$, so it is Lipschitz in $`n`$ with a constant that depends only on $`r`$ and the diameter of $`K`$. For fixed $`n`$, and $`P_1\in\mathbb R^3`$ with $`w=P_1-P`$ and $`\sigma=|w|/r\lt1`$, the point

```math
P_1+(1-\sigma)\tau n=(1-\sigma)(P+\tau n)+\sigma\left(P+\tfrac{w}{\sigma}\right)
```

lies in $`K`$ because $`|w/\sigma|=r`$. So the distance to $`\partial K`$ in direction $`n`$ from $`P_1`$ is at least $`(1-\sigma)`$ times that from $`P`$, and the same holds with $`P`$ and $`P_1`$ exchanged. Hence $`\tau`$ is Lipschitz and bounded away from $`0`$, and therefore $`A`$, $`u`$, $`m`$ and $`\psi`$ are Lipschitz functions on $`G`$. By Rademacher's theorem they are differentiable almost everywhere.

**Moving the tangent line around a fixed point.** Consider the vector field $`D=\tau H-V`$ on $`G`$. Its integral curves satisfy

```math
P'=\tau q,\qquad n'=-q,\qquad q'=n-\tau P .
```

Fix $`g_0\in G`$ and let $`\tau_0=\tau(g_0)`$. Let $`g(s)`$ be the integral curve of the smooth field $`\tau_0H-V`$ with $`g(0)=g_0`$. Then $`(P+\tau_0n)'=\tau_0q-\tau_0q=0`$, so $`P+\tau_0n`$ stays equal to $`A(g_0)\in\partial K`$. Hence $`\tau(g(s))=\tau_0`$ for all $`s`$, and $`g(s)`$ is an integral curve of $`D`$. Along it $`\tau`$ and $`A`$ are constant, and so is $`u`$. Therefore $`D\tau=0`$ and $`Du=0`$ at every point of differentiability. By (4) and $`Vm=0`$, almost everywhere

```math
0=Du=Dm+\tau D\psi=\tau\left(Hm+\tau H\psi-V\psi\right).
```

So

```math
Hm+\tau H\psi-V\psi=0\quad\text{almost everywhere.} \tag{5}
```

Now compose (5) with $`R`$. By (3), $`(Hm)\circ R=-Hm`$, and since $`\psi\circ R=-\psi`$ we have $`(H\psi)\circ R=H\psi`$ and $`(V\psi)\circ R=-V\psi`$. Hence

```math
-Hm+\tau'H\psi+V\psi=0\quad\text{almost everywhere.} \tag{6}
```

The sum of (5) and (6) is $`(\tau+\tau')H\psi=0`$. Since $`\tau+\tau'>0`$, we get

```math
H\psi=0,\qquad V\psi=Hm\quad\text{almost everywhere.} \tag{7}
```

**Smoothing.** The body $`K`$ no longer occurs in (7). Let $`\omega_\eta\ge0`$ be smooth functions on $`\mathrm{SO}(3)`$ with integral $`1`$ whose supports shrink to the identity as $`\eta\to0`$, and put $`\psi_\eta(g)=\int\omega_\eta(k)\psi(kg)\,dk`$ and $`m_\eta(P)=\int\omega_\eta(k)m(kP)\,dk`$. These functions are smooth and converge uniformly to $`\psi`$ and $`m`$. Because $`X,H,V`$ and $`R`$ commute with $`g\mapsto kg`$ and the functions are Lipschitz, we may differentiate under the integral, so $`\psi_\eta`$ and $`m_\eta`$ satisfy (7) everywhere, and $`\psi_\eta\circ R=-\psi_\eta`$.

**The smooth case.** Write $`\psi,m`$ for $`\psi_\eta,m_\eta`$. By (2) and $`Vm=0`$ we have $`V(Xm)=Hm`$. So $`V(\psi-Xm)=0`$, which means that $`\psi-Xm`$ depends on $`P`$ only. By (3) it changes sign under $`R`$. So it is zero, $`\psi=Xm`$, and (7) gives

```math
HXm=0 .
```

We use (2) and $`Vm=0`$ three times. First, $`0=V(HXm)=H(VXm)-X(Xm)=HHm-XXm`$. Second, $`XHm=HXm+Vm=0`$ and $`VHm=HVm-Xm=-Xm`$. Third,

```math
XXXm=X(HHm)=H(XHm)+V(Hm)=-Xm. \tag{8}
```

The integral curves of $`X`$ project to the great circles $`\gamma(t)=\cos t\,P+\sin t\,n`$, and (8) says that $`y(t)=m(\gamma(t))`$ satisfies $`y'''=-y'`$. So $`y(t)=a+c_1\cos t+c_2\sin t`$. Here $`a=\frac12(m(Q)+m(-Q))`$ for each point $`Q`$ of the circle. Any two points of $`S`$ lie on a common great circle, so $`a`$ is the same for all circles. Then the function $`M(x)=|x|\,(m(x/|x|)-a)`$, $`M(0)=0`$, is linear on every two-dimensional subspace of $`\mathbb R^3`$. Hence it is additive and homogeneous, that is, linear. So there is $`b\in\mathbb R^3`$ with

```math
m(P)=a+\langle b,P\rangle,\qquad \psi(P,n,q)=Xm=\langle b,n\rangle .
```

**End of the proof.** We have $`m_\eta(P)=a_\eta+\langle b_\eta,P\rangle`$ and $`\psi_\eta=\langle b_\eta,n\rangle`$. Since $`m_\eta\to m`$ uniformly, $`a_\eta`$ and $`b_\eta`$ converge to some $`a`$ and $`b`$. So the original functions are $`m=a+\langle b,P\rangle`$ and $`\psi=\langle b,n\rangle`$, and

```math
e(A(g))=u=m+\tau\psi=a+\langle b,P+\tau n\rangle=a+\langle b,A(g)\rangle .
```

Each $`A\in\partial K`$ lies outside the closed unit ball, so there is a tangent line from $`A`$ to $`S`$, and $`A=A(g)`$ for some $`g`$. ∎

## 2. Problem 4

*Proof of Theorem A.* By translation and scaling let $`S`$ be the unit sphere about the origin. If $`A`$ lies in $`T_P`$, then $`|AP|^2=|A|^2-1`$. Put $`e(x)=|x|^2-1`$ on $`\partial K`$, a Lipschitz function. Let $`AB`$ be a chord of $`K`$ through $`P`$ in $`T_P`$, and $`s=|PA|`$, $`t=|PB|`$. The left side of (1) is

```math
\frac{ts^2+st^2}{s+t}=st=\lambda(P).
```

So Theorem 1 applies with $`m=\lambda`$. There are $`a`$ and $`b`$ with $`|x|^2-1=a+\langle b,x\rangle`$ on $`\partial K`$, so $`\partial K`$ is contained in

```math
\Sigma=\left\{x:\ \left|x-\tfrac b2\right|^2=1+a+\tfrac{|b|^2}4\right\}.
```

Since $`a+\langle b,P\rangle=\lambda(P)>0`$ for all $`P\in S`$, we have $`a>0`$, so the origin lies inside the sphere $`\Sigma`$. Every ray from the origin meets $`\Sigma`$ in one point and $`\partial K`$ in one point. Hence $`\partial K=\Sigma`$ and $`K`$ is a ball.

Conversely let $`K`$ be a ball with centre $`c`$ and radius $`\rho`$, and $`P`$ an interior point. Then $`|AP|\cdot|PB|=\rho^2-|P-c|^2`$ for all chords $`AB`$ through $`P`$. ∎

If $`\lambda`$ is constant, then $`b=0`$ and the ball is concentric with $`S`$. This contains Theorem 7 of the paper.

## 3. Problem 5

*Proof of Theorem B.* Let $`S`$ be an equireciprocal sphere of $`K`$ with constants $`\lambda(P)`$. Put $`e(x)=\sqrt{|x|^2-1}`$ on $`\partial K`$. This is a Lipschitz function because $`|x|`$ is bounded away from $`1`$ on $`\partial K`$. For a chord as above, $`e(A)=s`$ and $`e(B)=t`$, and the left side of (1) is

```math
\frac{ts+st}{s+t}=\frac{2}{\frac1s+\frac1t}=\frac2{\lambda(P)} .
```

By Theorem 1 there is an affine function $`\ell(x)=a+\langle b,x\rangle`$ with $`\sqrt{|x|^2-1}=\ell(x)`$ on $`\partial K`$ and $`\ell(P)=2/\lambda(P)>0`$ on $`S`$. The second statement gives $`a>|b|`$. If $`b\ne0`$, let $`\rho b/|b|`$ be the point of $`\partial K`$ in the direction of $`b`$. Then $`\rho>\sqrt{\rho^2-1}=a+\rho|b|>\rho|b|`$, so $`|b|\lt1`$. Thus $`a,b`$ satisfy the conditions in Theorem B.

Now let $`a,b`$ be any numbers with $`|b|\lt1`$ and $`|b|\lt a`$. The set $`E_{a,b}`$ is given by $`|x|^2-\langle b,x\rangle^2-2a\langle b,x\rangle\le1+a^2`$, whose quadratic part is positive definite and invariant under rotations about the line through $`0`$ and $`b`$. So $`E_{a,b}`$ is an ellipsoid of revolution, and a ball only if $`b=0`$. On the closed unit ball $`\ell>0`$, so this ball lies in the interior of $`E_{a,b}`$. If $`x\in E_{a,b}`$ and $`\ell(x)=0`$, then $`|x|\le1`$, which contradicts $`\ell>0`$ on the unit ball. So $`\ell>0`$ on the convex set $`E_{a,b}`$, and

```math
\partial E_{a,b}\subset\{x:\ |x|\ge1,\ \sqrt{|x|^2-1}=\ell(x)\}. \tag{9}
```

Each ray from the origin meets the set on the right in at most one point. Indeed, for a unit vector $`v`$ the function $`f(\rho)=a+\rho\langle b,v\rangle-\sqrt{\rho^2-1}`$ is convex on $`[1,\infty)`$ and tends to $`-\infty`$, so it is strictly decreasing. Both $`\partial E_{a,b}`$ and, for the body $`K`$ above, $`\partial K`$ are contained in this set and meet every ray from the origin. So $`\partial K=\partial E_{a,b}`$ and $`K=E_{a,b}`$.

It remains to show that $`S`$ is an equireciprocal sphere of $`E_{a,b}`$. Let $`P\in S`$, let $`n`$ be a unit vector with $`n\perp P`$, and let $`P+sn`$ and $`P-tn`$ with $`s,t>0`$ be the ends of the chord through $`P`$ in direction $`n`$. By (9), $`s=\ell(P+sn)=\ell(P)+s\langle b,n\rangle`$ and $`t=\ell(P)-t\langle b,n\rangle`$. So

```math
\frac1s+\frac1t=\frac{1-\langle b,n\rangle}{\ell(P)}+\frac{1+\langle b,n\rangle}{\ell(P)}=\frac2{\ell(P)},
```

which does not depend on $`n`$. ∎

In geometric terms, $`|x-P|=\ell(x)`$ for the boundary points $`x`$ of $`E_{a,b}`$ in $`T_P`$. So the section of $`E_{a,b}`$ by $`T_P`$ is an ellipse with a focus at $`P`$, or a circle about $`P`$. If $`\lambda`$ is constant, then $`b=0`$ and $`K`$ is a ball concentric with $`S`$, which is Theorem 9 of the paper.

**Higher dimensions.** Theorem 1, and with it Theorems A and B, holds in $`\mathbb R^d`$ for all $`d\ge3`$, with tangent hyperplanes. For a three-dimensional linear subspace $`L`$ apply Theorem 1 to $`K\cap L`$, $`S\cap L`$ and the restriction of $`e`$. The restriction of $`m`$ to every great circle has the form $`a+c_1\cos t+c_2\sin t`$, so the argument after (8) shows that $`m(P)=a+\langle b,P\rangle`$ on $`S`$. The affine function that belongs to $`L`$ is determined by its values on $`S\cap L`$, so $`e(A)=a+\langle b,A\rangle`$ for all $`A\in\partial K`$.

## 4. Planar bodies

In this section $`C\subset\mathbb R^2`$ is a convex body with the closed unit disc about $`0`$ in its interior. Let $`\rho(\varphi)>1`$ be the distance from $`0`$ to $`\partial C`$ in the direction $`\varphi`$, and write

```math
\rho(\varphi)=\frac1{\cos\beta(\varphi)},\qquad 0\lt\beta(\varphi)\lt\tfrac\pi2 .
```

The function $`\beta`$ is continuous with period $`2\pi`$. Let $`A`$ be the boundary point in direction $`\varphi`$. The tangent line from $`A`$ that touches the unit circle at the point $`P`$ in direction $`\varphi+\beta(\varphi)`$ meets $`\partial C`$ again in a point $`B`$ in some direction $`T\varphi`$. We have $`|AP|=\tan\beta(\varphi)`$, $`|PB|=\tan\beta(T\varphi)`$ and

```math
T\varphi=\varphi+\beta(\varphi)+\beta(T\varphi). \tag{10}
```

Every chord of $`C`$ tangent to the unit circle arises in this way, and the angle $`AOB`$ is $`T\varphi-\varphi\in(0,\pi)`$.

**Lemma 2.** Suppose that the unit circle is an equipotential circle of $`C`$ with constant $`\lambda`$, and put $`f=\rho^{-2}`$. If $`\lambda\ne1`$, then $`\rho`$ is constant. If $`\lambda=1`$, then $`f(\varphi)+f\left(\varphi+\frac\pi2\right)=1`$ for all $`\varphi`$.

*Proof.* Let $`h(x)=\arctan(\lambda\cot x)`$ for $`0\lt x\lt\frac\pi2`$. Then $`h(h(x))=x`$ and $`\beta(T\varphi)=h(\beta(\varphi))`$. Put $`s(\varphi)=\beta(\varphi)+h(\beta(\varphi))`$. By (10), $`T\varphi=\varphi+s(\varphi)`$, so $`T:\mathbb R\to\mathbb R`$ is continuous and $`T(\varphi+2\pi)=T\varphi+2\pi`$. It is injective, because $`B`$ determines $`A`$ by the other tangent line from $`B`$. So $`T`$ is increasing. Moreover $`s(T\varphi)=h(\beta(\varphi))+h(h(\beta(\varphi)))=s(\varphi)`$, and therefore $`T^k\varphi=\varphi+k\,s(\varphi)`$ for all $`k\ge0`$.

Suppose that $`s(\varphi_1)\lt s(\varphi_2)`$. Since $`s`$ has period $`2\pi`$ we may take $`\varphi_2\le\varphi_1`$. Then $`T^k\varphi_2\le T^k\varphi_1`$, that is, $`k(s(\varphi_2)-s(\varphi_1))\le\varphi_1-\varphi_2`$ for all $`k`$, which is false for large $`k`$. So $`s`$ is constant.

If $`\lambda=1`$, then $`h(x)=\frac\pi2-x`$ and $`s=\frac\pi2`$. So $`\beta\left(\varphi+\frac\pi2\right)=\frac\pi2-\beta(\varphi)`$, and $`\cos^2\beta(\varphi)+\cos^2\beta\left(\varphi+\frac\pi2\right)=1`$. If $`\lambda\ne1`$, let $`z=\tan\beta(\varphi)`$. Then

```math
\tan s=\frac{z+\lambda/z}{1-\lambda},
```

so $`z+\lambda/z`$ is constant, and $`z`$ takes at most two values. Since $`\beta`$ is continuous, it is constant. ∎

This is a form of Theorem 1 of the paper. We included a proof because the next argument needs the case $`\lambda=1`$ in this form.

*Proof of Theorem C.* Let $`B`$ be the unit ball about $`O=0`$. For a unit vector $`v`$ let $`\rho(v)`$ be the distance from $`0`$ to $`\partial K`$ in direction $`v`$, and $`f(v)=\rho(v)^{-2}`$, a continuous function on the unit sphere. By Lemma 2 each great circle $`\Gamma`$ has one of two types:

- $`f`$ is constant on $`\Gamma`$, or
- $`f(v)+f(w)=1`$ for all orthogonal $`v,w\in\Gamma`$.

Suppose that $`f`$ is not constant. Take two points where $`f`$ has different values and a great circle $`\Gamma_0`$ through them. Let $`z`$ be a unit vector orthogonal to the plane of $`\Gamma_0`$. For $`v\in\Gamma_0`$ consider the great circle through $`v`$ and $`z`$. By its type, $`f(v)=f(z)`$ or $`f(v)=1-f(z)`$. So $`f`$ takes at most two values on $`\Gamma_0`$. Since $`f`$ is continuous and $`\Gamma_0`$ is connected, $`f`$ is constant on $`\Gamma_0`$, a contradiction. So $`f`$ is constant and $`K`$ is a ball about $`O`$. ∎

*Proof of Theorem D.* Let $`B`$ be the unit disc and $`C=K`$. The condition says $`T\varphi=\varphi+\alpha`$, so by (10) it is equivalent to

```math
\beta(\varphi)+\beta(\varphi+\alpha)=\alpha\quad\text{for all }\varphi .
```

Indeed, if this equation holds, then the point of $`\partial K`$ in direction $`\varphi+\alpha`$ lies on the tangent line at the point in direction $`\varphi+\beta(\varphi)`$, on the other side of it. With $`\beta=\frac\alpha2+\gamma`$ the equation becomes

```math
\gamma(\varphi+\alpha)=-\gamma(\varphi). \tag{11}
```

If $`\alpha/(2\pi)`$ is irrational, then $`\gamma`$ has the periods $`2\alpha`$ and $`2\pi`$, which generate a dense subgroup of $`\mathbb R`$. So $`\gamma`$ is constant, and it is $`0`$ by (11). If $`\alpha=2\pi p/q`$ with $`q`$ odd, then $`\gamma(\varphi)=\gamma(\varphi+q\alpha)=(-1)^q\gamma(\varphi)=-\gamma(\varphi)`$, so $`\gamma=0`$. In both cases $`\beta`$ is constant and $`K`$ is a disc about $`O`$.

Let $`\alpha=2\pi p/q`$ in lowest terms with $`q`$ even. Then $`p`$ is odd. Since $`0\lt\alpha\lt\pi`$ and $`\alpha\ne\frac\pi2`$, we have $`q\ne2`$ and $`q\ne4`$, so $`q\ge6`$. For small $`\varepsilon>0`$ let

```math
\gamma(\varphi)=\varepsilon\cos\frac{q\varphi}2,\qquad \frac1{\rho(\varphi)}=\cos\left(\frac\alpha2+\varepsilon\cos\frac{q\varphi}2\right).
```

Here $`\gamma`$ has period $`4\pi/q`$, hence also $`2\pi`$, and $`\frac q2\alpha=\pi p`$ is an odd multiple of $`\pi`$, so (11) holds. A closed curve given by $`\rho`$ bounds a convex body if $`\frac1\rho+\left(\frac1\rho\right)''>0`$. As $`\varepsilon\to0`$ the left side converges uniformly to $`\cos\frac\alpha2>0`$. For small $`\varepsilon`$ we also have $`0\lt\beta\lt\frac\pi2`$. So for all small $`\varepsilon`$ we get a convex body $`K`$ with the required property, and these bodies are different for different $`\varepsilon`$ and are not discs about $`O`$.

It remains to show that a body $`K`$ with the property, for this $`\alpha`$, that is an ellipse or a disc is a disc about $`O`$. Since $`p`$ is invertible modulo $`q`$, there is an integer $`k`$ with $`kp\equiv1`$ modulo $`q`$, and $`k`$ is odd. By (11), $`\gamma(\varphi+2\pi/q)=(-1)^k\gamma(\varphi)=-\gamma(\varphi)`$. So $`\gamma`$ has period $`4\pi/q`$, and $`K`$ is invariant under the rotation about $`O`$ by $`4\pi/q`$, which has order $`q/2\ge3`$. Then the centre of the ellipse $`K`$ is $`O`$, and an ellipse with a rotational symmetry of order at least $`3`$ is a disc. ∎

For $`\alpha=\frac\pi2`$ equation (11) has $`q=4`$, and the solutions include the ellipses with $`\frac1{x_0^2}+\frac1{y_0^2}=1`$ for the semi-axes $`x_0,y_0`$. This is the case that Problem 1 leaves out.
