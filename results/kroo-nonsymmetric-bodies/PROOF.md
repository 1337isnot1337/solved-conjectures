# Homogeneous approximation on convex bodies that are not symmetric

Claude and Cinna Davis · 27 December 2026 · [Issue #3509](https://github.com/1337isnot1337/solved-conjectures/issues/3509)

The source of the problem is A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5.

Let $`H_n`$ be the space of real homogeneous polynomials of degree $`n`$ on $`\mathbb R^d`$, together with zero, and let $`d\ge2`$. A compact set $`S\subset\mathbb R^d`$ has the **homogeneous approximation property** if for every $`f\in C(S)`$ there are $`h_n\in H_n`$ and $`g_{n+1}\in H_{n+1}`$ with $`h_n+g_{n+1}\to f`$ uniformly on $`S`$ as $`n\to\infty`$. For a convex body $`K`$ the property is considered on $`\partial K`$.

Kroó asked for a non-symmetric convex body with the property (Problem 7), for one without it (Problem 8), and whether a ball $`B(a,1)`$ with $`a\ne0`$ has it (Problem 9).

**Theorem 1.** Let $`a\in\mathbb R^d`$. The sphere $`\partial B(a,1)`$ has the homogeneous approximation property if and only if $`|a|\ne1`$.

**Theorem 2.** Let $`K`$ be a convex polytope with the origin in its interior and $`K\ne-K`$. Then $`\partial K`$ does not have the property. The constant function $`1`$ is not a uniform limit of sums $`h_n+g_{n+1}`$, even along a subsequence of degrees.

**Theorem 3.** Let $`K`$ be a convex body with the origin in its interior such that $`\partial K`$ has the property. If $`v\in\partial K`$ and $`-v\notin K`$, then $`\partial K`$ is a $`C^\infty`$ hypersurface near $`v`$.

## 1. Balls

If $`|a|=1`$ then $`0\in\partial B(a,1)`$. For $`n\ge1`$ every element of $`H_n+H_{n+1}`$ vanishes at the origin, so a limit $`f`$ has $`f(0)=0`$ and the property fails.

Let $`|a|\ne1`$, $`S=\partial B(a,1)`$ and $`c=1-|a|^2\ne0`$. On $`S`$ we have $`|x|^2-2a\cdot x=c`$. With $`L(x)=-2a\cdot x/c\in H_1`$ and $`Q(x)=|x|^2/c\in H_2`$ this says
```math
 L+Q=1\qquad\text{on }S.
```

*Claim.* For every $`n\ge0`$ there are $`u_n\in H_n`$ and $`v_{n+1}\in H_{n+1}`$ with $`u_n+v_{n+1}=1`$ on $`S`$.

For $`n=0`$ take $`u_0=1`$, $`v_1=0`$. Given the pair for $`n`$, on $`S`$ we have
```math
 1=u_n(L+Q)+v_{n+1}=(u_nL+v_{n+1})+u_nQ,
```
where $`u_nL+v_{n+1}\in H_{n+1}`$ and $`u_nQ\in H_{n+2}`$. This is a pair for $`n+1`$.

Let $`g\in H_j`$ and $`n\ge j`$. On $`S`$ we get $`g=g\,u_{n-j}+g\,v_{n-j+1}\in H_n+H_{n+1}`$. By linearity, every polynomial of degree at most $`n`$ agrees on $`S`$ with an element of $`H_n+H_{n+1}`$. The Weierstrass theorem gives the property. $`\square`$

The proof also shows that the error of approximation from $`H_n+H_{n+1}`$ on $`S`$ is at most the error from all polynomials of degree $`n`$. It works for every compact subset of a quadric $`\{L+Q=1\}`$ with $`L\in H_1`$ and $`Q\in H_2`$. In particular every ellipsoid whose boundary does not contain the origin has the property.

## 2. The two gauge identities

From now on $`K`$ is a convex body with the origin in its interior. Let $`p(x)=\min\{t\ge0:x\in tK\}`$ be its gauge and $`\check p(x)=p(-x)`$. Both are convex, positively homogeneous of degree one, continuous, and positive for $`x\ne0`$. We have $`p=1`$ exactly on $`\partial K`$, and $`-v\notin K`$ means $`\check p(v)>1`$.

Suppose $`h_n\in H_n`$, $`g_{n+1}\in H_{n+1}`$ and put $`F_n=(h_n+g_{n+1})|_{\partial K}`$. For $`x\ne0`$, evaluating at $`x/p(x)`$ gives
```math
 g_{n+1}(x)+p(x)h_n(x)=p(x)^{n+1}F_n\big(x/p(x)\big). \tag{1}
```
Using the same identity at $`-x`$ and the parity of the polynomials,
```math
 g_{n+1}(x)-\check p(x)h_n(x)=(-1)^{n+1}\check p(x)^{n+1}F_n\big(-x/\check p(x)\big). \tag{2}
```
Subtracting,
```math
 (p+\check p)\,h_n=p^{n+1}F_n(x/p)+(-1)^n\check p^{\,n+1}F_n(-x/\check p). \tag{3}
```

## 3. Polytopes

**Proposition 4.** Let $`K`$ be a convex polytope with the origin in its interior. Let $`v`$ be a point in the relative interior of a face of dimension $`d-2`$ with $`-v\notin K`$. If $`f\in C(\partial K)`$ is the uniform limit of $`h_n+g_{n+1}`$ along an infinite set of degrees $`n`$, then
```math
 f\big(-v/p(-v)\big)=0.
```

*Proof.* Near $`v`$ the gauge is $`\max(l_1,l_2)`$ for two different linear functionals with $`l_1(v)=l_2(v)=1`$, one for each facet that contains $`v`$. Choose $`w`$ with $`l_2(w)-l_1(w)=\kappa>0`$ and restrict everything to the line $`x(t)=v+tw`$. For small $`|t|`$ we have $`p=l_1`$ if $`t\le0`$, $`p=l_2`$ if $`t\ge0`$, and $`l_2-l_1=\kappa t`$.

Write $`\check p(v)=e^{A}`$ with $`A>0`$. Suppose $`f(-v/\check p(v))\ne0`$. Choose $`\tau>0`$ such that for $`|t|\le\tau`$ the formulas above hold, $`p\le e^{A/8}`$, $`\check p\ge e^{7A/8}`$, and $`|f(-x(t)/\check p(x(t)))|\ge2c`$ for some $`c>0`$. The functions $`F_n`$ are bounded by some $`C\geq 1`$, and $`|F_n(-x/\check p)|\ge c`$ on this range for all large $`n`$ in the given set. The right side of (3) is at least $`c\check p^{\,n+1}-Cp^{n+1}\ge\frac c2\check p^{\,n+1}`$ in absolute value for large $`n`$, and $`p+\check p\le2\check p`$. So
```math
 |h_n(x(t))|\ge\frac c4\,\check p^{\,n}\ge\frac c4e^{7An/8}\qquad(|t|\le\tau). \tag{4}
```
Consider $`q_n(t)=g_{n+1}(x(t))+l_1(x(t))h_n(x(t))`$, a polynomial in $`t`$ of degree at most $`n+1`$. For $`-\tau\le t\le0`$ identity (1) gives $`|q_n(t)|=|p^{n+1}F_n|\le Ce^{(n+1)A/8}`$. By Chebyshev’s extremal inequality outside an interval, for $`t>0`$,
```math
 |q_n(t)|\le Ce^{(n+1)A/8}\,T_{n+1}\!\left(1+\frac{2t}\tau\right)\le C\exp\left((n+1)\left(\frac A8+2\sqrt{t/\tau}\right)\right),
```
where we used $`T_m(\cosh s)=\cosh ms`$ and $`\cosh s\ge1+s^2/2`$. Fix $`t\in(0,\tau]`$ with $`2\sqrt{t/\tau}\le A/8`$. Then $`|q_n(t)|\le Ce^{(n+1)A/4}`$. On the other hand (1) gives $`g_{n+1}=p^{n+1}F_n-l_2h_n`$ at $`x(t)`$, hence $`q_n(t)=p^{n+1}F_n-\kappa t\,h_n`$, and by (4)
```math
 |q_n(t)|\ge\frac{c\kappa t}4e^{7An/8}-Ce^{(n+1)A/8}.
```
For large $`n`$ the two bounds contradict each other. $`\square`$

*Proof of Theorem 2.* If $`-v\in K`$ for every vertex $`v`$ of $`K`$, then $`-K\subset K`$ and so $`K=-K`$. Hence some vertex $`v_0`$ has $`-v_0\notin K`$. Since $`d\ge2`$, the vertex lies in a face of dimension $`d-2`$ (the vertex itself when $`d=2`$), and points $`v`$ of the relative interior of that face close to $`v_0`$ also satisfy $`-v\notin K`$. By Proposition 4 every limit along a subsequence vanishes at $`-v/p(-v)`$. The constant $`1`$ does not. $`\square`$

For example, the property fails for every triangle that contains the origin in its interior.

## 4. Smoothness

*Proof of Theorem 3.* Let $`1=\lim(h_n+g_{n+1})`$ uniformly on $`\partial K`$, for $`n\ge n_0`$, so $`F_n\to1`$ uniformly. Let $`v\in\partial K`$ with $`\check p(v)>1=p(v)`$, and let $`U`$ be a ball around $`v`$ on whose closure $`p/\check p\le\rho<1`$ and $`x\neq 0`$. By (3), after increasing $`n_0`$,
```math
 c\,\check p^{\,n}\le|h_n|\le C\check p^{\,n}\quad\text{on }U,\qquad n\ge n_0. \tag{5}
```
Put $`R_n=-g_{n+1}/h_n`$ on $`U`$. By (1) and (5), $`|p-R_n|=|p^{n+1}F_n/h_n|\le C\rho^n`$. Write $`(h',g')`$ for the pair belonging to $`n+1`$, so that $`h'\in H_{n+1}`$ and $`g'\in H_{n+2}`$. Then
```math
 D_n:=R_{n+1}-R_n=\frac{W_n}{h_nh'},\qquad W_n=g_{n+1}h'-g'h_n\in H_{2n+2},
```
and $`|D_n|\le C\rho^n`$, so $`|W_n|\le C\rho^n\check p^{\,2n+1}`$ on $`U`$.

Let $`U'`$ be the concentric ball of half the radius. For $`x\in U'`$ and large $`n`$ the ball $`B(x,1/n)`$ lies in $`U`$. On it $`\check p`$ varies by a factor $`1+O(1/n)`$, so $`\check p^{\,n}`$ varies by a bounded factor. Markov’s inequality on segments parallel to the axes, applied repeatedly on shrinking balls, bounds the derivatives of a polynomial $`P`$ of degree $`m`$ by $`|\partial^\beta P(x)|\le C_\beta(nm^2)^{|\beta|}\max_{B(x,1/n)}|P|`$. Therefore, at $`x`$,
```math
 |\partial^\beta h_n|\le C_\beta n^{3|\beta|}\check p^{\,n},\quad|\partial^\beta h'|\le C_\beta n^{3|\beta|}\check p^{\,n+1},\quad|\partial^\beta W_n|\le C_\beta n^{3|\beta|}\rho^n\check p^{\,2n+1}.
```
With the lower bound in (5), the quotient rule gives $`|\partial^\beta D_n|\le C_\beta n^{3|\beta|}\rho^n`$ on $`U'`$ for all large $`n`$. These bounds are summable in $`n`$ for every $`\beta`$. Since $`p=R_m+\sum_{n\ge m}D_n`$ on $`U'`$ for a fixed large $`m`$ and $`R_m`$ is a quotient of polynomials with nonvanishing denominator, $`p`$ is $`C^\infty`$ on $`U'`$. By homogeneity $`x\cdot\nabla p(x)=p(x)`$, so $`\nabla p\ne0`$ and $`\partial K=\{p=1\}`$ is a $`C^\infty`$ hypersurface near $`v`$. $`\square`$

Theorem 3 rules out, for instance, every half ball with the origin in its interior. Let $`E`$ be the edge of its flat face, a sphere of dimension $`d-2`$ and radius $`1`$. The set $`-E`$ lies in a parallel hyperplane on the other side of the origin, which meets the half ball in a ball of radius less than $`1`$ or not at all. So some $`v\in E`$ has $`-v\notin K`$, and $`\partial K`$ is not smooth at $`v`$. The theorem does not decide which smooth non-symmetric bodies other than ellipsoids have the property.
