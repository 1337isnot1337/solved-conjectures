# Which logarithmic spirals inscribe a square?

OpenAI Codex and Cinna Davis

[Paloviita, §5, Problem 1](https://doi.org/10.5281/zenodo.24790576) asks whether the logarithmic spirals containing a square have only countably many possible pitches. We give a classification by integers for all positive pitches, and a counting asymptotic. [Schulz, v241](https://github.com/HiroSakuraba/Toeplitz.-Round-peg/blob/b02423bd82a61e73397ef7e3dc9da7936206aab1/research/v241-log-spiral-classification.md) already classifies pitches at least $`3/50`$ by a computer-assisted proof, including the largest pitch. The all-pitch argument below is analytical.

Put

```math
 S_\kappa=\{\exp((-\kappa+i)t):t\in\mathbb R\},\qquad
 \kappa\gt0,\quad \lambda=1/\kappa.
```

Call a pitch resonant if four points of $`S_\kappa`$ are the vertices of a square. At a given pitch count squares up to the similarities induced by translating $`t`$. Every orbit has representatives arbitrarily near zero. Adjoining zero does not add any squares, since two corners adjacent to a corner at zero would have the same modulus.

**Theorem.** The resonant pitches form a countably infinite set, finite above each positive threshold. The rule in Section 1 gives each orbit exactly once. Every solution is nonsingular in the two normalized shape variables and the reciprocal pitch. If $`N(T)`$ counts all orbits at pitches at least $`1/T`$, then

```math
 N(T)\sim C T^3
```

for the finite strictly positive constant in Section 6. We count orbits here, allowing different orbits to have the same pitch. The only accumulation point of the pitches is zero.

## 1. The rule

Choose a sign $`\chi`$ and two integers $`n_1,n_2`$ as follows.

* For $`\chi=1`$ take $`n_1\ge1`$, $`n_2\ge0`$.
* For $`\chi=-1`$ take $`n_1\ge0`$, $`n_2\ge1`$.

Set $`p_j=2\pi n_j`$ and

```math
 w_1=p_1-\chi\pi/4,\qquad w_2=p_2+\chi\pi/2 .
```

The following functions are defined for $`0\lt t\lt\sqrt2-1`$:

```math
 a_*(t)=\log\frac{\sqrt2}{1+t},\qquad
 b_*(t)=\log\frac{1+t}{1-t},\qquad
 c_*(t)=\log\frac{1-t}{\sqrt2\,t}.
```

Determine $`t`$ by $`a_*(t)/b_*(t)=w_1/w_2`$. There is exactly one choice since the ratio decreases strictly from infinity to zero. Write

```math
 \lambda_*=\frac{w_1}{a_*(t)}=\frac{w_2}{b_*(t)},\qquad
 M=\lambda_*c_*(t)-5\chi\pi/4 .
```

There are two lists. In each list take every integer $`n_3`$ such that $`2\pi n_3`$ lies strictly between the indicated numbers, in either order.

* Interior list: $`M`$ and $`p_1-\chi\pi`$.
* Exterior list: $`M`$ and $`p_1-2\chi\pi`$.

Each entry gives one orbit. Its reciprocal pitch is the unique $`\lambda\gt\lambda_*`$ where the strictly monotone function in Section 5 takes the value $`2\pi n_3`$. The choice of list is part of the entry.

## 2. Normalizing the square

Take the vertices of a fixed square in the following order, with labels chosen to simplify the formulas for their distances:

```math
 v_0=1+i,\qquad v_1=-1+i,\qquad v_2=-1-i,\qquad v_3=1-i .
```

Carry the given square onto this one by a similarity, allowing reflection. Let $`q=x+iy`$ denote the image of the spiral pole. There is a unique choice with $`x\gt y\gt0`$. Indeed the eight symmetries give this sector as fundamental region, and a point on a dividing line is equidistant from two vertices, impossible on the spiral. Write $`\chi=1`$ for a direct similarity and $`\chi=-1`$ for an indirect one.

Put $`d_j=|v_j-q|`$. The distances decrease strictly in the order $`2,1,3,0`$, since the successive drops of their squares are $`4y,4(x-y),4y`$. Let

```math
 a=\log(d_2/d_1),\qquad b=\log(d_1/d_3),\qquad c=\log(d_3/d_0).
```

Write $`\delta_1,\delta_2,\delta_3`$ for the consecutive directed angles between the four vectors $`v_j-q`$ in that same order. Take the representatives

```math
 -\pi\lt\delta_1\lt0,\qquad 0\lt\delta_2\lt\pi,\qquad 0\lt\delta_3\lt2\pi .
```

The first two determinants are $`-2(1+x)`$ and $`2(x+y)`$. For the last pair the determinant is $`2(1-x)`$, and when it vanishes the vectors are opposite since $`y\lt x=1`$. Thus the three choices are continuous throughout the sector.

The spiral equations are exactly

```math
 P_1=\lambda a-\chi\delta_1=p_1,\qquad
 P_2=\lambda b-\chi\delta_2=p_2,\qquad
 P_3=\lambda c-\chi\delta_3=2\pi n_3 . \tag{1}
```

Indeed the four quantities $`\lambda\log d_j+\chi\arg(v_j-q)`$ must coincide modulo $`2\pi`$. Conversely one rotation after translating the pole to zero and reflecting if necessary makes them all zero modulo $`2\pi`$, giving the required spiral. Any two choices differ by a direct similarity fixing zero and preserving $`S_\kappa`$, hence by a translation of the spiral parameter. The ranges of the first two angles give exactly the restrictions on $`n_1,n_2`$ used in Section 1 as necessary conditions.

## 3. Nonsingularity away from the circumcircle

The Jacobian of $`(P_1,P_2)`$ in $`(x,y)`$ is invertible off $`|q|=\sqrt2`$. The Jacobian of $`(P_1,P_2,P_3)`$ in $`(x,y,\lambda)`$ is also invertible there.

To see both assertions, use local arguments and write $`h_j=\lambda\log d_j+\chi\arg(v_j-q)`$. Up to a common invertible linear map, the gradients in $`x,y`$ of the $`h_j`$ are the vectors $`(v_j-q)/d_j^2`$. By inversion centered at $`q`$, the first three are collinear exactly when their circumcircle contains $`q`$. This proves the first assertion.

For the second, form four rows $`(1,\partial_x h_j,\partial_y h_j,\partial_\lambda h_j)`$ and multiply each row by $`d_j^2`$. Taking consecutive differences before the multiplication shows that invertibility of the original matrix is the required condition. Up to invertible column operations the new rows are

```math
 (d_j^2,\ \mathop{\mathrm{Re}}(v_j-q),\ \mathop{\mathrm{Im}}(v_j-q),\ d_j^2\log d_j).
```

Use $`d_j^2=2-|q|^2-2q\cdot(v_j-q)`$, viewing complex numbers as real vectors. Off the circumcircle the first three columns span the affine functions on the four vertices. Their annihilator is generated by alternating signs in cyclic order. But

```math
 d_2^2\log d_2+d_0^2\log d_0\gt d_1^2\log d_1+d_3^2\log d_3 .
```

Indeed the two pairs of squared distances have the same sum, the first pair is strictly more spread out, and $`s\log s`$ is strictly convex. This proves the claim. A related determinant for power spirals is in [Paloviita, §3.2](https://doi.org/10.5281/zenodo.24790576).

## 4. The circumcircle and its arithmetic obstruction

On $`|q|=\sqrt2`$ elementary inscribed angles give

```math
 (\delta_1,\delta_2,\delta_3)=(-\pi/4,\pi/2,5\pi/4).
```

For example the third pair has equal negative determinant and dot product there. Also

```math
 d_1=(d_2+d_0)/\sqrt2,\qquad d_3=(d_2-d_0)/\sqrt2 .
```

For a direct verification write $`q=\sqrt2\exp(i\theta)`$ with $`0\lt\theta\lt\pi/4`$ and $`u=(\pi/4-\theta)/2`$. Then $`d_2,d_0`$ are $`2\sqrt2`$ times $`\cos u,\sin u`$ respectively, and the other two distances follow from the same chord formula. Thus $`t=d_0/d_2`$ parametrizes this arc bijectively by the interval of Section 1. Here $`(a,b,c)=(a_*(t),b_*(t),c_*(t))`$. The first two equations in (1) hold on the circle only at the unique point and reciprocal pitch specified in Section 1.

**No solution of all three equations lies on the circle.** Otherwise the distances in descending order, divided by the largest, would be

```math
 1,\ \rho^m,\ \rho^n,\ \rho^p,\qquad
 \rho=\exp(-\pi/(4\lambda)),\qquad 0\lt m\lt n\lt p
```

with integral exponents, since all three phase jumps in (1) use multiples of $`\pi/4`$. The chord formulas give

```math
 2\rho^{2m}=(1+\rho^p)^2,\qquad 2\rho^{2n}=(1-\rho^p)^2 .
```

In particular $`\rho`$ is an algebraic unit, since it satisfies the monic polynomial $`1+X^{2p}-X^{2m}-X^{2n}`$ with constant term one. Every conjugate $`z`$ satisfies both chord equations. Taking absolute values of those two equations and adding gives

```math
 1+|z|^{2p}=|z|^{2m}+|z|^{2n}.
```

Descartes' rule of signs gives at most two positive roots of $`1+X^p-X^m-X^n`$, and they already include $`\rho^2`$ and $`1`$. All conjugates have modulus at most one, with $`\rho`$ itself strictly smaller. This contradicts the absolute norm of a unit. In particular $`M`$ in Section 1 is never an integer multiple of $`2\pi`$.

## 5. Continuing the first two equations

Fix $`\chi,n_1,n_2`$ as in Section 1. We claim the following for the first two equations in (1).

* For $`0\lt\lambda\lt\lambda_*`$ there are no solutions.
* For $`\lambda=\lambda_*`$ there is just the circumcircle point.
* For each $`\lambda\gt\lambda_*`$ there is exactly one solution on each side of the circumcircle.

First, at bounded $`\lambda`$ no solution can escape the sector. At any finite boundary point with $`y=0`$ the first log ratio vanishes but $`\delta_1`$ is strictly between $`-\pi`$ and zero. At $`x=y\gt0`$ the second log ratio vanishes but $`\delta_2`$ is strictly between zero and $`\pi`$, including at the corner $`q=v_0`$. At infinity both ratios tend to zero and both angles tend to zero, while at least one of $`p_1,p_2`$ is positive. The log ratios $`a,b`$ are bounded throughout, by continuity on the closed sector and the limits at infinity. Hence for sufficiently small $`\lambda`$ there are no solutions, since an equation with $`p_j\ge2\pi`$ cannot hold.

Off $`\lambda_*`$ the number of solutions on each side is locally constant. In fact the preceding boundary checks and Section 4 give compactness of the solution set over each compact interval avoiding $`\lambda_*`$. Each fiber is finite by Section 3, and local continuation and uniqueness give the assertion. Thus there are no solutions below $`\lambda_*`$, and any off-circle solution at $`\lambda_*`$ itself would also continue below it.

It remains to count solutions for large $`\lambda`$. Since $`a,b`$ must tend to zero, the only possible limits are zero and infinity. Use the coordinate $`u=q`$ near zero and $`u=2q/|q|^2`$ near infinity. In both coordinates the ratios giving $`a,b`$ are identical functions of $`u`$ by inversion. Writing $`u=X+iY`$, we have

```math
 a=Y+O(|u|^2),\qquad b=X-Y+O(|u|^2).
```

The angles extend smoothly to $`u=0`$ on suitable local branches, with limits

```math
 (-\pi/2,\pi,\pi/2)\quad\text{near zero},\qquad
 (0,0,2\pi)\quad\text{near infinity}.
```

Near infinity one can take the arguments of ratios of $`1-v_j\overline u/2`$. The implicit function theorem applied at $`u=0`$, $`\mu=0`$ to

```math
 (a,b)=\mu(p_1+\chi\delta_1,p_2+\chi\delta_2),\qquad \mu=1/\lambda
```

gives exactly one local solution in each chart. We verify it is in the sector for small positive $`\mu`$. Near zero both limiting coefficients of $`\mu`$ are positive, hence $`a,b\gt0`$. Near infinity this is still true if $`n_1,n_2`$ are positive. If $`n_1=0`$, then $`\chi=-1`$ and $`X/\mu\to p_2\gt0`$, so $`x\gt0`$, $`\delta_1\lt0`$ and $`a\gt0`$, while $`b\gt0`$ follows from $`p_2`$. If $`n_2=0`$, then $`\chi=1`$ and $`X/\mu,Y/\mu\to p_1\gt0`$, so $`\delta_2\gt0`$, $`b\gt0`$ and again $`a\gt0`$. The inequalities $`a,b\gt0`$ are exactly $`x\gt y\gt0`$. This proves the claim.

Each of the two branches continues smoothly for $`\lambda\gt\lambda_*`$. Both approach the unique circle point as $`\lambda`$ decreases to $`\lambda_*`$. On either branch the derivative of $`P_3`$ with respect to $`\lambda`$ cannot vanish, by the full Jacobian calculation of Section 3. Its limiting value at the circle is $`M`$. At the other end we have $`c=Y+O(|u|^2)`$, so $`\lambda(c-a)\to0`$ because $`u=O(1/\lambda)`$. Hence

```math
 P_3=p_1+\chi(\delta_1-\delta_3)+o(1).
```

The limits are exactly the other two endpoints of the lists in Section 1. Strict monotonicity proves the classification. For bounded $`\lambda`$ there are only finitely many possibilities for the first two integers, since $`a,b`$ are bounded. Each list is finite. This proves local finiteness, including finiteness above each positive pitch threshold.

## 6. Counting the orbits

Define a bounded open region $`D`$ by

```math
 (a,b)=s(a_*(t),b_*(t)),\qquad 0\lt s\lt1,\qquad 0\lt t\lt\sqrt2-1 .
```

It is bounded by the coordinate axes and a strictly decreasing arc. The parameters $`s,t`$ are unique by the ratio test of Section 1. On this region set

```math
 L(a,b)=s c_*(t),\qquad
 F(a,b)=-\tfrac12\log\big(1-e^{2b}(e^{2a}-1)\big).
```

For any realized ratios, including on the circle, $`c=F(a,b)`$ by $`d_2^2+d_0^2=d_1^2+d_3^2`$. The formula is defined on $`D`$ since the argument of the logarithm stays positive as one moves from the circle ratios toward zero. Also $`0\lt F(a,b)\lt L(a,b)`$ on $`D`$. Along each ray the function $`e^{2s(a_*+b_*)}-e^{2s b_*}`$ is strictly convex and increasing in $`s\ge0`$, so $`F`$ is strictly convex along the ray and vanishes at the origin.

We claim

```math
 C=\frac{4}{(2\pi)^3}\int_D \big(L(a,b)-F(a,b)\big)\,da\,db . \tag{2}
```

To count at $`\lambda\le T`$, fix $`\chi`$ and one of the two lists. The pairs of integers with $`\lambda_*\lt T`$ correspond to the points of the shifted square grid

```math
 (a,b)=(w_1/T,w_2/T)\in D
```

of spacing $`2\pi/T`$. Indeed $`s=\lambda_*/T`$ there, and positivity of $`w_1,w_2`$ gives exactly the integer restrictions of Section 1. The starting value $`M`$ of $`P_3`$ is $`T L(a,b)-5\chi\pi/4`$. At $`\lambda=T`$ the actual ratios $`\widetilde a,\widetilde b`$ differ from $`a,b`$ by $`O(1/T)`$, since all angles are bounded. The value of $`P_3`$ there is $`T F(\widetilde a,\widetilde b)+O(1)`$. On the part with $`b\ge\eta`$ for fixed $`\eta\gt0`$, $`F`$ is smooth on a neighborhood of the compact closure, because the circle ratios stay away from $`t=0`$. Therefore the number contributed by a grid point is

```math
 \frac{T}{2\pi}\big(L(a,b)-F(a,b)\big)+O_\eta(1).
```

This counts multiples of $`2\pi`$ between the starting and ending values, allowing the latter. After division by $`T^3`$ the sums on this part converge by ordinary Riemann sums.

For the omitted strip we use the full list as an upper bound. Its length in phase is at most $`T L(a,b)+O(T+1)`$ since $`a`$ is bounded. Throughout $`D`$ we have

```math
 L(a,b)\le K(1+\max(0,\log(1/b)))
```

for an absolute constant $`K`$. Indeed $`b\le b_*(t)`$, and $`b_*(t)/t`$ is bounded above. This proves integrability. For $`0\lt\eta\lt1`$ there are $`O(T)`$ grid points per row, with row heights at least a fixed positive multiple of $`j/T`$ for the $`j`$-th row, starting at one. The sum of the bounds for $`b\lt\eta`$, divided by $`T^3`$, has limsup $`O(\eta(1+\log(1/\eta)))`$ by comparison with the integral of $`1+\log(1/b)`$. Letting $`\eta`$ tend to zero proves (2), with the factor four from two signs and two lists. Positivity of the integrand gives infinitely many orbits. Since there are only finitely many above every positive pitch threshold, the theorem follows.

The classification concerns logarithmic spirals. The [square peg problem for arbitrary Jordan curves](https://github.com/1337isnot1337/solved-conjectures/issues/3045) remains open in this work. This is a written proof candidate without formal verification.
