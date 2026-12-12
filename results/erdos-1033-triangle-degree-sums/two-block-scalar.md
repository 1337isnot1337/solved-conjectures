# A scalar bound for the two parts

This proves that (1) and (5) of [the partition argument](two-neighborhoods.md) are incompatible. The only computation needed beyond polynomial identities and rational signs is a small exact Bernstein coefficient check. The [verifier](check_two_blocks.py) runs with standard Python 3.

## The budget

Use the [same coefficient](optimization.md) $`y`$ and $`\delta=3/2-y`$. Put
```math
 H_*=\frac1{2\delta}-1\lt 12.842,\quad h=\frac{D-p}{2z},\quad
 Z=3/4+h^2,\quad U=3/4+h/2,\quad G=3/4-h/2.
```
Here $`z=D+p-1\gt0`$. Then
```math
 t=1/2-p=z(h-1/2),\qquad u=\delta/2+zU,\qquad g=\delta/2+zG,
```
and
```math
 B_0=pz/2-t^2-uz=z(\delta H_*/2-zZ).
```
For $`0\le H\le12.842`$, both $`Z+HU`$ and $`Z+HG`$ are positive. Their minima in $`h`$ are $`3(1+H)/4-H^2/16`$, positive by concavity and the endpoint values. Thus $`B_0\gt0`$ implies $`u,g\gt0`$. Indeed $`zZ\lt\delta H_*/2`$, so either nonpositive value would contradict the corresponding positivity at $`H_*`$.

Let $`s,w\ge0`$ satisfy $`us+gw\lt B_0`$. With $`S=s/z`$, $`Y=w/z`$, we have
```math
 S+Y\lt H_*,\qquad zD_0\lt\frac\delta2(H_*-S-Y),\qquad D_0=Z+US+GY\gt0 .
```
The first inequality follows from $`H_*\min(u,g)\gt B_0/z`$, and the last from the positivity just proved.

## A polynomial inequality

For $`a,b,d,e\in[0,1]`$ put
```math
\begin{aligned}
 A&=1-a^2,\quad B=1-d^2,\quad R=A+b^2,\quad V=B+e^2,
 \\ M&=AB-(1-a)(1-b)(1-d)(1-e),
 \\ C&=2+RS+VY,\qquad K=AS+BY+MSY .
\end{aligned}
```
Expanding the left side of (5) of [the partition argument](two-neighborhoods.md) and dividing by $`z`$ gives
```math
 z(K-Z-USR-GYV)-\delta C/2 .
```
It suffices to show
```math
 C D_0+(H_*-S-Y)(Z+USR+GYV-K)\ge0 . \tag{6}
```
Indeed if the expression involving $`z`$ were positive, the upper bound on $`zD_0`$ would make (6) strictly negative.

The left side of (6) has degree at most two in each of $`a,b,d,e`$ separately. Use its tensor product Bernstein coefficients on subintervals with endpoints
```math
 \begin{array}{ll}
 a,d & 0,\ 1/8,\ 2/8,\ 4/8,\ 1,
 \\ b,e & 0,\ 1/8,\ 3/8,\ 5/8,\ 1 .
 \end{array}
```
Specifically on $`[i,j]`$, replace the variable's square by $`i^2, ij, j^2`$ and its first power by $`i,(i+j)/2,j`$ respectively. Constants stay fixed. The three resulting values have the original polynomial as their convex combination with weights $`(1-r)^2,2r(1-r),r^2`$ at $`i+(j-i)r`$. This applies successively to the four variables. It suffices to check the resulting tuples $`(A,B,b^2,e^2,M)`$. Use the separate linear factors to compute the coefficient of the product subtracted in $`M`$.

## Two sharp coefficients

First consider $`A=B=M=1`$ with $`b^2=1,e^2=0`$, or the exchange $`b^2=0,e^2=1`$. Interchanging $`(S,U)`$ and $`(Y,G)`$ by reflection of $`h`$ treats the latter, so take the first. Here we prove (6) for $`S+Y\le12.842/2`$ analytically.

It suffices to evaluate the expression preceding (6) at
```math
 z=\delta(H_*-S-Y)/(2D_0).
```
At this value put $`s=zS,\ w=zY,\ x=z+s`$, and define $`t,p,u,g`$ by the formulas above. Then $`us+gw=B_0`$, and $`g\gt0`$ since
```math
 2gD_0/\delta=Z+US+G(H_*-S)\gt0 .
```
We have $`K=S+Y+SY`$. Multiplying the expression preceding (6) by $`z`$ and using the budget equality gives $`x(w-u+z)-pz/2`$. Its nonpositivity is equivalent, by substituting $`2gw=pz-2t^2-2ux`$, to
```math
 Q=2r\big(2ux+g(p/r+2(u-z))-pz+2t^2\big)\ge0,
 \qquad r=x/z=1+S.
```

For $`1\le r\le8`$ this quadratic in $`(z,t)`$ has positive definite Hessian
```math
 H_Q=\begin{pmatrix}
 8r^2&2r^2+3r-1
 \\ 2r^2+3r-1&6r+2
 \end{pmatrix}
```
since its determinant is $`4r^3(9-r)+11r^2+6r-1`$. Its unconstrained minimum times $`2\det H_Q`$ is $`-2rF(r)`$, where
```math
 F(r)=4\delta^2 r^2(2r-1)^2-8\delta r^3-20\delta r^2+2r^2-2r+1 .
```
Indeed the linear coefficients are $`(2\delta r^2+\delta r-r+1/2,-\delta-1/2)`$ and the constant is $`\delta^2r+\delta/2`$. The quartic has discriminant $`1024\delta^2 P(y)=0`$, where $`P`$ is the [defining polynomial](optimization.md). Its values at 1 and 8 are negative by $`0.03612\lt\delta\lt0.03613`$. Since it is positive at zero and eventually positive, it already has a zero on each side of the interval. Positivity anywhere inside would give four distinct real roots, contradicting the vanishing discriminant. Thus $`Q\ge0`$, proving (6) for these coefficients in the indicated range.

## The rational check

For all other coefficients, and on $`S+Y\ge12.842/2`$ for the two just treated, it is enough to replace $`H_*`$ in (6) by $`H=12.842`$ and check up to $`S+Y=H`$. Indeed $`C D_0\gt0`$, and the expression is affine in the substituted number, so positivity at $`S+Y`$ and nonnegativity at $`H`$ suffice.

With these Bernstein coefficient values set
```math
 I=H-S-Y,\quad L=C+I,\quad F_1=S(C+IR),\quad F_2=Y(C+IV).
```
The quantity to check is $`LZ+F_1 U+F_2 G-IK`$. Its minimum in $`h`$, multiplied by $`16L\gt0`$, equals
```math
 12L(L+F_1+F_2)-16LI K-(F_1-F_2)^2 . \tag{7}
```
Write $`S=Tq,\ Y=T(1-q)`$. Equation (7) is of degree at most four separately in $`T,q`$. Use $`0\le q\le1`$ and $`0\le T\le H`$, restricting to $`H/2\le T\le H`$ for the two sharp coefficients.

[Run the verifier](check_two_blocks.py) with Python 3. It evaluates (7) on the five equally spaced points of each coordinate interval and converts to degree-four Bernstein coefficients by exact integer interpolation, ignoring common positive factors. Whenever a coefficient is negative, it bisects one interval at its midpoint and exchanges the roles of the two coordinates. This is exact subdivision using repeated averaging. A rectangle passes only when all coefficients are nonnegative, or when both children pass. There are nine choices of coefficient per variable, with shared endpoints counted once. By symmetry it checks $`81\cdot82/2=3321`$ pairs. All pass with at most seven bisections along any path.

This proves (6) and hence the scalar bound. The check uses no tolerance or numerical estimate of a polynomial minimum.
