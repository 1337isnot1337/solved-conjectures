# Common perpendiculars from a Salem axis to closed binary geodesics

Let $`L`$ be a lattice with a nondegenerate integral symmetric form $`J`$ of signature $`(k,1)`$. Let $`C`$ be an integral isometry preserving the future cone, with Salem eigenvalue $`\lambda`$ of degree $`n\ge4`$. Its axis in curvature $`-1`$ has length $`h=\log\lambda`$ modulo $`C`$. The dimension $`k`$ and the number of compact rotations are arbitrary. Write $`G=O^+(L)`$.

A nonzero integral vector with nonzero signed norm on the boost plane gives a **different closed geodesic in the same orbifold**. Its lift has a positive common perpendicular to the Salem axis. From a bound on the vector's squared length in the positive definite metric on the axis, we obtain bounds on the perpendicular length, the angle between the parallel-transported tangents, and the period of the second geodesic. The period bound depends only on that initial length bound and the requested accuracy, for $`1<\lambda\le2`$.

Conversely, a nearby geodesic stabilized by an integral translation fixing its normal space pointwise gives an integral trace sequence, even when its plane has large discriminant. In the irreducible Salem case this forces a large separation from all such geodesics of bounded period as $`h`$ tends to zero. Existence of one of bounded period at bounded distance for every Salem number remains open.

## Integral vectors and a nonsquare binary discriminant

Let $`P`$ be the boost plane, and write $`a=a_P+a_0`$ for an integral vector. Set $`z=J(a_P,a_P)\ne0`$, $`s_0=J(a_0,a_0)`$ and $`\mu=|z|+s_0`$. This is the minimum, over unit future vectors $`y\in P`$, of $`K_y(a,a)=J(a,a)+2J(a,y)^2`$ by balancing the two null coordinates. If $`z>0`$ put $`v=a`$. If $`z<0`$ put $`v=(C-I)a`$. In the latter case the boost norm becomes $`|z|(\lambda+\lambda^{-1}-2)>0`$ and the compact squared norm is at most $`4s_0`$. Thus for $`\lambda\le 2`$,
```math
r=J(v_P,v_P)>0,\qquad s=J(v_0,v_0)\ge0,\qquad
1\le A=J(v,v)=r+s\le4\mu .
```
The value $`A`$ is an integer. Orient the boost plane by writing $`v_P=\sqrt r\,e`$ with $`e`$ unit spacelike. Choose the sign of its perpendicular timelike unit $`y`$ so $`C^j e=\cosh(jh)e+\sinh(jh)y`$. We may reverse both vectors if needed to use the future sheet.

Fix $`0<\epsilon\le1/2`$. Put $`T=A^2+2A+8A/\epsilon^2`$ and take the first positive $`j`$ with $`r(\cosh(2jh)-1)>T`$. For $`v_1=C^{-j}v`$, $`v_2=C^j v`$ set $`B=J(v_1,v_2)`$. The compact term in $`B`$ has absolute value at most $`s`$, and $`\cosh(u+2h)\le\lambda^2\cosh u`$ for $`u\ge0`$. Therefore
```math
 B>T+r-s>A^2,\qquad B\le\lambda^2(T+r)+s,\qquad
 (B-1)^2 < \Delta=B^2-A^2 < B^2 .
 \tag{1}
```
In particular the rational plane $`Q=\langle v_1,v_2\rangle`$ has signature $`(1,1)`$ and nonsquare positive discriminant in the convention of the negative Gram determinant. Its fundamental Pell solution, defined by choosing the smallest $`p>1`$ among integers $`p,q>0`$ satisfying $`p^2-\Delta q^2=1`$, exists by the classical Pell theorem.

There is an integral translation on this plane which fixes its orthogonal complement pointwise in the **original** lattice. Define $`Kx=J(v_1,x)v_2-J(v_2,x)v_1`$. This integral skew-adjoint operator satisfies $`K^2=\Delta I`$ on $`Q`$ and vanishes on $`Q^\perp`$. The operator
```math
 H=I+2pqK+2q^2K^2
 \tag{2}
```
has eigenvalues $`(p\pm q\sqrt\Delta)^2`$ on $`Q`$. Its inverse is given by changing the sign of the linear term. Hence $`H\in G`$, with translation length $`2\log(p+q\sqrt\Delta)`$. Equation (1) bounds $`\Delta`$ in terms of $`\mu,\epsilon`$ for $`\lambda\le2`$. Taking the maximum over those finitely many discriminants bounds the period independently of $`k`$ and all projection indices. This argument gives a geodesic in the quotient by $`G`$. In a specified finite-index subgroup a further power of $`H`$ may be needed.

## The feet, the angle, and the positive length

The difference $`v_2-v_1`$ is timelike, the sum $`v_2+v_1`$ is spacelike, and they are orthogonal since $`J(v_i,v_i)=A`$. Normalize the difference to a future unit vector $`x`$ and the sum to a unit tangent $`w`$ at $`x`$, choosing signs to align boost projections with $`y`$ and $`e`$ respectively. The absolute boost norms of the difference and sum are
```math
 2r(\cosh(2jh)-1),\qquad 2r(\cosh(2jh)+1).
```
The compact squared norm of each is at most $`4s`$. Their compact parts are perpendicular, since their boost parts already are. Thus $`J(x,e)=J(w,y)=0`$. The segment $`yx`$ is perpendicular to both geodesics. Parallel transport along it fixes $`w`$, which is perpendicular to its ambient two-plane. For $`D=d(x,y)`$ and the acute angle $`\phi`$ between the transported tangent and $`e`$ we obtain
```math
 \tanh D \le \sqrt{2s/T}\le\epsilon/2,\qquad
 \tan\phi\le\sqrt{2s/T}\le\epsilon/2.
 \tag{3}
```
Hence $`D,\phi\le\epsilon`$. The same inequalities follow directly from the coefficients of $`x`$ on $`y`$ and $`w`$ on $`e`$.

In fact $`D>0`$. The rational vector $`v`$ with $`v_P\ne0`$ has nonzero projection onto the rational Salem component, which is irreducible and occurs once. In the cyclic span of this projection every Salem eigenvalue occurs. In particular some compact summand of $`v`$ rotates by a nontorsion Salem angle. On that summand $`C^j-C^{-j}`$ is invertible, so $`v_2-v_1`$ has nonzero compact part. The constructed binary geodesic and the Salem geodesic are distinct even after projection to the orbifold. An integral translate of a rational binary axis spans a rational plane, while a rational Salem boost plane would give the eigenvalue $`\lambda`$ degree at most two. The segment in (3) is a common perpendicular between specified lifts. Counting perpendiculars to a prescribed second marking would require control of which binary geodesics occur.

## An arithmetic lower bound on the distance in the converse direction

Let $`H_0\in G`$ act as a positive translation on a rational plane $`Q`$ of signature $`(1,1)`$ and as the identity on $`Q^\perp`$. Write $`t=2\cosh(\ell_{H_0})>2`$. Then $`t=\mathrm{Tr}(H_0)-(k-1)`$ is an integer and
```math
 H_0+H_0^{-1}-2I=(t-2)P_Q
```
with $`P_Q`$ the $`J`$-orthogonal projection. The two axes cannot share an endpoint, since an eigenline of $`H_0`$ in $`Q`$ is defined over a quadratic field and a rational matrix preserving that line acts on it by a scalar in that field. For disjoint axes take their perpendicular and denote its length by $`D`$. For intersecting axes use the intersection and put $`D=0`$. In an orthonormal frame at the feet, the future vector and a unit tangent of the binary plane take the forms
```math
 x=\cosh D\,y+\sinh D\,b,\qquad
 w=\cos\phi\,e+\sin\phi\,c ,
```
where $`y,e`$ are the time and space unit vectors on the Salem axis, and any compact vector $`b,c`$ with nonzero coefficient is unit. This follows from perpendicularity and parallel transport. The bounded rotation on $`P^\perp`$ is written $`U`$. For every integer $`i`$ the lattice trace is
```math
 \mathrm{Tr}((H_0+H_0^{-1}-2I)C^i)
 =(t-2)\big[(\cosh^2D+\cos^2\phi)\cosh(ih)
 -\sinh^2D\,J(b,U^ib)+\sin^2\phi\,J(c,U^ic)\big].
 \tag{4}
```
Indeed the trace of $`P_Q C^i`$ is $`-J(x,C^ix)+J(w,C^iw)`$. Each compact correlation is a sum of unit phases with nonnegative weights of total one. Consequently the combined sequence in (4) has real boost coefficient $`r'=(t-2)(\cosh^2 D+\cos^2\phi)>0`$, compact coefficient variation at most $`s'=(t-2)(\sinh^2D+\sin^2\phi)`$, and $`r'+s'=2(t-2)\cosh^2D`$.

Suppose first that $`C`$ has irreducible characteristic polynomial $`S`$. Identify $`\mathbb Q[C]`$ with $`\mathbb Q(\lambda)`$ and let $`O=\mathbb Z[\lambda]`$. The linear functional $`f\mapsto\mathrm{Tr}((H_0+H_0^{-1}-2I)f(C))`$ is integral on $`O`$. By nondegeneracy it equals $`\mathrm{Tr}_{\mathbb Q(\lambda)/\mathbb Q}(\alpha f(\lambda))`$ for $`\alpha\in O^\vee`$. The expanding coefficient in (4) is nonzero, so $`\alpha\ne0`$. The coefficients on the individual eigenvalues in (4) are the conjugates of $`\alpha`$, by uniqueness of a finite exponential sum with distinct bases. Since $`S'(\lambda)\alpha`$ is a nonzero algebraic integer, norm integrality and arithmetic-geometric mean give
```math
 \frac{n}{|\mathrm{Disc}(S)|^{1/n}}
 \le \sum_\sigma|\sigma(\alpha)| \le 2(t-2)\cosh^2D .
 \tag{5}
```
The discriminant bound along a short Salem axis now gives $`D\gg h^{-1/3}\log(1/h)`$ for bounded $`t`$ and sufficiently small $`h`$. The bound is independent of the angle, the dimension, and the discriminant of $`Q`$. [Matveev's discriminant theorem](https://www.mathnet.ru/eng/mzm1729). [Application to the Salem axis](matveev-bound-along-the-salem-axis.md#the-discriminant-bound-in-the-geometric-inequality).

With compact auxiliary factors, (4) still gives an integral sequence with explicitly bounded Fourier variation. The expanding exponential has coefficient $`r'/2`$; on nonnegative indices the decaying term $`(r'/2)\exp(-kh)`$ at time $`k\ge0`$ is the Fourier sequence of a positive Poisson measure of mass $`r'/2`$. Thus the [effective one-sided Fourier bound](an-effective-fourier-gap-for-integral-axial-correlations.md) applies for bounded $`t,D`$, without imposing a return period on $`U`$. Put $`X=2(t-2)\cosh^2D`$. Both the expanding coefficient and the variation in that bound are at most $`X`$. Since $`X\ge2`$, the resulting estimate is $`h\ge(192\pi)^{-1}\exp(-4\pi X)`$. A proof of a general upper bound for the distance to such an axis is still missing.

## Intersections, angles, and a lower bound for the second period

Orient the tangents and the translation of $`H_0`$ consistently, and put $`L_0=\ell_{H_0}`$ and $`V=\sinh L_0`$. On $`Q`$ the infinitesimal translation interchanges $`x`$ and $`w`$. Consequently $`H_0-H_0^{-1}`$ applied to $`u`$ equals $`2V[-J(x,u)w+J(w,u)x]`$. For every integer $`j`$ this gives
```math
 \mathrm{Tr}((H_0-H_0^{-1})C^j)
 =4V\cosh D\cos\phi\,\sinh(jh)
 +2V\sinh D\sin\phi\,[J(c,U^j b)-J(b,U^j c)] .
 \tag{6}
```
The compact coefficients have total variation at most $`4V\sinh D|\sin\phi|`$. Indeed the spectral projections of $`U`$ are mutually orthogonal and the sum of the absolute cross products of the projected unit vectors is at most one by Cauchy–Schwarz.

**An intersection must be perpendicular. Disjoint coplanar axes are impossible.** If $`\sinh D\sin\phi=0`$ and $`\cos\phi\ne0`$, (6) is a nonzero scalar times $`\sinh(jh)`$. Its values at $`j=1,2`$ are integers with nonzero first value. Their ratio $`2\cosh h=\lambda+\lambda^{-1}`$ would be rational, contrary to the Salem degree. This argument also covers arbitrary compact auxiliary factors. In particular (3) produces genuinely skew axes.

For irreducible $`C`$, write $`D_S=n/|\mathrm{Disc}(S)|^{1/n}`$. If $`\cos\phi\ne0`$, the trace-dual element for (6) is nonzero. Its two real conjugates have absolute value $`2V\cosh D|\cos\phi|`$. Apply arithmetic-geometric mean only to its $`n-2`$ remaining conjugates in the norm inequality. The result is
```math
 1\le |\mathrm{Disc}(S)|
 (2V\cosh D|\cos\phi|)^2
 \left(\frac{4V\sinh D|\sin\phi|}{n-2}\right)^{n-2}.
 \tag{7}
```
In particular for $`0<D,\phi\le\epsilon\le1/2`$ the second period must satisfy
```math
 \sinh L_0\ \gg\ D_S\,\epsilon^{-2+4/n}.
 \tag{8}
```
The implied constant is absolute because $`\cosh D\le2`$, $`\sinh D|\sin\phi|\le2\epsilon^2`$, and $`(n-2)^{1-2/n}/n`$ is bounded below on $`n\ge4`$. Hadamard's inequality on the rows of the Vandermonde determinant gives $`D_S\ge\lambda^{-2(n-1)/n}`$. Thus at bounded $`\lambda`$ the periods grow at least as $`(2-4/n)\log(1/\epsilon)-O(1)`$ as the two axes approach in both distance and angle. Along a hypothetical sequence $`h\to0`$, (8) also retains the much larger Matveev lower bound on $`D_S`$.

## An exact quartic calculation

Take the companion matrix of $`S=X^4-X^3-X^2-X+1`$ on the power basis and the integral Gram matrix $`G_{uv}=\mathrm{Tr}(C^{v-u})`$. The trace polynomial $`Y^2-Y-3`$ has one root in $`(-2,2)`$ and one in $`(2,5/2)`$. The quadratic extension is nontrivial by the negative discriminant at the compact trace place. For the vector representing one, $`A=4`$ and $`r=s=2`$. Taking $`\epsilon=1/2`$ gives $`T=152`$ and $`j=5`$. Direct companion-matrix multiplication gives $`B=228`$ and $`\Delta=51968`$. The fundamental Pell solution is $`(p,q)=(84422017,370329)`$. In exact arithmetic the matrix in (2) satisfies $`H^{\mathsf T}GH=G`$, $`\det H=1`$ and $`\mathrm{rank}(H-I)=2`$. A separate reader checked the proof of (1)–(8).
