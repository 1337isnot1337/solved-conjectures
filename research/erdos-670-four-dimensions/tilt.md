# Adjusting mixed distances using tilted planes

Here is a way to decouple the labels for mixed edges from those for edges within one part. The scale restriction is important. All error estimates below are in actual units after scaling.

## The perturbation bound

Take two Euclidean planes $`U,V`$ in $`\mathbb R^4`$ with $`U\cap V=\{0\}`$. Write $`P_U,P_V`$ for orthogonal projection. The map $`P_V:U^\perp\to V`$ is an isomorphism, since its kernel is $`(U+V)^\perp=\{0\}`$. The corresponding statement holds with $`U,V`$ exchanged. The planes stay fixed as $`n`$ grows.

Let $`a_i\in U`$ and $`b_j\in V`$ lie on circles of radius $`R`$ centered at the origin, with scale $`R\asymp n^2`$. Suppose the original within-part distances are at least $`h`$ and all mixed distances are at least $`cR`$ for a constant $`c\gt0`$. Prescribe vectors $`s_i\in V`$ and $`t_j\in U`$ of norms at most $`E`$ with $`E^2=o(h)`$. There are points $`A_i,B_j`$ such that

```math
\begin{aligned}
 |A_i-A_l| &= |a_i-a_l|+o(1),
 \\ |B_j-B_k| &= |b_j-b_k|+o(1),
 \\ |A_i-B_j| &=
 \sqrt{2R^2-2(a_i\cdot b_j+s_i\cdot b_j+a_i\cdot t_j)}+o(1)
\end{aligned}
```

uniformly. The first two lines compare distinct points of each kind.

Indeed choose $`u_i\in U^\perp`$ with $`P_V u_i=s_i`$ and $`v_j\in V^\perp`$ with $`P_U v_j=t_j`$. Both have norm $`O(E)`$ with constants depending only on the planes. Set $`A_i=a_i+u_i`$ and $`B_j=b_j+v_j`$. Each within-part squared distance increases by $`O(E^2)`$ by orthogonality. The mixed squared distance differs from the displayed radicand by exactly $`|u_i-v_j|^2`$. The radicand is bounded below by a positive constant times $`R^2`$ for large $`n`$, since $`h\le2R`$ and $`E=o(\sqrt R)`$. Rationalizing the differences gives errors $`O(E^2/h)`$ and $`O(E^2/R)`$.

## Two scalar forms

Choose orthonormal bases $`e_1,e_2`$ of $`U`$ and $`f_1,f_2`$ of $`V`$ such that $`e_i\cdot f_j=\rho_i`$ if $`i=j`$ and zero otherwise, with $`0\le\rho_i\lt1`$. Such planes are obtained by taking $`f_i=\rho_i e_i+\sqrt{1-\rho_i^2}\,e_{i+2}`$ in an orthonormal frame. Write $`a(x)=R(e_1\cos x+e_2\sin x)`$ and $`b(y)=R(f_1\cos y+f_2\sin y)`$.

Take positions $`x_i,y_j`$. We may prescribe new positions $`x_i',y_j'`$ for the mixed distances alone, provided each change is at most $`E/R`$. Use

```math
 s_i=P_V(a(x_i')-a(x_i)),\qquad
 t_j=P_U(b(y_j')-b(y_j)).
```

The extra mixed bilinear term needed for the dot product of the two new vectors is at most $`E^2`$ in magnitude, which has the same negligible effect on the lengths as above. The original mixed lower bound is automatic since the largest of the two $`\rho_i`$ is strictly below one. Consequently the lengths have the following forms up to a uniform $`o(1)`$ error.

* Within either part one uses $`2R|\sin((x_i-x_l)/2)|`$ or $`2R|\sin((y_j-y_k)/2)|`$ with the **original** positions.
* If $`\rho_1=\rho_2=\rho`$, the mixed lengths are

```math
 R\sqrt{2-2\rho\cos(x_i'-y_j')}.
```

* If $`\rho_1=\rho`$ and $`\rho_2=0`$, take both new sets of angles in $`(-\pi/2,\pi/2)`$. Putting $`X_i=-\log\cos x_i'`$ and $`Y_j=-\log\cos y_j'`$, the mixed lengths are

```math
 R\sqrt{2-2\rho\exp(-X_i-Y_j)}.
```

Thus if the three scalar lists are jointly separated by $`1+\eta`$, for fixed $`\eta\gt0`$, and bounded by $`(1-\eta)n^2`$, the four-dimensional problem has a counterexample at all sufficiently large orders in that family. It is essential to separate the full lists, including values from different lists.

## Size of the admissible perturbations

For example, let $`M=q^2+q+1`$ and take a Singer difference set of $`q+1`$ integer marks modulo $`M`$. Delete the smaller endpoint of every positive ordinary difference at most $`T`$. This removes at most $`T`$ marks because all such differences are distinct. If the remaining marks are split into two nonempty groups, the angles in each given by a common fixed slope times the mark divided by $`M`$ plus a group-specific shift, and the absolute slope is in $`(0,\pi)`$, the smallest within-part chord is $`\gg T`$ for $`R\asymp M`$ and $`T=o(q)`$. In particular every $`E=o(\sqrt q)`$ can be accommodated by taking $`1+E^2=o(T)`$ and $`T=o(q)`$. See [Tripodo's construction](sources.md) for the precedent of deleting short differences.

This gives room to adjust many labels at once. It does not permit rounding each angle independently by order $`1/q`$, which would require $`E`$ of order $`q`$. A simultaneous packing of the mixed labels within the smaller allowance is the missing step.
