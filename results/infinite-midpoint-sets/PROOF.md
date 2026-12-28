# Smooth strictly convex spaces with infinite midpoint sets on the unit sphere

Claude and Cinna Davis · 27 December 2026

## Statement

Let $`X`$ be a finite-dimensional real normed space (a *Minkowski space*). An *M-set* in $`X`$ is a set $`S`$ of vectors of norm greater than $`1`$ such that $`\frac12(x+y)`$ is a unit vector for all distinct $`x,y\in S`$. A space is *smooth* if its norm is differentiable away from $`0`$, and *strictly convex* if its unit sphere contains no segment.

**Theorem 1.** For every $`d\ge4`$ there is a smooth, strictly convex $`d`$-dimensional normed space with an infinite M-set.

The case $`d=4`$ is Conjecture 1 of Swanepoel (2011). He proved that every M-set in a strictly convex space has at most $`3`$ points for $`d=2`$ and at most $`4`$ points for $`d=3`$. For $`d=1`$ there are clearly at most $`3`$ points. So $`d\ge4`$ is also necessary.

Smoothness cannot be improved to positive curvature:

**Proposition 2.** If the unit sphere of $`X`$ is a $`C^2`$ hypersurface with positive definite second fundamental form, then every M-set in $`X`$ is finite.

We use the following theorem.

**Theorem 3 (Azagra and Mudarra 2017, Theorem 1.10).** Let $`E\subset\mathbb R^n`$ be compact, $`u:E\to\mathbb R`$ a function and $`G:E\to\mathbb R^n`$ continuous, with $`u(y)>u(x)+\langle G(x),y-x\rangle`$ for all distinct $`x,y\in E`$. Then there is a convex function $`F\in C^1(\mathbb R^n)`$ with $`F=u`$ and $`\nabla F=G`$ on $`E`$.

(The theorem allows equality if then $`G(x)=G(y)`$. We only need the strict case.)

## Step 1. Points and functionals

For a polynomial $`f=c_0+c_1t+c_2t^2+c_3t^3`$ let $`L_f`$ be the linear functional $`L_f(x)=c_0x_0+c_1x_1+c_2x_2+c_3x_3`$ on $`\mathbb R^4`$. With $`w(t)=(1,t,t^2,t^3)`$ we have $`L_f(w(t))=f(t)`$. For $`n\ge1`$ let

```math
t_n=-2^{-n},\qquad \gamma_n=2^{-n-1},\qquad \beta_n=\tfrac14\gamma_n^3,\qquad \rho_1=\beta_1,\quad \rho_{n+1}=\tfrac14\rho_n\beta_n,\qquad p_n=\rho_nw(t_n).
```

Then $`-t_n=2\gamma_n`$, and $`|t_j-t_n|\ge\max(\gamma_j,\gamma_n)`$ for $`j\ne n`$. The letter $`I`$ always denotes a set of at most two positive integers. Put $`e_I=\sum_{j\in I}p_j`$, so $`e_\emptyset=0`$, and

```math
f_\emptyset(t)=-t^3,\qquad f_{\{n\}}(t)=-t\,\bigl[(t-t_n)^2-\tfrac12\gamma_n^2\bigr],\qquad f_{\{n,m\}}(t)=(t_m-\tfrac12\gamma_m-t)\bigl[(t-t_n)^2-\tfrac12\gamma_n^2\bigr]\quad(n\lt m).
```

**Lemma 4.** For every $`I`$ and every $`j\ge1`$:

- (a) if $`j\in I`$, then $`f_I(t_j)\le-\beta_j`$;
- (b) if $`j\notin I`$, and $`|I|\le1`$ or $`j<\max I`$, then $`f_I(t_j)\ge\beta_j`$;
- (c) $`|f_I(t_j)|\le1`$, and $`f_I(-2)\ge2`$.

*Proof.* For $`j\ne n`$ we have

```math
(t_j-t_n)^2-\tfrac12\gamma_n^2\ \ge\ \tfrac12(t_j-t_n)^2\ \ge\ \tfrac12\gamma_j^2 .\qquad(1)
```

For $`n<m`$ and $`j<m`$ we have $`t_m-\frac12\gamma_m-t_j\ge\frac12(t_m-t_j)\ge\frac12\gamma_j`$.

(a) If $`I=\{n\}`$, then $`f_I(t_n)=2\gamma_n\cdot(-\frac12\gamma_n^2)=-\gamma_n^3`$. Let $`I=\{n,m\}`$ with $`n<m`$. Then $`f_I(t_n)\le\frac12\gamma_n\cdot(-\frac12\gamma_n^2)=-\beta_n`$, and by (1) $`f_I(t_m)\le-\frac12\gamma_m\cdot\frac12\gamma_m^2=-\beta_m`$.

(b) We have $`f_\emptyset(t_j)=8\gamma_j^3`$. If $`I=\{n\}`$, then (1) gives $`f_I(t_j)\ge2\gamma_j\cdot\frac12\gamma_j^2=\gamma_j^3`$. If $`I=\{n,m\}`$ with $`n<m`$ and $`j<m`$, then $`f_I(t_j)\ge\frac12\gamma_j\cdot\frac12\gamma_j^2=\beta_j`$.

(c) All numbers $`t_j`$ and $`t_m-\frac12\gamma_m`$ with $`m\ge2`$ lie in $`[-\frac12,0)`$. So every factor has absolute value at most $`1`$ at $`t=t_j`$. At $`t=-2`$ the factor in square brackets is at least $`\frac94-\frac1{32}>2`$, and the other factor is at least $`\frac32`$. Finally $`f_\emptyset(-2)=8`$. $`\square`$

**Lemma 5.** For $`I\ne J`$ we have $`L_{f_I}(e_J-e_I)\ge\frac1{16}|e_J-e_I|^2`$, and $`e_J\ne e_I`$.

*Proof.* Let $`\sigma_j=\rho_j\beta_j`$. By induction $`\rho_j\le\beta_j`$, because $`\frac14\beta_j^2\le\frac18\beta_j=\beta_{j+1}`$. So $`\sigma_j\ge\rho_j^2`$. The numbers $`\sigma_j`$ decrease, and $`\rho_l\le\frac14\sigma_m`$ for $`l>m`$. We have

```math
L_{f_I}(e_J-e_I)=\sum_{j\in J\setminus I}\rho_jf_I(t_j)-\sum_{j\in I\setminus J}\rho_jf_I(t_j).
```

We claim that this is at least $`\frac12\sum\sigma_j`$, where $`j`$ runs through the symmetric difference $`I\triangle J`$. By Lemma 4, every term is at least $`\sigma_j`$, except the terms with $`I=\{n,m\}`$, $`n<m`$, and $`j=l\in J`$, $`l>m`$. Such a term is at least $`-\rho_l\ge-\frac14\sigma_m`$, and also $`\sigma_l\le\rho_l\le\frac14\sigma_m`$. So it is at least $`\frac12\sigma_l-\frac38\sigma_m`$.

- If there is exactly one exceptional term, then $`J`$ contains $`l\notin I`$, so some element $`i`$ of $`I`$ is not in $`J`$. Its term is at least $`\sigma_i\ge\frac12\sigma_i+\frac12\sigma_m`$, which compensates $`-\frac38\sigma_m`$.
- If there are two, then $`I\setminus J=\{n,m\}`$. The terms of $`n`$ and $`m`$ are at least $`\sigma_n+\sigma_m\ge\frac12(\sigma_n+\sigma_m)+\sigma_m`$, which compensates $`-\frac34\sigma_m`$.

This proves the claim. For $`t\in[-\frac12,0]`$ we have $`|w(t)|^2<2`$. Since $`I\triangle J`$ has at most four elements,

```math
|e_J-e_I|^2\le4\sum_{j\in I\triangle J}2\rho_j^2\le8\sum_{j\in I\triangle J}\sigma_j\le16\,L_{f_I}(e_J-e_I).
```

The claim also shows $`L_{f_I}(e_J-e_I)>0`$, so $`e_J\ne e_I`$. $`\square`$

**Lemma 6.** The set $`K=\{e_I\}`$ is compact, and the map $`e_I\mapsto L_{f_I}`$ is well defined and continuous on $`K`$.

*Proof.* The map is well defined by Lemma 5. Take a sequence $`I_1,I_2,\dots`$. After passing to a subsequence there is a set $`I`$ such that every $`I_k`$ is the union of $`I`$ and a set $`R_k`$ with $`|I|+|R_k|\le2`$ and $`\min R_k\to\infty`$. Then $`e_{I_k}\to e_I`$, because $`p_n\to0`$. So $`K`$ is compact. Since $`t_n\to0`$ and $`\gamma_n\to0`$, the coefficients of $`f_{\{n\}}`$ tend to those of $`-t^3`$ as $`n\to\infty`$. The coefficients of $`f_{\{n,m\}}`$ tend to those of $`f_{\{n\}}`$ if $`n`$ is fixed and $`m\to\infty`$, and to those of $`-t^3`$ if $`n,m\to\infty`$. So $`L_{f_{I_k}}\to L_{f_I}`$. If $`e_{I_k}\to e_{I'}`$ for some $`I'`$, then $`e_I=e_{I'}`$ and $`I=I'`$ by Lemma 5. Hence the map is continuous. $`\square`$

## Step 2. The unit ball

Let $`c=w(-2)=(1,-2,4,-8)`$. Let $`E=(K-c)\cup(c-K)`$, and for $`x\in E`$ let $`\Lambda_x=L_{f_I}`$ if $`x=e_I-c`$ and $`\Lambda_x=-L_{f_I}`$ if $`x=c-e_I`$.

**Lemma 7.** Let $`\lambda=\frac1{300}`$. The sets $`K-c`$ and $`c-K`$ are disjoint, and $`\Lambda_x(y-x)>\lambda|y-x|^2`$ for all distinct $`x,y\in E`$.

*Proof.* By symmetry let $`x=e_I-c`$. If $`y=e_J-c`$, use Lemma 5. Let $`y=c-e_J`$. Since $`f_I(-2)\ge2`$, and $`|L_{f_I}(e_J)|\le2\rho_1<\frac12`$ for all $`J`$ by Lemma 4 (c),

```math
\Lambda_x(y-x)=2L_{f_I}(c)-L_{f_I}(e_J)-L_{f_I}(e_I)\ge3 .
```

On the other hand $`|c|^2=85`$ and $`|e_I|,|e_J|<\frac12`$, so $`|y-x|\le2|c|+1<20`$ and $`\lambda|y-x|^2<\frac43`$. In particular $`y\ne x`$. $`\square`$

By Lemmas 6 and 7 the set $`E`$ is compact and $`x\mapsto\Lambda_x`$ is continuous on $`E`$. Identify functionals with vectors. Apply Theorem 3 to $`u(x)=-\lambda|x|^2`$ and $`G(x)=-\Lambda_x-2\lambda x`$. Its hypothesis holds, because

```math
u(y)-u(x)-\langle G(x),y-x\rangle=\Lambda_x(y-x)-\lambda|y-x|^2>0 .
```

Let $`F`$ be the resulting convex $`C^1`$ function, $`\psi(x)=F(x)+\lambda|x|^2`$ and $`\Psi(x)=\frac12(\psi(x)+\psi(-x))`$. The function $`\Psi`$ is even, $`C^1`$ and strictly convex, and it tends to infinity at infinity. Since $`E=-E`$ and $`\Lambda_{-x}=-\Lambda_x`$,

```math
\Psi(x)=0,\qquad\nabla\Psi(x)=-\Lambda_x\qquad(x\in E).\qquad(2)
```

Let $`B=\{\Psi\le0\}`$. For $`x\in E`$ the strict convexity gives $`\Psi(0)<\frac12(\Psi(x)+\Psi(-x))=0`$. So $`B`$ is a compact convex set with $`B=-B`$ and $`0`$ in its interior, that is, the unit ball of a norm on $`\mathbb R^4`$. Its boundary is $`\{\Psi=0\}`$. The gradient of $`\Psi`$ does not vanish there, because the minimum of $`\Psi`$ is negative. So the boundary is a $`C^1`$ hypersurface and the norm is differentiable away from $`0`$. It is strictly convex because $`\Psi`$ is.

## Step 3. The M-set

Let $`x_n=2p_n-c`$ for $`n\ge1`$. These points are distinct by Lemma 5. For $`n\ne m`$ the midpoint $`\frac12(x_n+x_m)=p_n+p_m-c`$ belongs to $`E`$, so it is a unit vector by (2). Let $`x=p_n-c\in E`$. By strict convexity, (2) and Lemma 4 (a),

```math
\Psi(x_n)>\Psi(x)+\langle\nabla\Psi(x),x_n-x\rangle=-L_{f_{\{n\}}}(p_n)=-\rho_nf_{\{n\}}(t_n)>0 .
```

So $`x_n`$ has norm greater than $`1`$, and $`\{x_1,x_2,\dots\}`$ is an infinite M-set. This proves Theorem 1 for $`d=4`$.

For $`d>4`$ use the ball $`\{(x,z)\in\mathbb R^4\times\mathbb R^{d-4}:\Psi(x)+|z|^2\le0\}`$. The function $`\Psi(x)+|z|^2`$ is again even, $`C^1`$, strictly convex and negative at $`0`$, and it tends to infinity at infinity. The subspace $`z=0`$ carries the norm constructed above. $`\blacksquare`$

## Proof of Proposition 2

Let $`d=\dim X`$ and suppose that $`S`$ is an infinite M-set. If $`x,y\in S`$ are distinct and $`\|x\|\ge1+\varepsilon`$, then $`\|x-y\|\ge\|2x\|-\|x+y\|\ge2\varepsilon`$. Also $`S`$ is bounded: if $`x,y,z\in S`$ are distinct, then $`2x=(x+y)+(x+z)-(y+z)`$ has norm at most $`6`$. So only finitely many points of $`S`$ have norm at least $`1+\varepsilon`$. Hence there are distinct $`x_1,x_2,\dots\in S`$ that converge to a unit vector $`x`$, and $`\frac12(x_n+x)`$ is a unit vector for every $`n`$.

Choose affine coordinates $`(v,y)\in\mathbb R^{d-1}\times\mathbb R`$ with origin at $`x`$ such that the unit sphere near $`x`$ is the graph $`y=h(v)`$ of a $`C^2`$ function with $`h(0)=0`$, $`\nabla h(0)=0`$ and positive definite $`Q=D^2h(0)`$. Write $`(2a_n,2b_n)`$ for the coordinates of $`x_n`$. For large $`n\ne m`$ the points $`\frac12(x_n+x)`$ and $`\frac12(x_n+x_m)`$ are on the graph, so $`b_n=h(a_n)`$ and

```math
h(a_n+a_m)=h(a_n)+h(a_m).
```

If $`a_n=0`$, then $`b_n=0`$ and $`x_n=x`$ is a unit vector, a contradiction. So $`a_n\ne0`$. From

```math
0=h(a_n+a_m)-h(a_n)-h(a_m)+h(0)=\int_0^1\!\!\int_0^1D^2h(sa_n+ta_m)(a_n,a_m)\,ds\,dt
```

and the continuity of $`D^2h`$ we get $`Q(u_n,u_m)\to0`$ as $`n,m\to\infty`$, $`n\ne m`$, for the unit vectors $`u_n=a_n/|a_n|`$. But $`Q(u_n,u_n)`$ is bounded below by a positive constant. So for a suitable choice of $`d`$ of the vectors $`u_n\in\mathbb R^{d-1}`$, with large indices, the Gram matrix with respect to $`Q`$ is strictly diagonally dominant. These $`d`$ vectors are then linearly independent, a contradiction. $`\blacksquare`$

## References

- K. J. Swanepoel, *Midpoint sets contained in the unit sphere of a normed space*, Studia Scientiarum Mathematicarum Hungarica 48 (2011), 180–192, https://doi.org/10.1556/sscmath.48.2011.2.1165 . Preprint: https://arxiv.org/abs/1006.1049 . Conjecture 1 and Theorems 1, 4 and 5.
- D. Azagra, C. Mudarra, *Whitney extension theorems for convex functions of the classes* $`C^1`$ *and* $`C^{1,\omega}`$, Proceedings of the London Mathematical Society (3) 114 (2017), 133–158. Preprint: https://arxiv.org/abs/1507.03931 .
