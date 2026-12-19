# Which coefficient arrays admit an offset?

This completes the [affine box theorem](README.md) for dimension three. Keep the notation of (1). Write $`U=V^*`$ for the three-dimensional space of coefficients and fix a nonzero alternating volume form $\det$ on $U$. Call $A$ **completable** if there exists a scalar offset $E$ for which (1) contains no box.

**Classification.** An array $A$ is completable if and only if $q$ is even and there are bijections $`u:R\to U^*`$, $`v:C\to U^*`$ and $`F:U\to U^*`$ satisfying
```math
 \begin{aligned}
 F(A(r,c))&=u(r)+v(c),
 \\ F(x+y)+F(x)+F(y)&=\det(x,y,\cdot)
 \quad(x,y\in U).
 \end{aligned} \tag{C}
```
One possible offset is always
```math
 E(r,c)=u(r)(A(r,c)). \tag{7}
```
This classifies the coefficient arrays. It does not require all successful offsets to have form (7).

For example, in coordinates in which the volume form is the usual determinant, the second identity says precisely
```math
 F(x_1,x_2,x_3)=(x_2x_3,x_3x_1,x_1x_2)+L(x_1,x_2,x_3)
```
in the dual basis, where $L$ is additive. This follows by subtracting the displayed quadratic map, which has the prescribed polarization. Additivity here is linearity over the two-element field, with no assumption of $k$-linearity. The requirement that $F$ be bijective is essential.

## Necessity

By the [first proof](README.md), $q$ is even. There are bijections $u_0:R\to H$, $v_0:C\to H$ and $f:U\to H$ to an elementary abelian two-group of order $q^3$ such that
```math
 f(A(r,c))=u_0(r)+v_0(c).
```
We can and do arrange $f(0)=0$ by translating $f$ and $u_0$ by the same element. Let $D_a f(x)=f(x+a)+f(x)$.

### 1. A difference is constant on exactly one line

Fix $a\ne0$ and $x\in U$. Choose rows with labels differing by $D_a f(x)$. Pick the column in which the first row has coefficient $x$. The second then has $x+a$. For any $y$ on the line $x+ka$ choose the column with first entry $y$. If $y\ne x$, three coefficients of this rectangle are collinear, so all four lie in an affine plane. Condition (3) of the [rectangle test](README.md) forces the fourth coefficient to be $y+a$. Thus
```math
 D_a f(y)=D_a f(x)\quad\Longleftrightarrow\quad y\in x+ka. \tag{8}
```
For the reverse exclusion, all $q$ points on the line already give the same row difference $a$. More than $q$ occurrences are impossible by (3). Any further solution would give just such an occurrence in the same two rows.

### 2. The second differences are constant

Regard $D_a$ as a commuting difference operator on functions into $H$. We have
```math
 D_{a+b}=D_a+D_b+D_aD_b,\qquad D_aD_{\lambda a} f=0\quad(\lambda\in k).
```
The second identity follows from (8), and also holds for $a=0$. Expanding $D_{a+b}D_{\lambda(a+b)}f=0$ leaves just
```math
 D_aD_{\lambda b}f=D_{\lambda a}D_bf. \tag{9}
```
Indeed every term of order at least three contains one of the two vanishing operator pairs. Replace $a$ in (9) by $a+c$ and cancel the separate identities for $a,c$. Applying (9) once more gives
```math
 D_aD_cD_{\lambda b}f
 =D_{\lambda a}D_{\lambda c}D_bf
 =D_aD_cD_{\lambda^2 b}f.
```
If $q>2$, choose $\lambda$ different from zero and one. The function $D_aD_cf$ is invariant under translation by $(\lambda+\lambda^2)b$ for every $b$, so it is constant.

If $q=2$, use coordinates on $U$ and $H$ over the two-element field. Each coordinate of the bijection $f$ takes value one exactly four times. In its multilinear polynomial on three bits the coefficient of the cubic term is the sum of all eight values modulo two, hence zero. To see this, sum each squarefree monomial over the cube. Only the full monomial has odd sum. Thus all third differences vanish in this case too.

### 3. Identifying the polarization

Set
```math
 B(a,b)=D_aD_bf(0)=f(a+b)+f(a)+f(b).
```
The vanishing of third differences and the formula for $D_{a+b}$ imply additivity in each argument. By (9) we may move a scalar from one input to the other. By (8), $B(a,b)=0$ holds exactly when $a,b$ are linearly dependent over $k$.

These facts give an additive isomorphism
```math
 J:H\longrightarrow U^*,\qquad J(B(a,b))=\det(a,b,\cdot).
```
Here are the details, since $H$ initially has no chosen vector space structure over $k$. There is an additive map from the exterior square $\bigwedge_k^2 U$ to $H$ taking $a\wedge b$ to $B(a,b)$. In a basis, send $t(e_i\wedge e_j)$ to $B(e_i,t e_j)$ for $i\lt j$ and add the three outputs. Expanding in the basis, (9) and $B(e_i,t e_i)=0$ verify the formula on every $a\wedge b$. Every nonzero bivector in dimension three is a wedge of two independent vectors. Indeed the volume form identifies the exterior square with $`U^*`$, and a basis of the kernel of a nonzero functional, with one vector suitably rescaled, gives such a wedge. Thus the map has trivial kernel. The two groups both have order $q^3$. Invert this map and use the volume identification to obtain $J$. Composing $f,u_0,v_0$ with $J$ proves (C).

## Sufficiency

Suppose (C) holds, and take (7). Write the four coefficient entries of any rectangle as
```math
 x,\quad x+a,\quad x+b,\quad x+a+b+c
```
in positions $00,10,01,11$, respectively. Here $a,b$ are nonzero by the bijections. The four $F$-values sum to zero. Consequently, writing $D_cF(z)=F(z+c)+F(z)$, we have
```math
 D_c F(x+a+b)=\det(a,b,\cdot). \tag{10}
```
If $c\ne0$, every $D_cF(z)$ is nonzero by injectivity. As $z$ varies, these differences run through the coset
```math
 F(c)+\{\lambda\in U^*:\lambda(c)=0\},
```
since the map $z\mapsto\det(c,z,\cdot)$ has kernel $kc$. This coset omits zero. Thus $D_c F(z)(c)\ne0$ for every $z$. Equation (10) implies $\det(a,b,c)\ne0$, so the four coefficients are affinely independent. The rectangle test excludes a box.

If $c=0$, (10) forces $b=t a$ with $t\ne0$. The alternating sum of (7) is
```math
 (u(r_0)+u(r_1))(b)=D_aF(x)(b)=tD_aF(x)(a)\ne0
```
by the same coset argument with $a$ in place of $c$. Since the alternating sum of the coefficients vanishes, the rectangle test again excludes a box. This proves sufficiency.
