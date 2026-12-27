# Comparing a cubic root frame with a one-particle density

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

Let $`T`$ be any symmetric unit tensor of order three in a finite-dimensional complex Hilbert space. Write $`A=\sqrt{\rho}`$ where $`\rho`$ is its reduced density matrix on one slot. Let $`u_1,u_2,u_3`$ be unit vectors, write $`U`$ for the matrix with these columns, and set

```math
 G=U^*U,\qquad P=\mathop{\mathrm{per}}G,\qquad
 Q=\frac16\sum_{\pi\in S_3}u_{\pi(1)}\otimes u_{\pi(2)}\otimes u_{\pi(3)},
 \qquad g=\frac{|\langle T,Q\rangle|}{\sqrt{P/6}}.
```

Indeed $`\|Q\|^2=P/6`$. For any three positive numbers $`d_1,d_2,d_3`$ with product one define the rescaled frame

```math
 C=(6/P)^{1/3}\frac13\sum_{j=1}^3 d_j^2 u_j u_j^* .
```

**Proposition.** With $`\lambda=\|G\|_{\mathrm{op}}`$,

```math
 \mathop{\mathrm{tr}}(A C)
 \ \ge\ \frac{(P/6)^{1/6}}{\sqrt{(1+\lambda)/4}}\,g
 \ \ge\ \left(\frac{4(2-\sqrt2)}3\right)^{1/6}g .
 \tag{1}
```

The last constant exceeds $`0.959`$. If the three vectors are orthonormal, the first bound gives a factor strictly above one. The proposition compares two different ways to measure a packet's response to a change in covariance. It does not give the cubic block inequality.

The root frames occur in Peng and Wu's [block order three manuscript](https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution/blob/27d8653d18ee0d3676b2149f5a321a8caf1596c9/sec_a3_cubic.tex). The interpolation here was motivated by the [diagonal scaling argument for orthogonal blocks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/minc/marcus-interpolation/scaling.md). Only the three-lines theorem is used below. The rescaling acts on two tensor slots at a time.

## Interpolation

Take $`B=A+\epsilon I`$ with $`\epsilon>0`$ and $`D=\mathop{\mathrm{diag}}(d_1,d_2,d_3)`$. Put $`m=\sum_j d_j^2 u_j^* B u_j`$. The flattening of $`T`$ with any one slot as row index is a matrix $`F`$ satisfying $`FF^*=A^2`$ by symmetry. Thus $`B^{-1} F`$ has operator norm at most one.

For complex $`z=(z_1,z_2,z_3)`$ with $`\sum z_j=1`$ and $`\Re z_j\ge0`$, use cyclic indices and put

```math
 X_j(z)= B^{(z_j-z_{j-1})/2}\, U\, D^{z_j+z_{j-1}} ,\qquad
 L(z)=\frac16\sum_{\pi\in S_3}
 \left\langle T,\bigotimes_{j=1}^3 X_j(z)e_{\pi(j)}\right\rangle .
```

The inner product is linear in its second entry. The function is holomorphic and bounded on this tube over the real simplex, since imaginary powers are unitary. At its real barycenter the three matrices equal $`UD^{2/3}`$. Thus $`L(1/3,1/3,1/3)=\langle T,Q\rangle`$ by the determinant condition on $`D`$.

We bound the modulus at all points whose real part is a vertex of the simplex. This suffices by the three-lines theorem. In detail, a common bound on two vertices with all allowed imaginary translates gives the same bound at every translate of the joining segment by applying the theorem on that complex line. Joining the segment to the last vertex then covers the barycenter.

Consider $`\Re z=(1,0,0)`$. The other cases follow by cyclic permutations. Denote the columns in slots one, two and three by $`r_j,B^{-1}w_j,v_j`$ respectively. We have

```math
 \sum_j\|r_j\|^2=\sum_j\|w_j\|^2=m,\qquad
 \|v_j\|=1,\qquad
 \|(v_j^*v_k)_{jk}\|_{\mathrm{op}}=\lambda .
```

Indeed, both of the first two column families after the indicated extraction have the form $`B^{1/2+it} U D^{1+is}`$ for some real $`s,t`$. The third has the form $`B^{it'} U D^{is'}`$.

Group the six summands according to the index $`i`$ used in the second slot. For the two remaining indices $`j,k`$ write

```math
 H_i=(r_j\otimes v_k+r_k\otimes v_j)/2.
```

Move $`B^{-1}`$ onto the second slot of $`T`$. The flattening bound gives

```math
 |L(z)|\le\frac13\sum_i\|w_i\|\,\|H_i\|
 \le\frac13\sqrt{m\sum_i\|H_i\|^2}.
```

Let $`M,N`$ be the Gram matrices of the $`r_j`$ and $`v_j`$ respectively. Expanding the squares gives

```math
 \sum_i\|H_i\|^2
 =\frac14\left(2m+\sum_{j\ne k}M_{jk}N_{kj}\right)
 =\frac14\left(m+\mathop{\mathrm{tr}}(MN)\right)
 \le\frac{1+\lambda}{4}m .
```

Taking the barycenter and letting $`\epsilon`$ decrease to zero yields

```math
 |\langle T,Q\rangle|\le
 \sqrt{\frac{1+\lambda}{4}}\,\frac13\sum_j d_j^2 u_j^*A u_j .
```

This gives the first inequality of (1).

## The scalar minimum

Write the eigenvalues of $`G`$ as $`1+2t,1-t+s,1-t-s`$ with $`1+2t=\lambda`$, $`0\le t\le1`$ and $`0\le s\le1-t`$. Since $`G`$ is a correlation matrix of order three,

```math
 P=\det G+2\sum_{j\lt k}|G_{jk}|^2
   =1+3t^2+2t^3+(1-2t)s^2.
```

The sixth power of the coefficient in (1) is $`4P/(3(1+t)^3)`$. For $`t\le1/2`$, use $`P\ge1+3t^2+2t^3`$. The derivative of this lower bound divided by $`(1+t)^3`$ has the sign of $`t^2+2t-1`$, giving a minimum at $`t=\sqrt2-1`$. For $`t\ge1/2`$ use $`s\le1-t`$ to obtain $`P\ge2-4t+8t^2`$. The quotient by $`(1+t)^3`$ now has derivative with the sign of $`(2t-1)(5-2t)`$, so its minimum is at $`1/2`$. The lower bounds agree there. At the first minimum $`P`$ in the bound is $`4(\sqrt2-1)`$, giving the claimed uniform coefficient.
