# A small-covariance estimate for cubic packets

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

Let $`T`$ be a symmetric unit tensor of order three in a finite-dimensional complex Hilbert space. Assume its one-slot density $`\rho`$ has rank at most three. The normalized polynomial is $`Q(z)=\langle T,z^{\otimes3}\rangle/\sqrt6`$, with the inner product linear in its second entry. All products of three linear forms satisfy the rank condition after normalization, since the first slot lies in the span of the three roots.

Write $`\mathbb E_V`$ for expectation under a centered circular complex Gaussian of covariance $`V`$. For $`V\succeq I`$ put

```math
 S=\sqrt{V-I-\log V},\qquad s=\mathop{\mathrm{tr}}(\sqrt\rho\,S).
```

**Proposition.** There is a matrix $`0\preceq B\preceq3\rho`$, $`\mathop{\mathrm{tr}} B\le1`$, such that $`W(z)=1-\mathop{\mathrm{tr}} B+z^*Bz`$ satisfies

```math
 \mathbb E_V\log W(z)\ge\frac{14}{25}\min\{s^2,(3/100)^2\}.
 \tag{1}
```

For every holomorphic polynomial $`f`$ one also has

```math
 \mathbb E_I|Q(z)f(z)|^2\ge\mathbb E_I W(z)|f(z)|^2 .
 \tag{2}
```

The coefficient in (1) is slightly larger than the constant $`0.5588`$ in the [fixed-list estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/cubic-field.md). Here the quadratic growth is established only up to $`s=0.03`$. This leaves a gap to the range in which a logarithmic bound for the full cubic suffices.

## A logarithm of a weighted sum of exponentials

Let $`Y_j`$ be independent exponential variables of mean one and take $`z_j\ge0`$ with $`0<x=\sum_j z_j\le1/2`$. Put $`q=\sum_j z_j^2`$. We claim

```math
 \mathbb E\log\left(1+\sum_j z_j(Y_j-1)\right)\ge-q/2 .
 \tag{3}
```

Set $`R=1+t\sum_j z_j(Y_j-1)`$ for $`0\le t\le1`$. Since $`R\ge1/2`$, differentiation under the integral and integration by parts against each exponential density give

```math
 -\frac{d}{dt}\mathbb E\log R
  =t\sum_j z_j^2 \mathbb E[Y_j/R^2].
```

If $`z_i\ge z_j`$, then $`\mathbb E[Y_i/R^2]\le\mathbb E[Y_j/R^2]`$. Indeed swapping $`Y_i,Y_j`$ preserves their law, and $`Y_i-Y_j`$ times the change from the swapped reciprocal square to the original one is nonpositive. The covariance of oppositely ordered quantities with weights $`z_j/x`$ is nonpositive. Hence

```math
 \sum_j z_j^2 \mathbb E[Y_j/R^2]\le
 q\,\mathbb E[Y/R^2],\qquad Y=x^{-1}\sum_j z_jY_j .
```

For $`a=tx\le1/2`$ one has $`Y/(1-a+aY)^2\le 2a+(1-2a)Y`$. After clearing denominators the difference is $`a(Y-1)^2[2(1-a)^2+a(1-2a)Y]`$. Thus the expectation is at most one. Integration proves (3), which also holds if all weights vanish.

## Choosing the coefficients

Take orthonormal eigenvectors $`u_i`$ of $`\sqrt\rho`$ for the positive eigenvalues $`a_i`$. Thus $`\sum_i a_i^2=1`$. Write

```math
 y_i=u_i^*(V-I)u_i,\qquad L_i=y_i-\log(1+y_i),
 \qquad s_0=\sum_i a_i\sqrt{L_i}.
```

The function $`y\mapsto\sqrt{y-\log(1+y)}`$ is concave on the nonnegative reals, by differentiation and $`2(y-\log(1+y))\le y^2`$. Applying Jensen in an eigenbasis of $`V`$ gives $`s\le s_0`$.

First assume $`s_0\le3/100`$. Use

```math
 K=14/5,\quad c_i=\min\{K a_i^2,y_i/(1+2y_i)\},
 \quad h=\sum_i c_i y_i,\quad
 B=\frac1{1-h}\sum_i c_i u_i u_i^* .
```

We check feasibility. Differentiation gives $`y_i^2/(2+2y_i)\le L_i\le y_i^2/(2+y_i)`$, hence $`y_i\le 2L_i+\sqrt{2L_i}`$. Thus $`c_i^3\le 2K a_i^2 L_i`$. By the rank bound and Cauchy–Schwarz,

```math
 \sum_i c_i\le(18K s_0^2)^{1/3}\le0.36,\qquad
 h\le 2K s_0^2+\sqrt{2K\sum_i c_i}\,s_0\le0.048 .
```

For the second estimate use $`\sum c_i^2/a_i^2\le K\sum c_i`$ and $`\sum a_i^2 L_i\le s_0^2`$. In particular $`K/(1-h)\le3`$ and $`\mathop{\mathrm{tr}} B\le1`$.

Let $`z_j`$ be the eigenvalues of $`(1-h)V^{1/2} B V^{1/2}`$. Their sum is $`h+\sum c_i\le1/2`$. Their squared sum satisfies

```math
 \sum_j z_j^2 = \sum_{i,k} c_i c_k |u_i^*Vu_k|^2
 \le h^2+\sum_i c_i^2(1+2y_i).
```

Here the off-diagonal squared entries are bounded by $`y_i y_k`$ since $`V-I`$ is positive semidefinite. Under the tilted Gaussian, $`(1-h)W`$ has the distribution in (3). Since $`-\log(1-h)\ge h+h^2/2`$, we obtain

```math
 \mathbb E_V\log W\ge\sum_i F_i,\qquad
 F_i=c_i y_i-c_i^2(1+2y_i)/2 .
```

Omit $`y_i=0`$, which gives no contribution to $`s_0`$. Otherwise $`F_i>0`$. For $`c_i=y_i/(1+2y_i)`$, the upper estimate on $`L_i`$ gives

```math
 a_i^2 L_i/F_i\le a_i^2(1+3y_i/(2+y_i)).
```

For $`c_i=K a_i^2<y_i/(1+2y_i)`$, use $`1/(1-t)\le1+2t`$ at $`t=c_i(1+2y_i)/(2y_i)\le1/2`$. This gives

```math
 a_i^2 L_i/F_i\le y_i/(K(2+y_i))+a_i^2(1+2y_i)/(2+y_i).
```

This second case occurs at most twice since some $`a_i^2\ge1/3`$. Hence

```math
 \sum_{i:y_i>0}\frac{a_i^2 L_i}{F_i}
 \le1+\frac2K+\frac32\sum_i a_i^2 y_i
 \le1+\frac2K+\frac32(2s_0^2+\sqrt2 s_0)<25/14.
```

Cauchy–Schwarz now gives $`\sum_i F_i\ge(14/25)s_0^2`$.

For larger $`s_0`$, choose $`V'=I+t(V-I)`$ so that the corresponding sum is $`3/100`$, by continuity on $`0\le t\le1`$. Keep the matrix $`B`$ constructed for $`V'`$. The eigenvalues of $`B^{1/2}VB^{1/2}`$ dominate those for $`V'`$ in increasing order by the variational characterization. Using the same independent exponentials for the two quadratic forms shows that the logarithmic expectation can only increase. This proves (1).

## Comparing the multiplication operators

For a holomorphic polynomial $`P`$, denote multiplication by it by $`M_P`$, with adjoint taken in the standard complex Gaussian polynomial norm. The product rule and the adjoint relation between coordinates and derivatives give

```math
 M_Q^* M_Q=\sum_\alpha M_{\partial^\alpha Q}M_{\partial^\alpha Q}^*/\alpha! .
```

The terms of derivative order three give the identity. For derivative order two, in coordinates $`\partial_i\partial_j Q=\sqrt6\sum_k\overline{T_{ijk}}z_k`$, and summing over ordered pairs with factor $`1/2`$ gives

```math
 \frac12\sum_{ij}M_{\partial_i\partial_j Q}M_{\partial_i\partial_j Q}^*
 =3\sum_{k,l}\rho_{lk} M_{z_k}M_{z_l}^* .
```

The remaining terms are positive semidefinite. Since $`B\preceq3\rho`$, replacing $`3\rho`$ by $`B`$ on the right decreases the quadratic form weakly. Finally the identity plus $`\sum_{k,l} B_{lk} M_{z_k}M_{z_l}^*`$ has quadratic form $`\mathbb E_I W|f|^2`$ by commuting the derivatives back to the left. This proves (2).

In a product of squared polynomial moduli the replacements may be made successively, since $`W`$ itself is a sum of squared moduli of a constant and linear forms. The comparison does not assert that the entire gain of an additional matching argument survives these replacements.
