# A sharp rank bound for fractional powers in the regular norm

[Application to positive factorization](resolvent.md) · [Exact checks](check_rank_update.py) · [Issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513)

Write $`\rho(A)=\|\,|A|\,\|_{2\to2}`$ for the **regular norm**, taking the entrywise modulus before the Euclidean operator norm. It is submultiplicative since $`|AB|\le |A|\,|B|`$ entrywise. It lies between the operator and Frobenius norms.

**Theorem.** Fix $`0\lt\alpha\lt1`$. Over either the real or the complex field, for every integer $r\ge1$,

```math
 \sup \rho(A^\alpha-B^\alpha)
 \asymp_\alpha \frac{\sqrt r}{\log^{2\alpha}(2+r)}.
 \tag{1}
```

The supremum is over pairs of positive semidefinite matrices of any common order with $`\rho(A),\rho(B)\le1`$ and $`\mathop{\mathrm{rank}}(A-B)\le r`$. In particular the change for square roots is of order $`\sqrt r/\log(2+r)`$. This concerns the actual matrix square roots. The Balan–Jiang constant additionally optimizes over all positive factorizations and its sharp order remains open here.

The first step is to make the polynomial error regular as a function of a **resolvent**. Approximating two powers separately in operator norm and then charging a Frobenius error in the ambient dimension would give the wrong parameter.

## 1. A polynomial with a controlled residual

Let $m\ge2$ be an integer. Put

```math
 F_m(x)=\frac{1-T_m(1-2x)}{2m^2 x},\qquad
 Q_m(u)=F_m(u/m^2)^4,
```

where $T_m$ is the Chebyshev polynomial of the first kind and $F_m(0)=1$. For $x=\sin^2\theta$ we have $`F_m(x)=(\sin(m\theta)/(m\sin\theta))^2`$. On $`0\le u\le m^2`$,

```math
 0\le Q_m(u)\le \min(1,u^{-4}),\qquad
 |Q'_m(u)|\le C(1+u)^{-4}.
 \tag{2}
```

For the derivative use $`|T_j'(z)|\le j^2`$ on $[-1,1]$, immediate from the sine quotient. The expansion

```math
 F_m(x)=\frac{m+2\sum_{j=1}^{m-1}(m-j)T_j(1-2x)}{m^2}
```

bounds $`|F'_m(x)|`$ by $2m^2$. For $x\ge m^{-2}$ direct differentiation of the quotient improves this to $2/x$. These two bounds give (2).

For $v\ge0$ we also have

```math
 Q_m(-v)\ge (1+v/4)^4 .
 \tag{3}
```

In fact $T_m(1+z)$ has nonnegative coefficients and begins with
$`1+m^2z+m^2(m^2-1)z^2/6`$. This follows by substituting into the Chebyshev differential equation
$`(1-x^2)T_m''-xT_m'+m^2T_m=0`$, obtained by differentiating $T_m(\cos t)=\cos(mt)$. Consecutive coefficients in $z$ have ratio $`(m^2-j^2)/((j+1)(2j+1))`$ from degree $j$ to degree $j+1$. Hence $`F_m(-v/m^2)\ge1+(1-m^{-2})v/3`$.

Put $`c_\alpha=(\int_0^\infty t^{\alpha-1}/(1+t)\,dt)^{-1}`$. Scaling gives

```math
 x^\alpha=c_\alpha\int_0^\infty t^{\alpha-1}\frac{x}{x+t}\,dt
 \qquad(x\ge0).
```

Insert $`1-Q_m(m^2 x)/Q_m(-m^2t)`$ in the integrand to define $p_m(x)$. The inserted factor cancels $x+t$. Thus $p_m$ is a polynomial of degree at most $4(m-1)$. The integral of its coefficients exists by interpolation at a fixed set of distinct points of $[0,1]$, since there the inserted factor is between zero and one. In particular $`0\le p_m(x)\le x^\alpha`$ on $[0,1]$. The sum of its absolute monomial coefficients is at most $`3\cdot7^{4m}`$. Indeed in the basis $T_j(1-2x)$ the coefficients have modulus at most two by cosine orthogonality, and the monomial coefficient sums of the basis polynomials are at most $7^j$ by the three-term recurrence.

With $`u=m^2x`$ the residual is

```math
 E_m(x)=x^\alpha-p_m(x)=m^{-2\alpha}Q_m(u)I_m(u),\qquad
 I_m(u)=c_\alpha\int_0^\infty
  \frac{v^{\alpha-1}}{Q_m(-v)}\frac{u}{u+v}\,dv.
 \tag{4}
```

Here $`0\le I_m(u)\le u^\alpha`$ and $I_m$ is uniformly bounded by (3).

## 2. Upper bound

If $A,B$ are positive contractions and $`\mathop{\mathrm{rank}}(A-B)\le r`$, then

```math
 \|E_m(A)-E_m(B)\|_F\le C_\alpha m^{-2\alpha}\sqrt r .
 \tag{5}
```

To see this put $`U=m^2 A,\ V=m^2 B`$. For $v>0$ the difference of $U(U+vI)^{-1}$ and $V(V+vI)^{-1}$ has rank at most $r$ by the inverse difference identity. Its operator norm is at most one since the two terms are positive contractions. Thus its Frobenius norm is at most $\sqrt r$. Integrating with (3) gives $`\|I_m(U)-I_m(V)\|_F\le C_\alpha\sqrt r`$.

By (2), $Q_m(u)$ as a function of $1/(1+u)$ is uniformly Lipschitz. For any Lipschitz scalar function $h$ and Hermitian $X,Y$ with spectra in its domain we have

```math
 \|h(X)-h(Y)\|_F\le \mathop{\mathrm{Lip}}(h)\|X-Y\|_F .
```

Indeed in the eigenbasis of $X$ on the left and that of $Y$ on the right each entry is an overlap of basis vectors times the corresponding difference of scalar values. Apply this with $`X=(I+U)^{-1}`$, $`Y=(I+V)^{-1}`$. The same rank argument bounds $`\|Q_m(U)-Q_m(V)\|_F`$ by $C\sqrt r$. Expanding the difference of the two products in (4) and using uniform operator bounds proves (5).

The polynomial parts have regular norm at most $`3\cdot7^{4m}`$ each, by the hypotheses of (1). The residual difference has regular norm bounded by (5). Choose $`m=\max(2,\lfloor\log(2+r)/(16\log 7)\rfloor)`$. The polynomial cost is $`O(1+r^{1/4})`$, which proves the upper bound.

## 3. Matching examples

The construction uses the [path changes of basis](paths.md) with just one copy, deterministic rotations, and no endpoint subspaces. Let $D=2^p$ for $p\ge1$ and number $4p$ time slices from 1. The matrix $H$ on the time coordinate has diagonal 2 and adjacent entries $-1$, all others zero. This is the Dirichlet path Laplacian, positive definite by its sum of squared differences including the two zero boundary values.

Write $O$ for a block diagonal orthogonal change of basis. The first $p$ blocks are identities of order $D$. In the next $p$ blocks successively apply one normalized two-by-two Hadamard matrix to each of the $p$ binary tensor factors, keeping all earlier changes. The rest of the blocks equal the final Walsh matrix $W$. Thus each transition is an identity or a single two-coordinate mixing step per row, and all entries of $W$ have modulus $1/\sqrt D$.

Put

```math
 A=O^T(H\otimes I_D)O/5 .
```

Obtain $B$ by setting the two off-diagonal blocks between times $2p$ and $2p+1$ to zero. This is a direct sum of principal submatrices. Both matrices are positive definite, have regular norm at most $`(2+2\sqrt2)/5\lt1`$ by row sums, and differ by rank $2D$.

For $`p/2\le i\le p`$ and $`3p+1\le j\le 7p/2+1`$ within the path, we have

```math
 -(H^\alpha)_{ij}\ge c_\alpha' p^{-1-2\alpha}.
 \tag{6}
```

For $i\le j$ the inverse of $H+tI$ has entry

```math
 \frac{\sinh(i\theta)\sinh((4p+1-j)\theta)}
      {\sinh\theta\,\sinh((4p+1)\theta)},\qquad
 2\cosh\theta=2+t .
```

Substitution in the three-term difference equation verifies this formula, with zero boundary values and a unit source at $j$. It is positive for every $t>0$ and bounded below by a constant times $p$ on $`p^{-2}\le t\le2p^{-2}`$, since $\theta\asymp1/p$ there and both numerator arguments are bounded below. In the integral formula for $H^\alpha$ the off-diagonal entry is $`-c_\alpha\int_0^\infty t^\alpha (H+tI)^{-1}_{ij}\,dt`$. Restriction to that interval proves (6).

Across this rectangle the corresponding blocks of $B^\alpha$ vanish. Those of $A^\alpha$ equal $`5^{-\alpha}(H^\alpha)_{ij} W`$. The entrywise modulus thus contains a rectangle of dimensions each at least $pD/2$, with entries bounded below by $`c_\alpha'' p^{-1-2\alpha}/\sqrt D`$. Test with constant unit vectors on the two sides. This gives a lower bound of order $`\sqrt D/p^{2\alpha}`$. Take the largest $D$ with $2D\le r$ for $r\ge4$ and use the scalar pair $1,0$ for smaller $r$. This proves (1).

These examples also explain a limitation for positive factorization. The path energy has the direct decomposition into adjacent differences and endpoint squares. After the rotations a single difference across a dense pair of bases could be expensive, but here consecutive rotations are sparse. Every factor has at most three entries, so the cost ratio is at most three by Cauchy–Schwarz. Sharpness of (1) alone cannot settle the unrestricted growth question.
