# A nearly linear lower bound for positive factorization cost

For every fixed integer $`m\ge2`$, for all sufficiently large $n$ there exists a real positive definite matrix $A$ of order $n$ with

```math
\gamma_+(A)\ \ge\ c_m n^{1-1/m}\sum_{i,j}|A_{ij}|,\qquad c_m>0.
```

The bound holds even for complex factors. Together with the [upper bound](README.md) this determines the polynomial exponent of $`C_n`$ as one. The dependence on $m$ is not uniform.

## The strategy

We construct a real symmetric matrix $W$ of bounded norm and small row supports. Its spectral moments converge to the semicircle moments. For every unit vector supported on $`n^{1-1/(2m)}`$ or fewer coordinates, the spectral measure, in the limit, is a sum of squares of polynomials of degree at most $`m-1`$ times the semicircle measure. The vector may depend arbitrarily on the matrix.

These two properties have different uses. Take a polynomial $f$ that reproduces evaluation at a point strictly to the left of the spectrum. The first property makes the normalized trace pairing of $`f(W)`$ with a positive shift of $W$ strictly negative. The second makes the quadratic form of $`f(W)`$ asymptotically nonnegative on sparse vectors. Sampling coordinates converts that sparse test into a lower bound for every positive rank-one expansion.

We first give the deterministic argument using the [random matrix estimates](random.md). It is helpful to distinguish the ordering of the coordinates by size from the ordering of the eigenvalues. Only the former is used to define the subspaces below.

## Input and notation

Fix $`\rho=1/m`$, $`d=n^\rho`$. Set $`Q_0=1`$, $`Q_1(z)=z`$ and $`Q_{j+1}(z)=zQ_j(z)-Q_{j-1}(z)`$. These polynomials are orthonormal for

```math
d\mu(z)=\frac1{2\pi}\sqrt{4-z^2}\,\mathbf 1_{[-2,2]}(z)\,dz ,
```

as follows by substituting $`z=2\cos\theta`$ and using $`Q_j(2\cos\theta)=\sin((j+1)\theta)/\sin\theta`$.

Use the sequence $`W_n`$ from the [estimates](random.md). Each row has at most $`2d`$ nonzero entries, $`\|W_n\|\le K`$ for an absolute constant $`K\ge 3`$, and the normalized traces of fixed polynomials converge to their integrals against $`\mu`$. We recall precisely the other two estimates. For

```math
t\in\{\rho,2\rho,\ldots,1\},\qquad
0\lt4\eta\lt\varepsilon\lt t
```

with rational $`\eta,\varepsilon`$, take real vectors $u,v$ of bounded norm with at most $`n^{t-\varepsilon}`$ nonzero coordinates each and

```math
\|u\|_\infty,\|v\|_\infty\le n^{-(t-\rho-\eta/2)/2}.
```

Let $`C_{t-\eta}`$ clip coordinates to the interval $`[-n^{-(t-\eta)/2},n^{-(t-\eta)/2}]`$. For such input $u$ form the vectors

```math
y_0(u)=u,\quad y_1(u)=C_{t-\eta}(W_n u),\qquad
y_{j+1}(u)=C_{t-\eta}(W_n y_j(u)-y_{j-1}(u))\quad(j\ge1).
```

Then, uniformly over the indicated vectors, for each fixed $`j,k\ge1`$,

```math
\langle W_n u,v\rangle=o(1),\qquad
\langle y_j(u),y_k(v)\rangle=\delta_{jk}\langle u,v\rangle+o(1).
```

## Taking limits at the sparsity thresholds

Pass to a Hilbert space limit along a nonprincipal ultrafilter on the positive integers. One may start with any infinite subsequence of the $n$'s. Explicitly, use bounded sequences $`(z_n)`$, identify those whose difference has norm tending to zero along the ultrafilter, and take the limiting inner product and the completion. Write $`[z_n]`$ for the resulting vector. Bounded matrices $`W_n`$ induce a bounded self-adjoint operator $W$. Every ordinary limit used above also holds in this space. We use only linear operations, inner products and the following projections.

For $`0\lt t\le1`$ let $`L_t`$ be the closed span of classes represented by vectors on at most $`n^{t-\delta}`$ coordinates for some fixed $`\delta>0`$. Set $`L_0=0`$. The union over positive gaps $`\delta`$ is already a vector space, by slightly decreasing the gap. Write $`P_t`$ for orthogonal projection onto $`L_t`$ and $`R_t=I-P_t`$.

For every bounded sequence $`z_n`$,

```math
\lim_{\eta\downarrow0}[C_{t-\eta}(z_n)]=R_t[z_n]
```

in norm. Indeed clipping changes at most $`O(n^{t-\eta})`$ coordinates, so the $`R_t`$ part is unchanged. For any fixed bounded sequence $`w_n`$ supported on at most $`n^{t-\delta}`$ coordinates, clipping $`z_n`$ or $`z_n-w_n`$ gives the same class when $`\eta\lt\delta`$, since the norm of the difference is at most $`2n^{(\eta-\delta)/2}`$. The clipped norm is then at most $`\|[z_n]-[w_n]\|`$. Approximate $`P_t[z_n]`$ by such sequences and use Pythagoras. Clipping is nonexpansive, so the maps also act on the completion, and the same convergence holds there. In particular a fixed finite recursion with these clips converges to the recursion with $`R_t`$ by induction.

For the $m$ thresholds $`t=\rho,2\rho,\ldots,1`$, write

```math
X_t=L_t\ominus L_{t-\rho}.
```

For $`u\in X_t`$ define $`Y_0u=u`$, $`Y_1u=R_t Wu`$ and $`Y_{j+1}u=R_t(WY_j u-Y_{j-1}u)`$. The two uniform estimates imply

```math
\langle Wu,v\rangle=0,\qquad
\langle Y_j u,Y_k v\rangle=\delta_{jk}\langle u,v\rangle
\quad (u,v\in X_t,\ j,k\ge1).
```

Here are the details of the passage, since the coordinate bound and the support bound are different. Approximate $u$ in $`L_t`$ by a vector $`[w_n]`$ with norm-bounded representatives on at most $`n^{t-\varepsilon}`$ coordinates for a fixed rational gap. Delete entries larger in absolute value than $`n^{-(t-\rho-\eta/2)/2}`$. The deleted part belongs to $`L_{t-\rho}`$, since its support has size at most $`O(n^{t-\rho-\eta/2})`$. At $`t=\rho`$ it vanishes eventually. Its norm in the limit space is at most $`\|[w_n]-u\|`$, by orthogonality to $u$ and to the retained part. Apply the same construction to $v$, with a common gap. Thus the finite estimates apply to approximants with error at most twice the original approximation error, uniformly for all sufficiently small rational $`\eta`$. The recursion at any fixed depth is Lipschitz in its input with constant depending only on $K$ and depth. Let $`\eta`$ tend to zero first, using the clip limit, then let the approximation errors tend to zero. This proves both identities.

## A shift on the subspace reached from sparse vectors

Row sparsity gives $`W L_t\subset L_{t+\rho}`$ for $`t\le1-\rho`$, by symmetry and the support count. The factor two in the row bound can be absorbed by decreasing the positive gap. For $`t\lt1`$, the component of $`W X_t`$ above $`L_t`$ lies in $`X_{t+\rho}`$, and is an isometry of $`X_t`$ into that space by the case $`j=k=1`$. The component in $`X_t`$ vanishes. By self-adjointness there is no component below $`X_{t-\rho}`$, taking the lowest level to have no lower neighbor.

For $t=1$ use all the maps $`Y_j`$ on $`X_1`$. Their ranges $`Z_j=Y_j X_1`$, $`j\ge1`$, are mutually orthogonal, closed and perpendicular to $`L_1`$. For $`u\in X_1`$,

```math
W Y_j u=Y_{j+1}u+Y_{j-1}u,\qquad j\ge1 .
```

To see this, the component in $`L_1^\perp`$ follows from the recursion. For the other component, test against $`v\in X_1`$ and use $`\langle Y_j u,Wv\rangle=\delta_{j1}\langle u,v\rangle`$. Testing against $`L_{1-\rho}`$ gives zero by row sparsity.

Consequently on the closed orthogonal sum of the $`X_t`$ and the $`Z_j`$, the operator is $`W=D+D^*`$, where the isometry $D$ carries each level to the next by the upper component just described. For $`x\in L_1`$ we have $`(D^*)^m x=0`$. Write

```math
x=\sum_{j=0}^{m-1}D^j u_j,\qquad u_j=(I-DD^*)(D^*)^j x\in\ker D^* .
```

This is a telescoping identity. For $`u\in\ker D^*`$ the recurrence gives $`D^j u=Q_j(W)u`$. Also $`\langle Q_j(W)u,v\rangle=\delta_{j0}\langle u,v\rangle`$ for $`u,v\in\ker D^*`$. Expanding polynomials in the orthonormal basis $`Q_j`$ therefore gives, for every real polynomial $f$,

```math
\langle f(W)x,x\rangle=\int f(z)\left\|\sum_{j=0}^{m-1} Q_j(z)u_j\right\|^2\,d\mu(z).
```

## Separating the sparse vectors

Choose $`b=K+1`$, $`\xi=-b-2`$, and put

```math
f(z)=\sum_{\ell=0}^{2m-2} Q_\ell(\xi) Q_\ell(z),
\qquad A_n=bI+W_n,\qquad H_n=f(W_n)+b^{-1}I .
```

Integration against $`f\,d\mu`$ evaluates any polynomial of degree at most $`2m-2`$ at $`\xi`$. Thus the last integral is nonnegative, being the squared norm at $`\xi`$. In particular $`H_n`$ is positive semidefinite on all coordinate sets of size at most $`k_n=\lfloor n^{1-1/(2m)}\rfloor`$ once $n$ is sufficiently large. Otherwise take unit real witnesses along a violating subsequence. Their class belongs to $`L_1`$ and the limiting form of $`H_n`$ is at least $`1/b`$ there on unit vectors, a contradiction. Real symmetric principal blocks positive on real vectors are positive on complex vectors as well.

On the other hand the trace moments give

```math
\lim_{n\to\infty}\frac1n\mathop{\mathrm{tr}}(A_n H_n)
=\int (b+z)(f(z)+1/b)\,d\mu(z)=b+\xi+1=-1 .
```

Finally, if a Hermitian $H$ is positive semidefinite on every principal block of size at most $`k\ge2`$ and has diagonal entries at most $M$, then

```math
x^*H x\ge-\frac{M}{k-1}\|x\|_1^2 .
```

Indeed for $`x\ne0`$ take a random vector $V$ equal to $`\|x\|_1(x_i/|x_i|)e_i`$ with probability $`|x_i|/\|x\|_1`$ for nonzero coordinates. Its mean is $x$. The sum of $k$ independent copies has nonnegative quadratic form. Taking expectations gives $`0\le k M\|x\|_1^2+k(k-1)x^*H x`$.

Apply this to $`H_n`$, with $`M=1/b+\max_{|z|\le K}|f(z)|`$ fixed for the chosen $m$. Summing over any factorization of $`A_n`$ gives cost at least $`n(k_n-1)/(2M)`$ for large $n$. Yet $`A_n`$ is positive definite, has operator norm at most $`b+K`$ and has at most $`2d+1`$ nonzero entries per row. Cauchy–Schwarz bounds its entrywise sum by $`n(b+K)\sqrt{2d+1}`$. Division gives the asserted exponent.
