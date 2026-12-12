# Positive eigenvalues near zero and the factorization cost

This is a partial result on [Balan–Jiang factorization](README.md) and [Open Problem 11 in the Oberwolfach report](https://ems.press/content/serial-article-files/49476#page=12). It extends the upper bound for the [path examples](paths.md#an-upper-bound-specific-to-these-examples) to a spectral condition. It also gives a necessary condition on a family attaining the order of the current general upper bound.

## A bound for each matrix

Let $`A`$ be a nonzero positive semidefinite matrix of order $`n`$ over either field. Drop zero rows and columns. As in the [normalization](README.md#normalization), put

```math
 d_i=\sum_j |A_{ij}|,\qquad D=\mathop{\mathrm{diag}}(d_i),\qquad
 B=D^{-1/2}AD^{-1/2},\qquad
 R(A)=\frac{\gamma_+(A)}{\sum_{i,j}|A_{ij}|}.
```

Write $`\lambda_j`$ for the eigenvalues of $`B`$, with multiplicity. They lie in $`[0,1]`$. Put $`L=\log(2n)`$.

**Theorem.** For every fixed $`h>0`$,

```math
 R(A)\le C_h\left(\sqrt n+
 \sum_j \frac{\lambda_j}{(1+L\sqrt{\lambda_j})^h}\right).
 \tag{1}
```

In particular, if for some fixed $`a>0`$ and $`K\ge1`$,

```math
 \#\{j:0\lt\lambda_j\le u\}\le K n u^a
 \quad (0\lt u\le1),
 \tag{2}
```

then

```math
 R(A)\le C_a K\,\frac{n}{L^{2+2a}}.
 \tag{3}
```

There is no restriction on the nullity. For $`a=1/2`$ this gives $`O_K(n/L^3)`$. The [lower bound](paths.md) attains this order within a factor $`O(\log L)`$ in that same class, as checked below.

**Necessary concentration.** Fix $`c>0`$. If $`R(A)\ge c n/L^2`$ and $`n`$ is sufficiently large depending on $`c`$, there are constants $`b_c,B_c,\delta_c>0`$ such that

```math
 \#\{j:b_c/L^2\le \lambda_j\le B_c/L^2\}\ge\delta_c n.
 \tag{4}
```

A cluster of this size is possible, so (4) alone does not improve the worst-case upper bound.

## A polynomial that is accurate away from the origin

We use the elementary kernel construction behind Jackson approximation. Fix an integer $`r\ge2`$. For $`m\ge2`$ normalize

```math
 K(u)=Z^{-1}\left|\sum_{\ell=0}^{m-1}e^{i\ell u}\right|^{2r},
 \qquad \int_{-\pi}^{\pi}K(u)\,du=1.
```

This is nonnegative and even, of trigonometric degree $`r(m-1)`$. For $`|u|\le1/m`$ the real part of the sum is at least $`m\cos(1)`$, so $`Z\ge c_r m^{2r-1}`$. For $`0\lt |u|\le\pi`$ the geometric sum has modulus at most $`\min(m,\pi/|u|)`$. Integration gives

```math
 \int_{\delta\le |u|\le\pi}K(u)\,du
 \le C_r (1+m\delta)^{1-2r}
 \quad(0\le\delta\le\pi).
```

Let $`s(\theta)`$ be the sign of $`\sin\theta`$, taking value zero at its zeros. Set

```math
 P(\theta)=\sin\theta\int_{-\pi}^{\pi} K(u)s(\theta-u)\,du.
```

The integral is an odd trigonometric polynomial changing sign under a shift by $`\pi`$. Thus $`P`$ is even and $`\pi`$-periodic, bounded by one, and has degree at most $`r(m-1)+1`$. It is a polynomial $`p(\sin^2\theta)`$, by writing $`\cos(2k\theta)=T_k(1-2\sin^2\theta)`$ for the Chebyshev polynomial $`T_k`$. In particular $`p(0)=0`$.

For $`x=\sin^2\theta`$ with $`0\le\theta\le\pi/2`$, the sign in the integral is positive whenever $`|u|\lt\theta`$. Since $`\theta\ge\sqrt x`$, the tail estimate gives

```math
 |\sqrt x-p(x)|\le C_r\sqrt x\,(1+m\sqrt x)^{1-2r}.
 \tag{5}
```

Every cosine coefficient of $`P`$ has modulus at most two. The sum of absolute monomial coefficients of $`T_k(1-2x)`$ is at most $`7^k`$ by the three-term recurrence. Summing the geometric series, the corresponding coefficient sum for $`p`$ is at most $`3\cdot 7^{rm}`$.

## Proof of the estimates

Use the columns of $`D^{1/2}B^{1/2}`$ as factors. For a matrix $`M`$ write $`|M|`$ for entrywise modulus and $`\|M\|`$ for Euclidean operator norm. The normalization gives $`R(A)\le\|\,|B^{1/2}|\,\|^2`$ and $`\|\,|B|\,\|=1`$. Consequently

```math
 \begin{aligned}
 \sqrt{R(A)}
 &\le \|\,|p(B)|\,\|+\|B^{1/2}-p(B)\|_F\\[2pt]
 &\le 3\cdot7^{rm}
   +C_r\left(\sum_j \lambda_j(1+m\sqrt{\lambda_j})^{2-4r}\right)^{1/2}.
 \end{aligned}
```

Here the polynomial bound uses $`|B^k|\le |B|^k`$ entrywise, and the Frobenius norm uses (5). Take $`4r-2\ge h`$ and $`m=\lfloor L/(4r\log 7)\rfloor`$. This gives (1) for large $`n`$. Increasing $`C_h`$ handles the remaining orders by $`R(A)\le n`$, from Cauchy–Schwarz on any factorization.

For (3), take $`h>2+2a`$ and $`n\ge2`$. The terms with $`0\lt\lambda_j\le L^{-2}`$ contribute at most $`KnL^{-2-2a}`$. In each band $`2^k\lt L\sqrt{\lambda_j}\le2^{k+1}`$, $`k\ge0`$, (2) gives a bound

```math
 C_a Kn L^{-2-2a}\,2^{(2+2a-h)k}.
```

This also holds for the last band by using the bound $`n`$ for its count. Sum the series and absorb $`\sqrt n`$ into the stated estimate.

For (4), apply (1) with $`h=6`$ and multiply by $`L^2/n`$. The function $`z^2/(1+z)^6`$ is bounded and tends to zero both at zero and at infinity. If its average on the $`L\sqrt{\lambda_j}`$ is bounded below by a positive constant, a positive proportion of the $`n`$ terms must belong to some fixed compact interval in $`(0,\infty)`$. Here one can pad the list with zeros.

## Scope of the spectral condition

For the [path matrices in (2) of the construction](paths.md#a-positive-definite-matrix-of-small-entrywise-norm), write $`G`$ for the form before the negative shift. There are $`T+1`$ times and width $`w=bN`$. The coercivity estimate there gives $`G\succeq (20T^2)^{-1}I`$. Thus

```math
 A\succeq \tfrac45 G,\qquad A\succeq (25T^2)^{-1}I.
```

Dropping the endpoint penalties from $`G`$ gives the ordinary path Laplacian tensored with $`I_w`$ in transported coordinates. In the original basis $`D\preceq 7I`$ by the two transitions per row of absolute sum at most $`\sqrt2`$ each, the diagonal at most two from the path, and the endpoint penalty of absolute row sum at most $`2/T`$. The minimum principle for the quotient $`x^*Ax/(x^*Dx)`$ gives no eigenvalue below $`1/(175T^2)`$. It bounds the count up to $`u`$ by $`w`$ times the number of path eigenvalues at most $`35u/4`$. Substituting the vectors $`(\cos(\pi j(t+1/2)/(T+1)))_{t=0}^T`$ gives all $`T+1`$ path eigenvalues, since they are distinct. They are

```math
 4\sin^2\left(\frac{\pi j}{2(T+1)}\right)\ge \frac{4j^2}{(T+1)^2}
 \qquad(0\le j\le T).
```

Hence the count is at most $`Cw(1+T\sqrt u)`$ above the cutoff, which proves (2) with $`a=1/2`$ and an absolute $`K`$.

In contrast, take a direct sum of copies of

```math
 \begin{pmatrix}1&1-\epsilon\\1-\epsilon&1\end{pmatrix},
 \qquad \epsilon=L^{-2},\quad n\ge 2\text{ even}.
```

Half the normalized eigenvalues equal $`\epsilon/(2-\epsilon)`$, and the other half equal one. This family fails (2) for every fixed $`a,K`$. Its ratio is one, by splitting each block into $`\epsilon I`$ and a positive multiple of the all-ones matrix and using the triangle inequality for the reverse bound. Thus spectral concentration at the scale in (4) can also come from purely local interactions.

**Checks and limits, 12 December 2026.** The argument above checks the two endpoint errors of the scalar approximation, the normalization in the original basis and the count after the change of basis separately. The path lower bound uses the earlier [mixing estimate and trace test](paths-audit.md). This note gives neither an unrestricted estimate of order $`n/L^3`$ nor an example of order $`n/L^2`$. For sources and the bounded priority screen see the [factorization audit](paths-audit.md). A further search for normalized eigenvalue counts, small eigenvalues and Chebyshev bounds with Balan and Jiang found no resolution of the full growth question. The authoring session checked the written proof. There is no independent review, external refereeing or Lean verification.
