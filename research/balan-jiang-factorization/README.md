# The growth of the Balan–Jiang factorization constant

**Partial result.** See [issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513), based on [Oberwolfach Report 21/2024, p. 1174, Open Problem 11](https://ems.press/content/serial-article-files/49476#page=12).

**12 December 2026, stronger written lower bound.** The [path construction](paths.md) and [sparse orthogonal products](mixing.md) give

```math
 C_n\ge c\,\frac{n}{(\log n)^3\log\log n}
```

for all sufficiently large orders over both fields. The upper and lower bounds are now within a factor of order $`\log n\log\log n`$. [Scope, checks and limitations](paths-audit.md). A [spectral estimate](bands.md) also gives the cubic logarithm in the denominator whenever the count of positive normalized eigenvalues up to $u$ is at most $K n\sqrt u$ for fixed $K$. For the random paths, a [matching upper bound](path-order.md) now proves the displayed order on this family with probability tending to one. The order over all matrices remains open.

**Written argument, 11 December 2026.** The worst cost ratio has exponent one, yet it is sublinear. Over both the real and complex fields, for every $`\varepsilon>0`$ and all sufficiently large $n$,

```math
c_\varepsilon n^{1-\varepsilon}\le C_n\le C\frac{n}{\log^2(2+n)} .
```

The upper bound below uses the exact square root of a diagonally scaled matrix. The [lower bound](lower.md) uses [sparse Gaussian matrices](random.md) and a polynomial that evaluates at a point outside the spectrum. It improves on the [previous square-root lower bound](https://arxiv.org/abs/2405.06154) for the class of all positive semidefinite matrices. [Vaseghi's result](https://doi.org/10.5281/zenodo.25090762) for orthogonal projectors has different scope. The new examples are positive definite. A sharp estimate up to constant factors remains open in this argument.

**14 December 2026, Fourier bound.** For positive semidefinite convolutions on finite abelian groups, the [cube decomposition and perturbation estimate](abelian.md) improve the general upper bound to $`O(n/\log^{2+\delta}(2+n))`$, where $`\delta=\log_2(\pi^2/8)`$. On elementary abelian 2-groups one can take $`\delta=1`$. The estimate also allows a trace-norm error in the normalized resolvent. [Numerical checks](check_abelian.py). The unrestricted growth question remains open.

**Rank perturbations.** A [resolvent comparison](resolvent.md) bounds the cost ratio by $`O((s+r)/\log^2(2+s+r))`$ whenever the matrix differs by rank at most $r$ from a positive semidefinite block diagonal matrix with blocks of order at most $s$. It also covers paths with arbitrary scalar tridiagonal forms in changing bases. The [auxiliary rank estimate](rank-update.md) for differences of fractional powers in the regular norm has matching upper and lower bounds. The examples attaining that estimate admit inexpensive positive factorizations.

**Lean status:** none. No independent review. The [source and proof audit](REVIEW.md) describes the scope of the [exact polynomial checks](verify.py).

## Normalization

Write $`|M|`$ for the entrywise absolute value and $`\|M\|`$ for the Euclidean operator norm. We seek to minimize $`\sum_k\|x_k\|_1^2`$ over decompositions $`A=\sum_k x_k x_k^*`$. Denote the infimum by $`\gamma_+(A)`$ and its worst ratio to the entrywise sum for nonzero $A$ by $`C_n`$.

Assume $`A\ne0`$ and omit any zero rows and the corresponding columns. Zeros can be reinserted in all the vectors. Put

```math
d_i=\sum_j |A_{ij}|,\qquad D=\mathop{\mathrm{diag}}(d_i),\qquad
v_i=\sqrt{d_i},\qquad B=D^{-1/2}AD^{-1/2}.
```

Then $`|B|v=v`$, and $`|B|`$ has operator norm one. Indeed it is symmetric and similar, by scaling with $v$, to a stochastic matrix. Entrywise domination implies operator norm domination, by applying the triangle inequality to each coordinate. Consequently $`0\preceq B\preceq I`$. Take the columns of $`D^{1/2}B^{1/2}`$ as the factors. Their cost satisfies

```math
\sum_k\|x_k\|_1^2=\big\||B^{1/2}|^T v\big\|_2^2
\le\big\||B^{1/2}|\big\|^2\sum_{i,j}|A_{ij}|.
```

The factorization uses the exact positive square root. A polynomial will estimate its cost.

## Approximation

For a polynomial $p$ write $`L(p)`$ for the sum of the absolute monomial coefficients. For all integers $`m\ge0`$ there is a real polynomial $`p_m`$ of degree at most $m$ with

```math
\max_{0\le x\le1}|\sqrt{x}-p_m(x)|\le\frac{2}{\pi(2m+1)},
\qquad L(p_m)\le\frac{4}{\pi}\,7^m .
```

For this, let $`T_j(\cos\theta)=\cos(j\theta)`$ and set

```math
p_m(x)=\frac2\pi+\frac4\pi\sum_{j=1}^m
  \frac{(-1)^{j-1}}{4j^2-1}T_j(2x-1).
```

The infinite series represents $`\sqrt{x}`$. Setting $`x=(1+\cos\theta)/2`$ turns it into the cosine series of $`\cos(\theta/2)`$ on $`[0,\pi]`$. The coefficients follow by integrating products of cosines, and the series converges absolutely and uniformly. The error bound follows by telescoping the absolute coefficients, since

```math
\frac{1}{4j^2-1}=\frac12\left(\frac{1}{2j-1}-\frac{1}{2j+1}\right).
```

By the recurrence $`T_{j+1}(z)=2zT_j(z)-T_{j-1}(z)`$, the coefficient norms of $`T_j(2x-1)`$ start at one and three, and each next norm is at most six times the last plus the preceding one. Thus they are at most $`7^j`$. The bound on $`L(p_m)`$ follows by summing the absolute coefficients of the cosine series.

## Cost estimate

For all $`j\ge0`$ we have $`|B^j|\le |B|^j`$ entrywise, so $`\big\||p_m(B)|\big\|\le L(p_m)`$. For the error $`E=B^{1/2}-p_m(B)`$ we use its Frobenius norm. The spectral theorem gives

```math
\big\||E|\big\|\le\|E\|_F\le\sqrt n\,\|E\|\le\frac{2\sqrt n}{\pi(2m+1)} .
```

Combining these estimates gives the explicit bound

```math
C_n\le\left(\frac4\pi\,7^m+\frac{2\sqrt n}{\pi(2m+1)}\right)^2 .
```

Taking $`m=\lfloor(\log n)/(4\log 7)\rfloor`$ proves the asserted order. The construction works over the original scalar field.
