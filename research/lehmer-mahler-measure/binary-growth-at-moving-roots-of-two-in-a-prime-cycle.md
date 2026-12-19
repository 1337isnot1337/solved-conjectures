# Binary growth at moving roots of two in a prime cycle

Let $`p`$ be an odd prime and $`x\in\mathbb F_p^\times`$. Suppose one of $`x^a,x^{-a}`$ is $`2`$ or $`-2`$ for a positive integer $`a`$. Write $`S_n(x)`$ for the support of $`W_n=\sum_{i=0}^{n-1}\epsilon_i x^i`$ with independent fair bits, and $`E_n=-\ln\max_z\Pr(W_n=z)`$. There are absolute constants $`K_1,K_2`$ such that, for every $`n\ge1`$,

```math
 E_n\ge\min(n\ln2,\ln p)-K_1a,\qquad
 S_n(x)=\mathbb F_p\quad\text{if}\quad
 n\ge\log_2p+\tfrac a2\log_2\ln(2a)+K_2a.                             \qquad (1)
```

Thus at $`n=\lceil\log_2p\rceil`$ and $`a=o(n)`$ there are at least $`p^{1-o(1)}`$ distinct ordinary sums. The information bound for full coverage is $`n\ge\log_2p`$, attained to first order whenever $`a\ln\ln(3a)=o(\ln p)`$. No restriction on the multiplicative order is needed. The earlier rational-return estimate gives positive exponential growth throughout $`a=O(n)`$. [Binary growth from a moving rational return](binary-growth-from-the-order-or-a-moving-rational-return.md)

## Counting and covering the digit box

Write $`b=\pm2`$ and first suppose $`x^a=b`$. Group the digits by their index modulo $`a`$. Lane $`j`$ has $`m_j`$ sites, where $`0\le j<a`$, and gives a uniformly chosen integer in an interval of $`2^{m_j}`$ consecutive integers, times $`x^j`$. Indeed the signs for negative $`b`$ only translate the ordinary binary interval, by complementing the bits in odd positions of each lane. Distinct lanes are independent. With $`l_j=2^{j/a}`$ we have $`2^{n/a}\le l_j2^{m_j}<2^{1+n/a}`$, also for empty lanes.

Give the integer coordinate vectors weights $`l_j`$, and let $`\Lambda`$ be the image under this diagonal scaling of the kernel of $`v\mapsto\sum_j v_jx^j\bmod p`$. It has determinant $`p2^{(a-1)/2}`$. Multiplication by $`T`$ in $`\mathbb Q[T]/(T^a-b)`$ preserves this kernel lattice and becomes $`2^{1/a}`$ times an isometry in the weighted coordinates. It has no proper nonzero invariant rational subspace by Eisenstein at two. Here and below a rational subspace is taken relative to the underlying lattice.

We use a slope observation. For a rank-$`D`$ lattice $`L`$, take the lower convex hull of the points $`(j,\ln\det M)`$ for all rank-$`j`$ sublattices, including $`(0,0)`$. Its slopes $`s_1\le\cdots\le s_D`$, repeated according to horizontal lengths, have mean $`D^{-1}\ln\det L`$. If $`TL\subseteq L`$, $`\|T\|\le e^v`$ with $`v\ge0`$, and $`T`$ is rationally irreducible, then $`s_{j+1}-s_j\le v`$. To see this, at a strict break choose a saturated sublattice $`M`$ attaining the vertex of rank $`j`$. Log determinants of its rank-$`h`$ orthogonal quotients by primitive kernels are at most $`hs_j`$, by subtracting the log determinant of the kernel. Every rank-$`h`$ sublattice of the projection of $`L`$ off $`M`$ has log determinant at least $`hs_{j+1}`$ by taking its full preimage. Projection of $`TM`$ to that quotient has positive rank $`h`$ by irreducibility, and its determinant is at most $`e^{hv}`$ times the determinant of the corresponding orthogonal quotient of $`M`$. This proves the bound. Minima at the vertices exist by discreteness of the exterior powers of $`L`$.

A lattice is weakly stable if every nonzero sublattice has determinant at least one. The slopes of $`L^*`$ are $`-s_D,\ldots,-s_1`$, by the determinant identity for a saturated sublattice and its orthogonal complement in the dual. Each extreme slope differs from the mean by at most $`(D-1)v/2`$. Applying this with $`D=a`$ and $`v=(\ln2)/a`$ shows that both

```math
                    p^{-1/a}\Lambda,\qquad 2p^{1/a}\Lambda^*
                    \quad\text{are weakly stable}.                    \qquad (2)
```

For a weakly stable lattice $`L`$ of rank $`D`$, its Gaussian mass at scale one satisfies $`\sum_{w\in L}e^{-\pi\|w\|_2^2}\le(1-e^{-1/(2e)})^{-D}`$. Poisson summation shows that a translated Gaussian sum is at most its centered value and that increasing the scale from one to $`t\ge1`$ increases the centered mass by at most $`t^D`$. Hence every translate of a ball of radius $`z\sqrt D`$ contains at most $`C^D\max(1,z)^D`$ lattice points: take the Gaussian at scale $`\max(1,z)`$ and multiply by $`e^{\pi D}`$. Also, if $`L^*`$ is weakly stable, every translate of the coordinate cube with half-side $`C\sqrt{\ln(2D)}`$ meets $`L`$. This uses the sup-norm covering theorem and $`\mathbb E\|G\|_\infty\le\sqrt{2\ln(2D)}`$ for a standard Gaussian $`G`$. [Letwin, Reis and Rothvoss, Theorem 1.2 and Corollary 4.4](https://arxiv.org/html/2610.29238v2)

In the first scaling of (2) the digit box has Euclidean radius at most $`\sqrt a(2^n/p)^{1/a}`$. Each modular fiber thus contains at most $`C^a\max(1,2^n/p)`$ of its $`2^n`$ equiprobable points, proving the entropy bound. By the second scaling the sup-norm covering radius of $`\Lambda`$ is $`O(p^{1/a}\sqrt{\ln(2a)})`$. Use the open box with boundaries half an integer beyond each lane's extreme digits before weighting: its integer points are precisely the allowable digits and its least weighted side is at least $`2^{n/a}`$. The strict covering-radius inequality follows by increasing $`K_2`$ in (1). It places one representative of each coset inside this box. Multiplying the entire reversed list by $`x^{n-1}`$ shows that $`x`$ and $`x^{-1}`$ have identical support sizes and atom multisets, and preserves full coverage.

## An elementary lower bound for the spectral gap

Use the nonlazy normalized Laplacian of the additive Cayley multigraph with labels $`\pm x^i`$, $`0\le i<n`$. Write $`\lambda_n`$ for its first positive eigenvalue. Uniformly for $`a\le n`$,

```math
                   \lambda_n\ge\frac{c}{n}
                          \min\{1,(2^n/p)^{2/a}\}.                        \qquad (3)
```

For $`0\ne h\in\mathbb F_p`$ let $`U=\sum_{i<n}\|h x^i/p\|_{\mathbb R/\mathbb Z}^2`$. If $`U<1/16`$, the centered angles at indices $`i,i+a<n`$ are related by multiplication by $`b`$ as real numbers: the earlier angle has absolute value strictly below $`1/4`$, so its double stays in the centered interval. Take the centered integer lifts $`z_j\equiv h x^j\pmod p`$, $`0\le j<a`$, and put $`Z(T)=\sum_{j<a}z_jT^{a-1-j}`$. In $`\mathbb F_p[T]/(T^a-b)`$ one has $`(T-x)Z=0`$, so multiplication by $`Z`$ has rank at most one. Its integer determinant in $`\mathbb Z[T]/(T^a-b)`$ is nonzero by irreducibility and has at least $`a-1`$ factors of $`p`$ by Smith normal form. The roots of $`T^a-b`$ are equally spaced on the circle of radius $`2^{1/a}`$. Taking the quadratic mean of $`Z`$ at those roots and applying the arithmetic–geometric mean inequality gives

```math
 p^{a-1}\le |N(Z)|\le
  2^{a-1}\left(\sum_{j\lt a}z_j^2 2^{-2j/a}\right)^{a/2}.
```

The last angle in each nonempty lane has absolute value $`2^{m_j-1}|z_j|/p`$. Squaring and using $`2^{m_j+j/a}\ge2^{n/a}`$ yields $`U\ge(2^n/p)^{2/a}/16`$. The eigenvalue at $`h`$ is $`n^{-1}\sum_i(1-\cos(2\pi h x^i/p))\ge8U/n`$. Reversal preserves the full spectrum by relabeling the characters. The order $`1/n`$ at the binary width is attained at $`x=2`$: the mode $`h=1`$ has bounded total energy by the geometric sum $`\sum_{i<n}4^i/p^2`$.

## Fixed expanding norm-two bases

Let $`P`$ be the monic minimal polynomial of a fixed algebraic integer $`\beta`$ of degree $`s`$, with all its conjugates of modulus strictly greater than one and $`|P(0)|=2`$. For every prime-field root of $`P(x^a)=0`$ one has

```math
 E_n(x)\ge\min(n\ln2,\ln p)-O_P(a),\qquad
 S_n(x)=\mathbb F_p\quad\text{if}\quad
 n\ge\log_2 p+\tfrac{sa}{2}\log_2\ln(2a)+O_P(a),                       \qquad (4)
```

where the last term in the sufficient condition is a positive constant times $`a`$. The polynomial $`P(T^a)`$ is irreducible: every nonconstant monic integral factor has all its roots outside the unit circle and hence has constant term of absolute value at least two. Every native binary word at a root is distinct, since a nonzero signed return after trimming its initial zeroes has constant term $`\pm1`$.

Use $`a`$ lanes over $`O=\mathbb Z[\beta]`$ in its real Minkowski space, keeping two real coordinates for a complex place. In lane $`j`$ scale the $`\sigma`$ coordinate by $`|\sigma\beta|^{(j-n)/a}`$. All digit vectors have Euclidean norm $`O_P(\sqrt a)`$ by geometric summation. The evaluation-kernel lattice has determinant $`p\,\mathop{\mathrm{covol}}(O)^a 2^{(a-1)/2-n}`$, counting conjugates with multiplicity. The action of $`T`$ shifts the lanes and multiplies the last by $`\beta`$ on wrapping, so its norm is at most $`\max_\sigma|\sigma\beta|^{1/a}`$. Its rational irreducibility gives the preceding slope bound in dimension $`sa`$. The least and greatest slopes differ from $`(sa)^{-1}\ln(p/2^n)`$ by $`O_P(1)`$. The same Gaussian ball count therefore gives $`O_P(1)^a\max(1,2^n/p)`$ words in a fiber and proves (4)'s first bound.

For coverage, the binary tile $`T_0=\{\sum_{i\ge1}\beta^{-i}e_i:e_i\in\{0,1\}\}`$ in the Minkowski space tiles by $`O`$. Indeed $`\{0,1\}`$ is a complete digit set modulo $`\beta O`$ and its differences generate $`O`$ under multiplication by $`\beta`$. The expanding companion is irreducible, so the primitive standard digit set gives a lattice tile by the full order. The compact tile has interior by Baire's theorem. Choose an interior Euclidean ball $`B`$ and a point $`t_0\in T_0`$ outside every other integer translate, which exists by almost-everywhere uniqueness. Every lattice point $`v\in O`$ with $`v+t_0\in\beta^m B`$ is a native $`m`$-digit word: the identity $`\beta^mT_0=S_m(\beta)+T_0`$ supplies a translate containing $`v+t_0`$, and that translate must be $`v+T_0`$. [Lagarias and Wang, *Integral Self-Affine Tiles II*, Corollary 6.2](https://www.math.hkust.edu.hk/~yangwang/Reprints/jfaa97.pdf)

In the weighted lane $`j`$, the image of $`\beta^{m_j}B-t_0`$ contains a translated coordinate cube with half-side bounded below in terms of $`P`$, since $`0\le m_j+(j-n)/a<1`$ and any rotations preserve the original ball. The product of these cubes fits in the allowed lane regions. By dual stability its lattice covering radius in sup norm is at most $`C_P(p/2^n)^{1/(sa)}\sqrt{\ln(2sa)}`$. This proves the coverage assertion in (4). Both parts of (4) apply in every finite quotient of $`\mathbb Z[T]/P(T^a)`$ by an ideal, replacing $`p`$ by its additive index: the proof uses precisely that index and invariance under $`T`$. In particular they hold simultaneously for any list of distinct marked root ideals, by the Chinese remainder theorem.
