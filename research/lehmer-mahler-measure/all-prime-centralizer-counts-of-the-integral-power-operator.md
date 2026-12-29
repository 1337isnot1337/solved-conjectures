# All-prime centralizer counts of the integral power operator

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ with logarithmic Mahler measure $`h`$. Write $`A`$ for its integral multiplication matrix on $`O_K`$, $`K=\mathbb Q(\alpha)`$. For $`k\ge1`$ put $`\beta=\alpha^k`$, $`F=\mathbb Q(\beta)`$, $`b=[F:\mathbb Q]`$ and $`e=d/b`$. At a rational prime $`p`$ and depth $`a\ge1`$, count **all** matrices commuting with the power, including singular matrices, and write

```math
 C_{p,a}(k)=p^{-a b e^2}\#\{X\in M_d(\mathbb Z/p^a\mathbb Z):
                                      A^k X=X A^k\}.
```

These integers increase by divisibility to a finite limit at each prime. Their product is exact:

```math
 \prod_p C_{p,\infty}(k)=[O_F:\mathbb Z[\beta]]^{2e^2}.              \tag{1}
```

Only primes dividing the indicated index contribute. In particular, for *any* choice of positive depths $`a_p`$ one has

```math
 \frac1{d^2}\sum_p\log C_{p,a_p}(k)
 \le \frac{\log b}{b}-\frac{\log|\mathop{\mathrm{disc}}F|}{b^2}
              +2(1-1/b)\frac{kh}{d}.                                 \tag{2}
```

Along any sequence with $`h\to0`$ the left side tends to zero uniformly for $`1\le k\le U`$ with $`Uh/d\to0`$. Indeed $`b`$ tends uniformly to infinity, even when some powers drop degree: the relative norm $`N_{K/F}(\alpha)`$ is nontorsion since its $`k`$-th power is $`\beta^e`$. It has degree at most $`b`$ and logarithmic measure at most $`h`$ by grouping conjugates. Bounded degree and bounded Mahler measure allow only finitely many monic minimal polynomials. Thus (2) controls the excess at every prime and to arbitrarily high precision together.

## Computing the torsion of the commutator

First let $`e=1`$. Put $`V=\mathop{\mathrm{End}}_{\mathbb Z}(O_F)`$ and $`D(X)=\beta X-X\beta`$, where $`\beta`$ acts by multiplication. The integral trace pairing $`(X,Y)=\mathop{\mathrm{tr}}(XY)`$ on $`V`$ is unimodular by the matrix-unit basis. Its restriction to $`B=\ker D`$ is the field trace pairing on $`O_F`$. In fact a rational map commuting with the primitive generator is multiplication by its value at one, and it preserves $`O_F`$ exactly when that value is integral. The kernel is primitive. If $`L=B^\perp\cap V`$, then $`[V:B+L]=|\mathop{\mathrm{disc}}F|`$. Indeed restriction of the pairing gives a surjection $`V\to B^*`$, since every integral linear functional on the primitive sublattice $`B`$ extends to $`V`$. Its kernel is $`L`$, and the determinant on $`B`$ computes the index of the image of $`B`$ in $`B^*`$.

The map $`D`$ is skew-adjoint for this pairing. Its rational image is $`L_{\mathbb Q}`$, and its determinant there has absolute value $`|\mathop{\mathrm{disc}} P_\beta|`$, where $`P_\beta`$ is the minimal polynomial. After diagonalizing multiplication, the nonzero eigenvalues are precisely the ordered differences of distinct conjugates. Moreover $`D(V)/D(L)\simeq V/(B+L)`$. The torsion in $`V/D(V)`$ is $`L/D(V)`$ since $`L`$ is primitive. Consequently its order is

```math
          \frac{|\mathop{\mathrm{disc}}P_\beta|}
               {|\mathop{\mathrm{disc}}F|}=[O_F:\mathbb Z[\beta]]^2.
```

Over $`\mathbb Z_p`$, $`O_K\otimes\mathbb Z_p`$ is free of rank $`e`$ over $`O_F\otimes\mathbb Z_p`$. The latter is a product of discrete valuation rings, and on each factor the module is finite torsion-free of rank $`e`$. Thus the commutator with $`\beta`$ on the larger endomorphism lattice is the direct sum of $`e^2`$ copies of the commutator just computed. Each nonzero Smith invariant of valuation $`t`$ contributes $`p^{\min(a,t)}`$ to the kernel modulo $`p^a`$. The rational kernel accounts for the factor $`p^{a b e^2}`$. This proves (1). Hadamard's inequality for the conjugate Vandermonde matrix gives $`|\mathop{\mathrm{disc}}P_\beta|\le b^b M(\beta)^{2(b-1)}`$. Substitution of $`\log M(\beta)=bkh/d`$ gives (2).

At depth one, let $`n_{z,j}`$ be the number of Jordan blocks of height at least $`j`$ at eigenvalue $`z`$ for multiplication by $`\beta`$ on $`O_F/pO_F`$, after extending scalars to an algebraic closure. Then

```math
 \log_p C_{p,1}(k)= e^2\sum_{z,j}n_{z,j}(n_{z,j}-1).                  \tag{3}
```

A map between two Jordan blocks at the same eigenvalue has dimension equal to the smaller height, and blocks at different eigenvalues have no nonzero intertwiner. Summing over ordered pairs gives $`\sum n_{z,j}^2`$, and $`\sum n_{z,j}=b`$. In particular the first layer alone bounds the total over *all* residue eigenvalues of the number of ordered pairs of distinct eigenvectors in a chosen Jordan basis at the same eigenvalue. Formula (3) keeps the higher layers as well. [Related orbitwise determinant estimates](the-local-degree-on-small-residue-spectra.md).

## Interpreting the counts as a period

For every algebraic unit, conjugation $`T(X)=AXA^{-1}`$ induces an automorphism on the torus with lattice $`V=\mathop{\mathrm{End}}_{\mathbb Z}(O_K)`$. The number of connected components of its fixed set at time $`k`$ equals $`\prod_p C_{p,\infty}(k)`$. Indeed $`T^k-I`$ differs from the commutator by multiplication on the right by an integral unit. On a torus the nonzero Smith invariants of an integral endomorphism multiply to the number of components of its kernel.

Write $`\ell_i=\log|\alpha_i|`$ for the conjugate log radii. The resulting finite-ring counts recover exactly

```math
 \lim_{k\to\infty}\frac1k\sum_p\log C_{p,\infty}(k)
            =\sum_{i\lt j}|\ell_i-\ell_j|.                               \tag{4}
```

The eigenvalues of conjugation are the ratios $`\alpha_i/\alpha_j`$. The toral entropy formula and the growth theorem for connected components of periodic-point groups give (4). One can also read off its limsup directly from the discriminant in (1). Its numerator, including the exponent $`e^2`$, is the product of squared differences over unordered pairs whose powered values differ. Factor out the larger radius in each such difference. The omitted equal-power pairs would contribute $`(e-1)k\sum_i\ell_i=0`$ to the logarithm of this radial factor. The denominator involves only the finitely many subfields of $`K`$. The remaining factor for unequal radii tends to one in modulus. For the equal-radius pairs there is a common sequence of times on which their phase ratios return arbitrarily close to their values at time one, all different from one. The upper bound uses that each remaining factor has modulus at most two. The existence of the full limit follows equivalently from the subexponential lower bound for $`|1-\gamma^k|`$ at any algebraic unit-modulus nontorsion ratio. [Lind on the one-parameter theorem](https://doi.org/10.1017/S0143385700009573). [Dimitrov on growth of periodic components](https://arxiv.org/abs/1611.04664).

The sum in (4) lies between $`d h`$ and $`2(d-1)h`$ by the triangle inequality and averaging each $`\ell_i-\ell_j`$ over $`j`$. For a Salem number it is exactly $`2(d-1)\log\alpha`$, since only one inverse pair has nonzero log radius. Hence a degree-uniform positive lower bound for this all-prime growth rate divided by $`d`$ would give the full Mahler gap for nontorsion units. This requires a lower bound across varying fields; the exact count and the upper bound in (2) provide no such uniform growth estimate.

## Which primes can contribute new growth at prime times

Fix $`\alpha`$ of degree $`d`$. For all sufficiently large prime times $`q`$, $`\alpha^q`$ generates the same field and $`q`$ does not divide $`\mathop{\mathrm{disc}}P_\alpha`$. Indeed a degree drop at a prime time requires a quotient of distinct conjugates to have precisely that prime order. Set $`J_q=[\mathbb Z[\alpha]:\mathbb Z[\alpha^q]]`$. The positive square root of the discriminant ratio gives

```math
       J_q=\left|\prod_{i\lt j}
              \frac{\alpha_i^q-\alpha_j^q}{\alpha_i-\alpha_j}\right|.
```

Each factor inside the product is an algebraic integer. At a prime $`p\ne q`$, reduce in a splitting field. If two conjugates have the same residue $`z`$, their factor reduces to $`qz^{q-1}\ne0`$. For distinct residues its reduction is zero exactly when their ratio has order $`q`$. Hence $`p\mid J_q`$ precisely when such a pair exists. At $`p=q`$ all factors reduce to the $`(q-1)`$-st power of the residue difference, so $`q\nmid J_q`$ under the discriminant hypothesis.

Let $`B_d=\max(d,\lfloor d^2/4\rfloor)`$. A pair of distinct residue eigenvalues lies in a common field $`\mathbb F_{p^f}`$ with $`f\le B_d`$. In one Frobenius orbit take its length; in two different orbits take the least common multiple of their lengths, whose product is at most $`\lfloor d^2/4\rfloor`$. A ratio of order $`q`$ forces $`p^{B_d}\ge p^f\ge q+1`$. Consequently, at every prime $`p<(q+1)^{1/B_d}`$ the two orders $`\mathbb Z_p[A^q]`$ and $`\mathbb Z_p[A]`$ coincide. The centralizers at time $`q`$ and at time one are therefore identical at **every depth** $`p^a`$. The entire increase over time one is $`2\log J_q`$ and comes from primes beyond that threshold. In (4) restricted to prime times one may therefore drop every prime below the growing threshold without changing the limit. This is a fixed-field statement, since the exponent depends on $`d`$.

[Smith invariants, varying depths and degree drops in integral bases](verify_power_centralizers.gp).
