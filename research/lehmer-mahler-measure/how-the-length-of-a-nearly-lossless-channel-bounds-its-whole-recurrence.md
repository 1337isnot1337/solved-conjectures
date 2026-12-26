# How the length of a nearly lossless channel bounds its whole recurrence

For a prime $`p`$, consider the frequencies $`h\in\mathbb F_p`$ at which the binary affine walk with multiplier $`x`$ has transmission $`\prod_{i=0}^{m-1}\cos^2(\pi hx^i/p)\ge e^{-\pi^2/1024}`$. Write $`N`$ for their number, including zero, $`Q=\ln p`$ and $`A=\ln(p/N)`$. Assume $`m\ge\lceil\log_2 p\rceil`$, $`\mathrm{ord}_p(x)>\sqrt p`$ and $`p`$ sufficiently large. The common recurrence of the short integer tapes has a degree cost that increases with the length observed. If $`N\ge2`$ and $`A\le m/32`$, its monic characteristic polynomial $`D`$, of degree $`w`$ and logarithmic Mahler measure $`H_D`$, satisfies

```math
        (m+1)H_D+\frac{w}{2}\ln(m/A)+\frac w4\le A.                  \tag{1}
```

Here $`D`$ accounts for the full shift-invariant space, counting every irreducible factor with its multiplicity. There is a nontorsion irreducible factor $`P`$ satisfying $`P(x)=0\bmod p`$. In particular all original width-$`m`$ binary collisions agree exactly with those at a root of $`P`$ whenever

```math
                 2A\ln m\le Q\ln(m/A).                              \tag{2}
```

The proof also bounds the dimension left over after applying $`P`$ to the entire space. This distinguishes a simple marked factor from some possible repeated factors at growing degrees.

## Averaging the positions of a determinant

We recall the lattice and determinant from the [fixed-level channel count](counting-nearly-lossless-affine-channels-at-a-fixed-transmission-level.md). Set $`R=1/32`$. Every counted tape $`([hx^j]_p)_{0\le j\lt m}`$ of centered integer representatives has Euclidean norm at most $`pR`$. Use all tapes in this ball. The first deficient width of their consecutive windows is $`\ell+1`$. Trimming a nonzero common row relation gives a common interval of length $`m'=m-\ell+s`$ carrying an invertible rational recurrence of order $`s\le\ell`$. Its solution lattice on that interval consists of integral tapes reducing to the modular geometric line. Take independent lattice vectors attaining the successive minima $`\lambda_i\le2`$ relative to the radius $`pR`$ ball, $`1\le i\le k`$. Their bilateral extensions generate a shift-invariant rational space $`W`$ of dimension $`k\le w\le s`$. It contains the extensions of all counted central tapes. The site evaluations and their shifts span its dual, so the shift on $`W`$ has a single invariant factor $`D`$. The linked proof gives $`N\le\prod_{i\le k}4/\lambda_i`$, $`M(D)<2`$, and

```math
             (m+1)H_D+\ell(\ln4-2H_D)\le A.                         \tag{3}
```

In particular $`D`$ is a monic unit polynomial with a nontorsion marked factor. Any choice of common relation and successive-minimum basis as above can be used.

Take a basis of $`W`$ starting with the $`k`$ chosen tapes and completing it with shifts by at most $`w-1`$ of those tapes. Write $`L=m'-\ell-w+1\ge m-2\ell+1`$. For integers $`1\le B\le L`$, put $`L'=L-B+1`$. At each offset $`0\le b\lt B`$ form two matrices $`U_b,V_b`$ from the $`\ell`$-windows of the basis at times $`b`$ and $`b+L'`$. All entries remain in the observed interval. For each $`b`$ the columns of $`U_b`$ span the same copy of $`W`$ in $`\mathbb Q^\ell`$ because the shift is invertible. One fixed collection $`C`$ of original $`\ell`$-windows of norm at most $`pR`$ completes that subspace to a basis.

For column $`i`$ use the scale $`a_i=\lambda_i`$ for $`i\le k`$ and $`a_i=2`$ otherwise. A coordinate of the underlying tape enters at most $`\ell`$ windows at either end. Consequently

```math
 \sum_{b=0}^{B-1}\sum_{i=1}^{w}
   \frac{(\|U_{b,i}\|_2+\|V_{b,i}\|_2)^2}{(pRa_i)^2}\le4w\ell .
```

Choose one offset with inner sum at most $`4w\ell/B`$. By the arithmetic-geometric mean inequality the product of the moving column norms of $`[YU_b-V_b\mid C]`$ at every $`|Y|=1`$ is at most $`(2pR)^w(\ell/B)^{w/2}\prod_i a_i`$. Its determinant is divisible coefficientwise by $`p^{\ell-1}`$, since all integer columns reduce to one line. The quotient is a nonzero integer multiple of the monic characteristic polynomial of the $`L'`$th power of the shift on $`W`$. Its Mahler measure is at least $`e^{L'H_D}`$. Multiplying Hadamard's bound by $`N\le\prod_{i\le k}4/\lambda_i`$ yields

```math
 N e^{L'H_D}\le p(8R)^k(4R)^{w-k}R^{\ell-w}
                 (\ell/B)^{w/2}\le p\,4^{-\ell}(\ell/B)^{w/2}.
```

It follows that $`A\ge(m+1)H_D+\ell(\ln4-2H_D)+(w/2)\ln(B/\ell)-(B-1)H_D`$. If $`A\le m/32`$, (3) gives $`H_D\le1/32`$ and $`w\le\ell\le A/(\ln4-1/16)<A`$. Thus $`B=\lfloor wm/(4A)\rfloor`$ lies between $`wm/(5A)`$ and $`m/4`$, and $`B\le L`$. Also $`(B-1)H_D\le w/4`$. For $`t=\ell/w\ge1`$ the function $`t(\ln4-1/16)-(\ln t)/2`$ increases, and $`\ln4-1/16-(\ln5)/2-1/4>1/4`$. Substitution gives (1).

For a nonzero integral polynomial $`G`$ with $`\deg G\lt m`$, a nonvanishing resultant satisfies $`\ln|\mathrm{Res}(P,G)|\le w\ln\|G\|_1+(m-1)H_D`$ by the product over conjugates. Under $`2A\ln\|G\|_1\le Q\ln(m/A)`$, (1) bounds the right side strictly below $`Q`$. Indeed $`A<Q`$ when $`N\ge2`$, and multiplying (1) by $`Q/A`$ pays both terms with strict slack. Thus $`G(x)=0\bmod p`$ exactly when $`P\mid G`$ over the integers. Taking differences of binary words proves (2), including the ends discarded when constructing the central recurrence.

## How much of the recurrence can remain after one marked factor?

Take any monic irreducible unit polynomial $`P`$ of degree $`d`$ satisfying $`P(x)=0\bmod p`$, including a mark obtained independently of $`D`$. Put $`D_1=D/\gcd(D,P)`$, $`a=\deg D_1`$, $`u=a+d`$, $`H_P=\ln M(P)`$ and $`\Delta_P=d\ln d-\ln|\mathrm{disc}(P)|`$. For $`a\ge1`$ and each integer $`1\le B\le m'-d-2a+1`$, put $`L_1=m'-d-2a+2-B`$. Then

```math
 L_1\ln M(D_1)+\frac a2\ln(B/u)
 \le a\ln(4R)+\frac12\ln\binom{u}{d}
       +\frac{\Delta_P}{2}+(u-1)H_P.                               \tag{4}
```

Let $`S`$ be the shift and write $`y_i=v_i/p`$ for the short generators, so $`\|y_i\|_2\le2R`$ on the central interval. The sequences $`P(S)y_i`$ are integral on their observed windows since $`P(x)=0\bmod p`$. The image $`P(S)W`$ is cyclic with characteristic polynomial $`D_1`$, as is seen by multiplying by $`P`$ on $`\mathbb Q[T]/(D)`$. Its dimension is $`a`$. From the first $`a`$ shifts of its generators $`P(S)y_i`$ choose $`a`$ vectors forming a basis. Their first $`a`$ evaluations remain independent at every common time shift since their recurrence is invertible.

Form the $`a`$-square matrix of mixed carry windows at times $`b,b+L_1`$ with pencil variable $`Y`$ as above. It factors as $`T_P^{\mathsf t}H_b(Y)`$. Here $`T_P`$ is the $`u`$-by-$`a`$ coefficient matrix of multiplication by $`P`$ on polynomials of degree below $`a`$. The columns of $`H_b`$ are the corresponding mixed windows of length $`u`$ of the original $`y_i`$. Taking $`0\le b\lt B`$ leaves every entry in the observed interval, including the basis shifts of up to $`a-1`$. Summing squared column triangle bounds over $`b`$ once again gives one offset satisfying $`\|H_b(Y)\|_{\mathrm F}\le4R\sqrt{au/B}`$ simultaneously for $`|Y|=1`$. The product of its $`a`$ singular values is at most $`(4R\sqrt{u/B})^a`$.

To bound the other factor, form the $`d`$-by-$`u`$ Vandermonde evaluation matrix at the roots of $`P`$, on powers zero through $`u-1`$. Its kernel is the image of $`T_P`$. Complementary maximal minors of these two matrices are proportional up to sign by expansion in exterior powers. The minor on the first $`d`$ powers is the ordinary Vandermonde determinant, and the complementary bottom minor of $`T_P`$ has determinant one by monicity. Each evaluation minor is at most $`d^{d/2}M(P)^{u-1}`$ by Hadamard on its rows. Therefore the volume of the columns of $`T_P`$ is at most $`\binom{u}{d}^{1/2}d^{d/2}M(P)^{u-1}/\sqrt{|\mathrm{disc}(P)|}`$ by Cauchy–Binet. The mixed carry determinant has integral coefficients and is its nonzero integral leading coefficient times the monic characteristic polynomial of $`S^{L_1}`$ on the image. Its measure is at least $`M(D_1)^{L_1}`$. The two volume bounds give (4).

For a marked factor $`P\mid D`$ we have $`u=w`$. On any sequence with $`A=o(Q)`$ and $`\Delta_P=O(d)`$, (1) gives $`w=o(m)`$. Taking $`B=\lfloor m'/2\rfloor`$ in (4) and using $`\binom wd\le 2^w`$ gives

```math
  w-d=O\!\left(\frac{w}{\ln(m/w)}\right),
  \qquad \ln M(D/P)=O(w/m).                                          \tag{5}
```

In particular $`P`$ occurs exactly once for all sufficiently large primes on such a sequence. Every other factor together occupies $`o(w)`$ dimensions, counting multiplicities. At most one marked factor can itself satisfy this discriminant bound. Equation (5) allows a lower-degree residual factor. The constants depend only on the bound for $`\Delta_P/d`$.

For each **fixed** marked unit $`P`$ with $`M(P)<2`$, even $`N\ge2`$ suffices to give $`D=P`$ once $`m`$ is large enough, uniformly in the reducing prime. In fact let $`\Delta_+=\max(0,\Delta_P)`$ and assume $`d\le m/32`$. The first deficient width satisfies $`\ell\le\lceil Q/\ln32\rceil\le m/5+1`$ by the modular determinant bound in the linked construction. For all sufficiently large $`m`$ we may therefore use $`B=\lfloor m/3\rfloor\ge u`$ in (4), since $`a\le w\le\ell`$ and $`m'\ge m-\ell+a`$. If $`a\ge1`$, the left side is nonnegative. The bounds $`\binom ud\le 2^u`$ and $`H_P\le\ln2`$ then yield $`a\le d+\Delta_+/(3\ln2)`$. Returning to (4) with $`\binom ua\le(eu/a)^a`$ gives $`B\le(e/16)(u^2/a)\exp((\Delta_++2dH_P)/a)`$. In particular $`D=P`$ whenever

```math
             \lfloor m/3\rfloor>(2d+\Delta_+)^2
                          \exp(\Delta_++2dH_P).                         \tag{6}
```

Indeed (6) forces $`a=0`$ and hence $`D\mid P`$, while $`w\ge1`$ and $`P`$ is irreducible. Thus every counted central tape obeys this same recurrence. This conclusion also applies to every admissible choice of the common relation and short basis.
