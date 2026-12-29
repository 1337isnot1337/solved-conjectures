# When the canonical prime plateau is the marked minimal polynomial

Let $`p`$ be a sufficiently large prime and $`x\in\mathbb F_p^\times`$ have order greater than $`\sqrt p`$. Write $`E_J(x)`$ for minus the logarithm of the collision probability of the fair binary sum on the power sites $`J`$. For a monic integer polynomial $`P`$, define $`E_J(P)`$ by observing the same input modulo $`P`$ over the integers. A subscript $`m`$ denotes the first $`m`$ sites. Put $`N=\lceil\log_2 p\rceil`$, $`E=E_N(x)`$ and $`h=E/N`$. Assume $`h`$ is sufficiently small.

At its selected width $`t`$, the full plateau has rational minimizing span

```math
 V=T^aD\,\mathbb Q[T]_{\lt b},\qquad b=t-c_t,\qquad N\le b\le t\le N+CE .
```

Here $`D`$ is the trimmed monic relation with unit constant term, $`c_t`$ is the codimension and $`a+\deg D\le c_t`$. Write $`\Pi`$ for orthogonal projection off its real span. Every rank-$`j`$ sublattice of the projected lattice of integral modular returns has determinant strictly greater than $`e^{vj}`$ for $`j>0`$, where $`v=(\ln 2)(\ln p)/(8E)`$. In particular $`1/v=[8/(\ln 2)^2+o(1)]h`$ as $`p\to\infty`$. The search starts at $`N+\lceil C_0 E\rceil`$, so $`b\ge N`$. Saturation puts the generator in the return lattice and gives $`D(x)=0`$. For each monic irreducible factor $`P\mid D`$ marked by $`P(x)=0`$ and every mask $`J`$ on the first $`N`$ sites,

```math
 E_J(x)\le E_J(P)\le E_J(D)\le E_J(x)+C\min(|J|,\deg D)\epsilon(h),
 \qquad \epsilon(h)=\exp[-c\exp(c'/h)].                              \tag{1}
```

The middle inequality follows from divisibility. The first follows by reduction and holds for any monic native unit polynomial $`P`$ with $`P(x)=0`$. [The minimizing lattice and its strict projected determinant bounds](what-many-simultaneous-power-relations-cost-in-one-binary-word.md#bounding-codimension-from-the-word-itself). [The plateau choice and full-mask comparison](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial).

Take any monic irreducible unit polynomial $`P`$ of degree $`d`$ and logarithmic Mahler measure $`H`$ with $`P(x)=0`$, even before knowing whether it divides $`D`$. Put $`D_0=|\mathrm{disc}(P)|^{1/d}`$, $`g=\ln(d/D_0)`$ and $`d_D=\deg D`$. For all $`H`$ below a sufficiently small absolute constant,

```math
 d_D\le C d(1+g^+),\qquad g^+=\max(g,0).                            \tag{2}
```

Indeed $`d_D\le N`$, and the first $`d_D`$ sites are independent in $`\mathbb Z[T]/D`$. Hence $`d_D[\ln 2-C\epsilon(h)]\le E_{d_D}(x)\le E_{d_D}(P)`$. For $`d_D\ge d`$ apply the native upper bound $`E_m(P)\le mH+(d/2)\ln(m/D_0)+Cd`$. Absorption gives $`d_D/d\le C[1+g^++\ln(d_D/d)]`$, proving (2). For $`d_D\lt d`$ the bound already holds. [Finite discriminant entropy bound](how-soon-even-and-odd-binary-powers-have-a-crossing-collision.md).

## All shifts inside the principal span

Work on the $`B=b+d_D`$ consecutive sites starting at $`a`$. They contain the whole span $`V`$. Undoing the shift identifies it, over the reals, with all $`D`$-multiples of degree below $`B`$. For any nonzero $`W\in\mathbb Z[T]`$ of degree $`u\lt B`$ with $`W(x)=0`$, set $`k=\min(B-u,d_D-\deg\gcd(W,D))`$ using the monic rational gcd. If $`D`$ does not divide $`W`$ over $`\mathbb Q`$, then

```math
 (B-u)e^{2v}\lt k\|W\|_{\infty,\mathbb T}^2 .                         \tag{3}
```

All $`B-u`$ coefficient vectors of the shifts $`W,TW,\ldots,T^{B-u-1}W`$, after padding, are integral modular returns. None belongs to $`V`$ because $`D`$ has unit constant term. Their projected norms therefore exceed $`e^v`$. The matrix of the projected columns has rank $`k`$ since its kernel consists of polynomials $`A`$ of degree below $`B-u`$ divisible by $`D/\gcd(W,D)`$. By Parseval, the convolution matrix of $`W`$ has operator norm at most the circle supremum $`\|W\|_{\infty,\mathbb T}`$. Projection is a contraction. Its projected Hilbert–Schmidt norm squared is thus at most $`k\|W\|_{\infty,\mathbb T}^2`$, giving (3) on summing the individual column bounds.

For monic integral $`G`$ let $`L_G(q)`$ be the lattice of all integral coefficient multiples of $`G`$ below degree $`q`$. Give the zero lattice determinant one. If $`W`$ above is monic, put $`G=\mathrm{lcm}(W,D)`$, also monic. At the same $`B`$ sites the kernel of $`\Pi`$ on $`L_W(B)`$ is $`L_G(B)`$, and rationality of $`V`$ makes its projected image a discrete rank-$`k`$ lattice. When $`k>0`$,

```math
 \frac{\det L_W(B)}{\det L_G(B)}\ge\det(\Pi L_W(B))>e^{vk}.           \tag{4}
```

First project orthogonally off the span of $`L_G(B)`$ within the span of $`L_W(B)`$. A basis of the primitive kernel extends to an integral basis of $`L_W(B)`$, so the volume divides exactly by $`\det L_G(B)`$. The remaining projection off $`V`$ can only contract this $`k`$-dimensional volume. The strict inequality follows from the cutoff defining $`V`$. In the marked case $`W=P\mid D`$ with $`d_D>d`$, one has $`G=D`$, $`k=d_D-d`$ and the first inequality is equality because $`V`$ lies in the span of $`L_P(B)`$.

## Stabilization at a fixed source

Equation (3) gives $`D=P`$ whenever $`B>d`$ and $`(B-d)e^{2v}\ge d_D\|P\|_{\infty,\mathbb T}^2`$. Indeed it forces the nonconstant monic $`D`$ to divide the irreducible $`P`$. When $`P`$ is already a factor of $`D`$, $`d_D-d`$ can replace $`d_D`$ in this test. Fix the minimal polynomial $`P`$ of a nontorsion algebraic unit with sufficiently small $`H`$ and consider reductions of order greater than $`\sqrt p`$ at increasingly large primes. They are in the slow regime since $`E_N(x)\le E_N(P)\le NH+O_P(\ln(2N))`$. The degree $`d_D`$ stays bounded by (2), $`B\ge N`$ tends to infinity, and $`d`$ and $`\|P\|_{\infty,\mathbb T}`$ are fixed. Thus the complete plateau equals $`P`$ at all sufficiently large such primes. The finite criterion admits the explicit estimate $`\|P\|_{\infty,\mathbb T}\le 2^d e^H`$.

Consequently a discriminant-deficit upper bound for every canonical plateau at arbitrarily large high-order reductions would also bound the discriminant deficits of the underlying fixed near-one units admitting such reductions. At moving sources (3) and (4) give finite tests in terms of width, convolution norm and lattice determinant.

## The full degree and Mahler measure at a moving source

Take a marked irreducible $`P\mid D`$ and put $`F=D/P`$, $`r=d_D-d`$, and $`L_0=\ln(1/h)`$. For $`r>0`$ the same minimizing span gives both bounds

```math
 \begin{aligned}
 (v-H-\tfrac12)r &\lt \tfrac d2 g +(d-1)H ,
 \\ (v-H)r+(B-d_D)\ln M(F) &\lt \tfrac d2[\ln(B/d)+g]+(d-1)H .
 \end{aligned}                                                        \tag{5}
```

The first line controls the complete remaining degree, including all torsion factors and multiplicities. The second charges degree and logarithmic Mahler measure together. Both hold nonstrictly for $`r=0`$.

For each integer $`q\ge d`$, let $`A_q`$ be the matrix of the first $`q`$ power remainders in the integral power basis modulo $`P`$. Its first $`d`$ columns form the identity. Write $`A_q=[I\ \ C]`$. Its kernel over the integers is the graph of $`-C`$ on the last $`q-d`$ coordinates, so $`\det(I+CC^{\mathsf T})=\det(I+C^{\mathsf T}C)`$ gives $`\det L_P(q)=\sqrt{\det(A_qA_q^{\mathsf T})}`$. In all $`d`$ complex embeddings the Vandermonde change of basis has squared absolute determinant $`|\mathrm{disc}(P)|`$. The squared row norm at a root $`z`$ is at most $`q\max(1,|z|)^{2(q-1)}`$, so Hadamard gives

```math
 \ln\det L_P(q)\le (q-1)H+\tfrac d2[\ln(q/d)+g].
```

For any monic integral $`G`$ of degree at most $`q`$, monic division gives a basis of $`L_G(q)`$ formed by its successive shifts. Each Gram–Schmidt length is the minimum of $`\|GQ\|_2`$ over monic real cofactors $`Q`$ of the corresponding degree. The coefficient norm equals the circle $`L^2`$ norm and dominates Mahler measure by Jensen. Since $`M(Q)\ge1`$, we obtain $`\ln\det L_G(q)\ge(q-\deg G)\ln M(G)`$ for all root multiplicities.

Apply (4) with $`W=P`$, $`G=D`$ and $`q=B`$. Subtraction of the last estimates using $`\ln M(D)=H+\ln M(F)`$ gives the second line of (5). For the first line take only $`q=d_D`$ consecutive sites at the beginning of the inner $`B`$-block. Their lattice $`L_P(d_D)`$ has rank $`r`$ and, after padding by $`T^a`$, consists of integral modular returns. Its rational span meets $`V`$ only at zero because its degrees before padding are strictly below $`d_D`$. Consequently $`e^{vr}\lt\det(\Pi L_P(d_D))\le\det L_P(d_D)`$ for $`r>0`$. Use $`q=d_D=d+r`$ in the native upper and apply $`\ln(1+r/d)\le r/d`$. When $`r=0`$ the same determinant bounds and $`\det L_P(d)=1`$ give the nonstrict estimates.

Let $`h\to0`$ and set $`g_* =g+2(1-1/d)H\ge0`$, using the native upper at $`q=d`$. Since $`H\le\ln M(D)=O(h)`$ and $`v=[1+o(1)](\ln2)^2/(8h)`$, (5) gives, uniformly for every marked factor,

```math
 d_D-d\le \left[\frac{4}{(\ln 2)^2}+o(1)\right] h d g_* .             \tag{6}
```

These marked factors are nontorsion. A marked cyclotomic order would be a multiple of $`\mathrm{ord}_p(x)>\sqrt p`$, forcing its degree to be at least $`\sqrt{\mathrm{ord}_p(x)/2}>d_D`$. Put $`L=\ln(N/d)`$. The bound obtained by merging congruent power relations for a nontorsion irreducible gives $`E_N(P)/d\ge L[\ln L-\ln\ln L-O(1)]/(4\ln 2)`$. On the original full mask $`E_N(P)\le E+C d_D\epsilon(h)`$. The plateau estimate $`d_D\ll E/L_0`$ makes the error $`o(E)`$ and gives $`L\ge L_0+\ln L_0-O(1)`$. Combining with (6) bounds the degree of the entire plateau. [Merged-power estimate and its application to the marked degree](merging-congruent-power-relations-on-one-original-binary-word.md).

```math
 d_D\le [4\ln 2+o(1)]\frac{E}{L_0\ln L_0}
       +\left[\frac{4}{(\ln 2)^2}+o(1)\right]h d g_* .                 \tag{7}
```

The errors are uniform over the marks and their marked factors as $`h\to0`$. The full degree inherits the leading upper term in (7) whenever $`h d g_*=o(E/(L_0\ln L_0))`$. Conversely, $`d_D\ge cE/L_0`$ for fixed $`c>0`$ forces $`g_*\gg_c (\ln L_0)/h`$ for every marked factor, by (6) and $`d=O(E/(L_0\ln L_0))`$. Even $`d_D\ge(4\ln 2+c)E/(L_0\ln L_0)`$ requires $`g_*\gg_c 1/h`$.

In particular, take a sequence with $`h\ln N\to0`$. Since the nonzero integer $`|\mathrm{disc}(P)|`$ is at least one and $`d\le N`$, we have $`g_*\le\ln N+2H`$. Equation (6) gives $`d_D/d=1+o(1)`$ uniformly in every marked $`P`$. The whole plateau therefore satisfies $`d_D\le[4\ln 2+o(1)]E/(L_0\ln L_0)`$ on such sequences. Excluding large discriminant deficits at all moving sources remains open.
