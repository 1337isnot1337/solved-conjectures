# How many initial Newton sums can hide a Salem pair?

Suppose a degree-$`n`$ monic reciprocal polynomial has roots $`e^{\pm h}`$, $`h>0`$, with all the other roots on the unit circle. If its first $`k`$ power sums vanish, then
```math
              n\ge k+1+\frac{\sinh((k+1)h)}{\sinh h}.                 \tag{1}
```
Fix an odd prime $`q`$. For all sufficiently large powers of two $`n`$ and all $`8/\sqrt n\le h\le1`$ there is a monic reciprocal polynomial $`S_n\in\mathbb Z[1/q][X]`$, irreducible over $`\mathbb Q`$, with the following properties.

* The positive real exterior root and its inverse are the only roots off the unit circle. Its logarithm $`h_n`$ can be chosen with $`|h_n-h|<1/n`$. At least one coefficient has negative $`q`$-adic valuation.
* Its first $`k=\lfloor(\log(nh)-C)/h\rfloor`$ power sums vanish exactly and the next is nonzero, for an absolute constant $`C`$. Equivalently the next $`k`$ coefficients after the leading term and their reciprocal partners vanish. Every positive power preserves the root field degree.
* For every positive integer $`j`$, the radial tree with endpoints $`\alpha_i^{2j},\alpha_i^{4j}`$ has logarithmic capacity strictly greater than one, where the $`\alpha_i`$ run over its roots.

Inequality (1) gives $`(k+1)h\le\log(1+4nh)`$ for $`h\le1`$, so the length of the zero run is attained to additive $`O(1/h)`$ uniformly. At $`h=8/\sqrt n`$ these examples have a zero run of order $`\sqrt n\log n`$. The capacity test itself requires $`h_n\gg n^{-1/2}`$. In the tree for $`j=1`$ the only exterior ray is the positive ray of length $`e^{4h_n}`$, and the arbitrary-angle estimate gives $`4h_n\ge2/(\sqrt{2n}+1)`$. Thus the scale in $`n`$ for the smallest permitted exterior logarithm is sharp under all the stated tests. The ordinary Mahler measure of the primitive integer polynomial also includes its leading coefficient. [Capacity bound for arbitrary angles](the-exact-finite-degree-hedgehog-extremum.md).

## The positive Gram constraint

For $`0\le a,b\le k`$ form the Gram matrix of $`z^a`$ on the compact roots using counting measure. The vanishing sums and reciprocity give exactly
```math
   nI-uv^{\mathsf T}-vu^{\mathsf T},\qquad
   u_a=e^{ah},\quad v_a=e^{-ah}.
```
It is positive semidefinite. The largest eigenvalue of the subtracted operator is $`\langle u,v\rangle+\|u\|\|v\|`$. The geometric sums give $`\langle u,v\rangle=k+1`$ and $`\|u\|\|v\|=\sinh((k+1)h)/\sinh h`$, proving (1).

## A polynomial with the prescribed coefficients and simple compact roots

By Bertrand's postulate choose an odd prime $`n/8<s<n/4`$. Reserve the $`s-1`$ nonidentity $`s`$th roots of unity, and put $`N=n-s-1`$ and $`\lambda=e^h`$. Fix $`k=\lfloor(\log(nh)-C)/h\rfloor`$, where $`C`$ will be chosen below. Uniformly in the stated range $`k=O(\sqrt n\log n)`$, so $`1\le k<s`$ for sufficiently large $`n`$. The polynomial $`C_s(z)=1+z+\cdots+z^{s-1}`$ of the reserved roots agrees with $`(1-z)^{-1}`$ through degree $`k`$. Use the series
```math
 F(z)=\exp\!\left(\sum_{j=1}^{k}
              \frac{e^{jh}+e^{-jh}-1}{j}z^j\right)
 \equiv \frac{1-z}{(1-\lambda z)(1-\lambda^{-1}z)}
                 \pmod {z^{k+1}} .
```
Write $`B=\sum_{j=1}^k(e^{jh}+e^{-jh}-1)/j`$. For $`0<h\le1`$ one has
```math
 B\ll 1+\log(k+1)+\frac{e^{kh}}{1+kh}.
```
Indeed $`\sum_{j=1}^k(e^{jh}-1)/j=\int_0^h\sum_{j=1}^k e^{ju}\,du\le e\int_0^{kh}(e^x-1)\,dx/x`$. For $`kh\ge2`$, splitting the latter integral at $`kh/2`$ gives $`O(e^{kh}/(kh))`$. The complementary range is bounded. The other terms are bounded by the harmonic sum.

On the circle of radius $`R=1+1/k`$ the modulus of the exponent in $`F`$ is at most $`eB`$. Put $`r=1+1/(2k)`$. The Taylor tail after degree $`m`$ on $`|z|\le r`$ has modulus at most $`e^{eB}(r/R)^{m+1}/(1-r/R)`$. Since $`1-r/R=1/(2k+2)`$, taking $`m`$ a sufficiently large absolute multiple of $`k(B+\log(k+1)+1)`$ makes this bound at most $`e^{-eB}/4`$. The Taylor polynomial $`A`$ then has $`|A/F-1|\le1/4`$ there. The principal logarithm of $`A/F`$ has bounded modulus, so Cauchy's estimate bounds its derivative on the unit circle by $`O(k)`$. The logarithmic derivative of $`F`$ there is at most $`\sum_{j=1}^k e^{jh}\ll e^{kh}/h`$. Consequently
```math
       m\ll k\log(k+1)+e^{kh}/h,\qquad
       \max_{|z|=1}|A'(z)/A(z)|\ll k+e^{kh}/h .
```
The constants are absolute. Here $`k\log(k+1)=o(n)`$ uniformly, and $`e^{kh}/h\le e^{-C}n`$. Choosing a fixed sufficiently large $`C`$ gives $`N>2m+k`$ and $`N>4\max_{|z|=1}|A'/A|`$, both with slack.

The degree-$`N`$ reciprocal polynomial $`Q_N(z)=A(z)+z^N A(1/z)`$ is monic with constant one. On the circle its roots occur when $`N\theta-2\arg A(e^{i\theta})`$ is an odd multiple of $`\pi`$. The phase derivative is at least $`N/2`$ and the phase increase on a full turn is $`2\pi N`$. Thus all these roots are distinct and compact with maximum angular gap $`4\pi/N`$. Neither real endpoint occurs since $`N`$ is even. We may first add an arbitrarily small real multiple of $`z^{k+1}`$ to $`A`$, preserving the Taylor agreement, the absence of zeros on the disk and the strict derivative bound. At any reserved root $`\zeta`$ the resulting change of $`Q_N`$ is a multiple of $`\zeta^{k+1}(1+\zeta^{N-2k-2})\ne0`$ because $`s`$ is odd. A generic sufficiently small choice therefore avoids collisions with every reserved root.

The model $`S=(z-\lambda)(z-\lambda^{-1})C_s(z)Q_N(z)`$ has zero coefficients in positions one through $`k`$ after its constant term by the Taylor agreements and degree separation. Reciprocity gives the leading positions as well. Newton's identities give the vanishing power sums.

## Rational irreducibility, integrality away from one prime and the capacity tests

Write $`n=2d`$ and $`S(X)=X^d p(X+X^{-1})`$ with $`p`$ real monic. In the basis $`D_i(X+X^{-1})=X^i+X^{-i}`$ for $`i\ge1`$, together with one, $`p`$ has leading term $`D_d`$ and all terms after it have degree at most $`d-k-1`$. Since $`d`$ is a power of two, $`D_d(Y)\equiv Y^d\bmod 2`$ by the doubling identity $`D_{2a}=D_a^2-2`$. Fix in the monomial basis the coefficients in degrees above $`d-k-1`$. All fixed nonleading coefficients are therefore even integers. Approximate the remaining coefficients arbitrarily closely in $`\mathbb Z[1/q]`$ requiring even residues modulo two, and requiring constant term two modulo four. Also require that the constant coefficient have negative valuation at $`q`$. These sets are dense in $`\mathbb R`$, as is seen by using arbitrarily high powers of $`q`$ as denominators and fixing numerator classes modulo $`4q`$. The resulting monic polynomial is Eisenstein at two. Choose the free coefficient of degree $`d-k-1`$ so that the next reciprocal coefficient is nonzero. This excludes only one value, and the next Newton sum is then nonzero as well.

The original trace roots are simple, with one above two and the others strictly inside $`(-2,2)`$. These conditions are open among real monic trace polynomials. Choose the approximation close enough to preserve them, to make $`|h_n-h|<1/n`$, and to keep the compact angular gaps at most $`5\pi/N`$. The lift remains irreducible because its reciprocal quadratic over the trace field has negative discriminant at a compact real place. If the lift had all integral coefficients, its expansion in the monic reciprocal trace basis would give an integral trace polynomial, contradicting its constant coefficient. Every positive power of the exterior root generates the same field, because conjugate fibers under powering have equal size and the fiber above its positive exterior power is a singleton.

It remains to preserve the geometric tests when $`h`$ varies with $`n`$. At the unperturbed configuration each $`1\le j\le\lceil(\log4)/h\rceil+1`$ has $`s\nmid 2j`$ for all sufficiently large $`n`$, uniformly, since $`s>n/8`$ and $`1/h\le\sqrt n/8`$. The squared powers at exponent $`2j`$ of the reserved compact roots therefore fill all the nonidentity $`s`$th-root directions. Use as reference this regular star, with unit rays except for its positive ray of length $`e^{2h}`$. The single-extension formula bounds its log capacity from below by
```math
       -\frac{\log4}{s}
       +2\log\cosh\!\left(\frac{\mathop{\mathrm{arcosh}}(e^{sh})}{s}\right)
       \ \ge\ -\frac{\log4}{s}+2\log\cosh h>0 .
```
Indeed $`2\log\cosh h\ge 2h^2/3`$ on $`[0,1]`$ by concavity of hyperbolic tangent and $`\tanh1>2/3`$. Our bounds on $`s`$ and $`h`$ make the right side strictly positive. After sufficiently close rational approximation every positive exterior ray still contains this reference ray. The selected compact directions for each $`j`$ can be made arbitrarily close to their reference directions. For fixed $`n,h`$ there are only finitely many such $`j`$.

For each list of selected directions the ordered piecewise linear map on angles from the reference array, fixing the positive ray, has all slopes arbitrarily close to one. Its radial extension then satisfies $`|F(z)-F(w)|\ge(1-\varepsilon)|z-w|`$ for arbitrarily small $`\varepsilon`$ by the cosine rule and concavity of sine on $`[0,\pi/2]`$. The transfinite-diameter definition gives the same lower factor for capacity. Take the approximation close enough for all the finitely many powered trees still to have capacity greater than one. For $`j>\lceil(\log4)/h\rceil+1`$ the segment to $`e^{4jh_n}`$ alone has length greater than four, as $`h_n>h/2`$. This proves all the tests simultaneously. [Exact regular-star capacity and its disk limit](the-exact-finite-degree-hedgehog-extremum.md).

## A degree-sixteen example

Take $`p(Y)=D_8(Y)-(32/81)(Y^2+Y-1)^2`$ and $`S(X)=X^8 p(X+X^{-1})`$. Sturm counts give seven compact trace roots, including one in $`[-1,1]`$, and one trace above two. The Eisenstein condition at two holds. The first three Newton sums are zero and the fourth is nonzero. The least common denominator of the coefficients is $`81`$.

The exterior root $`\lambda`$ exceeds $`1361/1000`$ by the sign of $`S`$ there. Thus $`R=\lambda^4>24/7`$. For a compact root $`\zeta`$ above the indicated trace $`t\in[-1,1]`$, one has $`\mathop{\mathrm{Re}}\zeta^2=t^2/2-1\le-1/2`$. The tree for the first power has two points at squared distance at least $`R^2+R+1>16`$. A connected compact set has capacity at least a quarter of its diameter: orthogonal projection to a diameter contracts distances, and the projected set contains the entire interval between its extreme points. For every later power the real segment alone has length at least $`R^2>4`$. This verifies every capacity test in the example. [Exact checks](verify_radial_extremum_and_initial_salem_traces.gp).

## A finite test at the remaining prime

For any monic reciprocal $`S\in\mathbb Z[1/q][X]`$ of degree $`2d`$ and power sums $`s_m`$, the following conditions are equivalent:
```math
 S\in\mathbb Z[X]
 \quad\Longleftrightarrow\quad
 s_m-\mathbf1_{q\mid m}s_{m/q}
        \in q^{v_q(m)}\mathbb Z_q\qquad(1\le m\le d).
```
Omit the second summand when $`q\nmid m`$. Thus only the first half of the coefficients or the equivalent trace congruences need to be recovered. The construction passes this test through its entire initial zero block.

For a proof, recursively write the reversed polynomial at zero, through degree $`d`$, as $`\prod_{j=1}^d(1-a_j z^j)`$. The construction is triangular with unit diagonal up to sign, so its coefficients through $`d`$ are $`q`$-integral exactly when the $`a_j`$ are. The negative logarithmic derivative multiplied by $`z`$ gives $`s_m=\sum_{j\mid m}j a_j^{m/j}`$. Suppose all $`a_j`$ with $`j<m`$ are $`q`$-integral. For $`r=v_q(m)>0`$, every proper-divisor term in $`s_m-s_{m/q}`$ is divisible by $`q^r`$ after pairing common divisors. This uses $`u^{q^k}\equiv u^{q^{k-1}}\bmod q^k`$ for $`u\in\mathbb Z_q`$, first by Fermat modulo $`q`$ and then by binomial expansion. Divisors of $`m`$ absent from $`m/q`$ already contain $`q^r`$. For $`r=0`$ all proper-divisor terms in $`s_m`$ are integral. In both cases the remaining term $`m a_m`$ gives the asserted test by induction. Reciprocity determines the other coefficients and all are already integral away from $`q`$.

For ordinary integral power sums without the congruences, the exact cutoff at a prescribed prime is $`\max_{r\le d}r(1+v_q(r))`$. Irreducible examples with one exterior pair attain the cutoff. In every fixed degree $`2d\ge4`$ the first $`d-1`$ sums can even agree with a product of cyclotomic factors while the exterior root approaches one. [Power traces and the denominator prime](detecting-a-denominator-in-reciprocal-power-traces.md).
