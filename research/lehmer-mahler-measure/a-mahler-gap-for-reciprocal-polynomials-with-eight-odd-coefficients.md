# A Mahler gap for reciprocal polynomials with at most eight odd coefficients

Let $`P`$ be the monic minimal polynomial of a nontorsion algebraic unit, of degree $`d`$. If $`P`$ is reciprocal and has at most eight odd coefficients, then
```math
                             \log M(P)\ge 1/8192 .
```
The same conclusion holds for nonreciprocal minimal polynomials by Smyth's stronger unconditional bound. For reciprocal $`P`$ the number of even coefficients and their sizes are unrestricted. The proof also gives $`\log M(P)\ge1/16384`$ when the odd exponents form at most four disjoint arithmetic progressions with a common difference. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169).

More generally, suppose a nonzero binary relation on powers of the unit $`\alpha`$ in $`O_{\mathbb Q(\alpha)}/2O_{\mathbb Q(\alpha)}`$ has a support symmetric about its midpoint. Let its exponent width be $`E`$ and set $`L=E\log M(\alpha)/d`$. At cardinalities up to six the [unrestricted Frobenius sign theorem](six-short-powers-and-the-frobenius-sign-product.md) gives $`L\ge1/4608`$. For seven sites we prove $`L\ge1/6272`$ below. For eight sites the [four-pair theorem](four-reciprocal-pairs-of-short-powers-extend-to-an-integral-basis.md) gives $`L\ge1/8192`$. The original exponent midpoint may be a half-integer in the eight-site case.

## Seven reciprocal sites

After translating a symmetric seven-site support we can write it as zero and three pairs $`\pm n_1,\pm n_2,\pm n_3`$, with $`0<n_1<n_2<n_3`$ and $`E=2n_3`$. A binary dependence on all seven sites makes each of the following sums divisible by two in the full ring of integers. Here $`k=1,2`$, the three signs are arbitrary, and the choice of plus or minus inside parentheses is common to the whole sum:
```math
                  1+\sum_{j=1}^3\epsilon_j
                           (\alpha^{kn_j}\mathbin{\pm}\alpha^{-kn_j}).
```
For $`k=1`$ all choices agree in characteristic two. For $`k=2`$ use Frobenius. If any sum vanishes in characteristic zero, clearing its monomial denominator gives a polynomial relation of width at most $`2E`$ and at most seven terms. The coefficient correlation inequality gives $`2L\ge1/(64\cdot7^2)`$, which proves the claimed lower bound in this case. [Coefficient correlation inequality (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

Otherwise take every symmetric sum at $`k=1`$ with weight two, and each of the other three groups with weight one. This gives 40 factors counted with multiplicity. Their product is a Laurent polynomial $`T(X)`$ evaluated at $`\alpha`$, and every factor has absolute norm at least $`2^d`$. At $`X=e^{it}`$ put $`\theta_j=n_jt`$. The factors at level $`k`$ take the two forms
```math
                  1+2\sum_j\epsilon_j\cos(k\theta_j),\qquad
                  1+2i\sum_j\epsilon_j\sin(k\theta_j).
```
For arbitrary angles the geometric mean of the 40 absolute values is at most $`63/32`$. The [integer interval proof](verify_reciprocal_centered_signs.py) for this numerical inequality is described below.

The largest absolute scalar exponent of $`T`$ is at most $`D=56n_3`$, since 24 factors occur at level one and 16 at level two. On the circle $`|T|\le(63/32)^{40}`$. Applying the maximum principle separately inside and outside the unit circle gives the bound $`(63/32)^{40}\max(|z|,|z|^{-1})^D`$ at every $`z\ne0`$. Taking the product over the conjugates uses $`\prod_z\max(|z|,|z|^{-1})=M(\alpha)^2`$. Therefore
```math
                    2\le (63/32)e^{7L/5},\qquad
                    L\ge\tfrac57\log(64/63)>1/6272 .
```
Combined with the vanishing case this proves the seven-site claim.

## Exact angular inequality

Changing the sign of an angle or replacing it by its supplement just permutes sign choices within each product, at both levels. Permuting the three angles also preserves the product. It suffices to check their sorted values in $`[0,\pi/2]`$. The verifier covers this region by dyadic boxes. At each subdivision it discards only cells with indices out of sorted order. A point shared by two closed cells may be assigned sorted indices.

Cosine at dyadic grid points is enclosed in integer units of $`2^{-32}`$ using the half-angle identity and exact integer square roots. Each interval for a varying cosine or sine uses its two grid endpoints and includes its maximum if the interval straddles it. Interval addition encloses every signed real sum. For the antisymmetric factors the squared modulus is one plus the square of the imaginary part. The verifier multiplies the integer upper endpoints for the squared factors with the stated multiplicities, then compares to the exact rational threshold $`(63/32)^{80}`$ after clearing denominators. At grid sizes $`1,2,4,8,16,32,64,128,256`$ the numbers of unresolved boxes were $`1,4,20,120,625,968,391,114,0`$. This exhausts the angle domain.

## Applying the bound to coefficients

For a reciprocal $`P`$, the exponents of its odd coefficients form a symmetric set. Its end coefficients are units, so this set has width $`d`$. Evaluating $`P`$ at a root gives precisely the required binary relation. This proves the first assertion.

Suppose instead the exponents of the odd coefficients form at most four disjoint arithmetic progressions of common positive difference $`m`$. The polynomial $`(1+X^m)P`$ is reciprocal and its reduction has at most eight terms, since each progression contributes only its two ends after multiplication. The same reasoning applies to a symmetric difference of such progressions. Its end coefficients are odd and its width is $`d+m`$. Thus
```math
                      \log M(P)\ge\frac{d}{8192(d+m)} .
```
When a progression has two or more sites, $`m\le d`$. If all progressions are singletons the first bound already applies. In particular any reciprocal polynomial violating the logarithmic bound $`1/16384`$ among minimal polynomials must have at least five runs of odd coefficients and cannot admit any such four-progression presentation.

## Trace dimension on a near-one sequence

Let $`\alpha`$ now be reciprocal and put $`t=\alpha+\alpha^{-1}`$. Work in the residue ring $`O_K/2O_K`$ and write $`r_\alpha,r_t`$ for the dimensions of the algebras generated by the images of $`\alpha,t`$, respectively. For $`1\le j\le N`$ set $`t_j=\alpha^j+\alpha^{-j}`$, with $`2Nh/d<1/8192`$. Any dependence over $`\mathbb F_2`$ on at most four such traces gives a symmetric dependence on at most eight powers, excluded by the six- and eight-site bounds. The traces are polynomials in $`t`$ by the recurrence $`t_{j+1}=tt_j-t_{j-1}`$. Consequently their sums on at most two sites are all distinct and
```math
                  2^{r_t}\ge1+N+\binom N2.
```

There is an exact relation $`r_\alpha=2r_t-\varepsilon`$ with $`\varepsilon\in\{0,1\}`$. Indeed the residue algebra of $`\alpha`$ is $`\mathbb F_2[X]/(g)`$ for a monic $`g`$ with nonzero constant coefficient. Inversion of $`\alpha`$ induces a field automorphism before reduction, so $`g`$ has equal root multiplicities at $`a`$ and $`a^{-1}`$ over the algebraic closure of $`\mathbb F_2`$. In the local factor at $`a`$, the element $`X+X^{-1}-(a+a^{-1})`$ equals $`(X-a)(X-a^{-1})/X`$. For $`a\ne1`$ its vanishing order is one. The two distinct inverse roots give one trace value with unchanged multiplicity in the minimal polynomial of $`t`$. At $`a=1`$ its vanishing order is two, so a source multiplicity $`m`$ gives trace multiplicity $`\lceil m/2\rceil`$. Distinct inverse pairs give distinct trace values. Summing proves the relation, with $`\varepsilon=1`$ exactly when the multiplicity at one is odd. This calculation includes nilpotents.

Taking $`N`$ comparable to $`d/h`$ on a hypothetical sequence with $`h\to0`$ yields
```math
                        r_\alpha\ge4\log_2(d/h)-O(1).
```
This is a restriction on the entire residue algebra at two. Its possible ambient dimension still grows with $`d`$.
