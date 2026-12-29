# Detecting residue strips from the degree of the original polynomial

Let $`P\in\mathbb Z[T]`$ be primitive, irreducible of degree $`n`$, with nonzero constant term and a nontorsion root. Assume the gcd of differences between exponents in its support is one. Every proposed sequence approaching Mahler measure one has a subsequence of distinct polynomials with this normalization after replacing $`S(T^g)`$ by $`S(T)`$. Write $`h(P)=\log M(P)`$.

Fix $`r\ge1`$. Say that $`P`$ admits a strip at modulus $`a`$ if, for some product $`C`$ of cyclotomic polynomials, the support of $`PC`$ modulo $`a`$ is contained in a translate of $`0,b,\ldots,rb`$ with $`\gcd(a,b)=1`$. The degree of $`C`$, the coefficient heights and the number of terms of $`PC`$ are unrestricted. There are positive computable constants $`L_r,c_r`$ depending only on $`r`$ such that
```math
   a\ge L_r\sqrt{n\log(2n)}\quad\text{and a strip exists}
        \quad\Longrightarrow\quad h(P)\ge c_r .                          \tag{DG1}
```
For fixed $`r`$ and $`\varepsilon>0`$, existence at **any** modulus $`a>24r`$ with $`a\ge\varepsilon\sqrt n`$ can be decided in time polynomial in the dense input size of $`P`$ when $`n>r`$. The finite test below returns an actual cyclotomic multiplier. We also give a gap for arbitrary sets of $`k`$ residue classes, using a different modulus threshold.

## Area and the degree of a sufficient multiplier

Write $`PC=Q(T^a,T^b)`$ up to a Laurent monomial, with $`Q\in\mathbb Z[X^{\pm1},Y^{\pm1}]`$ of vertical width at most $`r`$. This is obtained by lifting the residue classes to horizontal rows. Assume $`a>24r`$ and put $`\delta=r/a`$. Monomials of the entire vertical strip specialize to distinct exponents because equality of weights $`ai+bj`$ forces $`a\mid j-j'`$. In particular this holds in each irreducible factor of $`Q`$, since widths add under multiplication.

For an irreducible integral Laurent factor $`V`$, write $`\Delta`$ for its Newton polygon, $`\mathcal A`$ for its Euclidean area, and $`N`$ for the exponent span of $`V(T^a,T^b)`$. Call a factor torsion if it is a Laurent unit times a cyclotomic polynomial in a primitive monomial. It has logarithmic Mahler measure zero on the torus. For a factor of positive area the number of its specialization roots that are roots of unity, counted with multiplicities, is at most $`24\mathcal A`$. Indeed the Beukers–Smyth bound counts at most $`22\mathcal A`$ distinct torsion points. A geometric torsion-coset component would give a cyclotomic binomial over a cyclotomic field; rational irreducibility and its conjugates would force $`V`$ to be a torsion factor with area zero. The specialization map on the torus is injective. To count excess multiplicities take the logarithmic derivative $`DV=(aX\partial_X+bY\partial_Y)V`$. These two Laurent polynomials have no common component. A common geometric factor would, by rational irreducibility, give $`V\mid DV`$. The Newton polygon of $`DV`$ is contained in $`\Delta`$, so this divisibility would force $`DV`$ to be a scalar multiple of $`V`$. The exponent weights in $`V`$ are distinct. A root of multiplicity $`t`$ on the parametrized orbit gives local intersection multiplicity at least $`t-1`$ by restricting the local intersection algebra to that smooth orbit. Bernstein's upper bound for torus intersections, and monotonicity of mixed area, bound the excess sum by the normalized mixed area of $`\Delta`$ with itself, namely $`2\mathcal A`$. [Beukers and Smyth, main theorem](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7). [Sparse intersection bound, Emiris and Canny](https://people.eecs.berkeley.edu/~jfc/papers/95/cejsc95.pdf#page=6). [Local multiplicity calculation](short-periods-for-polynomials-in-residue-strips.md#a-bounded-cyclotomic-divisor-and-prescribed-periods-for-the-original-polynomial).

The linear change of coordinates $`(i,j)\mapsto(ai+bj,j)`$ multiplies areas by $`a`$. Its image of $`\Delta`$ lies in a rectangle of width $`N`$ and height at most $`r`$. Hence $`\mathcal A\le\delta N`$. If $`V`$ specialized entirely to cyclotomic factors, the preceding bound would give $`N\le24\delta N`$, impossible for positive area. A collinear irreducible factor is an irreducible univariate polynomial in a primitive monomial, up to Laurent units. A nontorsion collinear factor has only nontorsion specialization roots, since specialization of its monomial has nonzero exponent. Thus each nontorsion factor of $`Q`$ contributes a nontorsion factor of $`PC`$; there is exactly one such $`V`$, it occurs once, and
```math
        V(T^a,T^b)\doteq PC_0,\qquad C_0\mid C,\qquad h(Q)=h(V).         \tag{DG2}
```
Here $`\doteq`$ allows a scalar unit and monomial. Primitivity of $`PC`$ excludes any nonunit scalar content. If $`V`$ is collinear then $`C_0=1`$ and $`h(V)=h(P)`$ by Haar invariance. Its primitive monomial cannot be purely horizontal: that would give a polynomial in $`T^a`$ equal to $`P`$ up to Laurent units. Its vertical exponent step therefore has absolute value at least one, and the degree of its univariate polynomial is at most $`r`$. Exponent normalization of $`P`$ forces the specialized monomial to have exponent $`\pm1`$, giving $`n\le r`$.

For a positive-area $`V`$ put $`d=\deg C_0`$. Now $`N=n+d`$ and $`d\le24\mathcal A`$. Rearrangement gives
```math
 d\le \frac{24rn}{a-24r},\qquad
 \frac12\le\mathcal A\le\frac{rn}{a-24r},\qquad
 K_V\le 2+\frac{2rn}{a-24r}.                                           \tag{DG3}
```
Here $`K_V`$ is the number of monomials of $`V`$. A two-dimensional lattice polygon has area at least $`1/2`$. Pick's formula gives at most $`2\mathcal A+2`$ lattice points, including boundary points. In particular, if $`n>r`$ **no modulus above $`(2n+24)r`$ can support a strip**, no matter which cyclotomic multiplier is tried. The support of $`PC_0`$ itself fits into a translated strip with the same modulus, step and width, since $`V`$ has vertical width at most $`r`$. The translate may differ from the initial one.

## A height gap depending on the original degree

Assume $`\delta\le1/48`$. When $`V`$ has positive area, (DG3) gives $`K_V\le 2+4n\delta`$ and $`1/\delta\le2n+24`$. In the comparison of the two-torus with its closed specialization circle, use the monomials of $`V`$ itself. They specialize injectively. The comparison uses only the distribution of the absolute value on the two tori and is valid even if the specialization is reducible. Its error is bounded by $`C K_V\delta\log(2K_V/\delta)`$. For the collinear carrier equality already holds. In both cases we obtain, with an absolute constant $`C`$,
```math
 h(P)\ \ge\ h(Q)-C(1+n\delta)\delta\log(2n).                            \tag{DG4}
```
For a strip of width $`r`$ the positive-area carrier has torus measure at least $`\log(2)/(r(8r+1))`$, by the vertical Frobenius argument. The same lower bound holds in the collinear case, in which the nonhorizontal univariate factor has degree at most $`r`$. Substituting $`\delta=r/a`$ in (DG4) and increasing $`L_r`$ proves (DG1). [Torus lower bound and the specialization comparison](short-periods-for-polynomials-in-residue-strips.md).

There is also a consequence for arbitrarily spaced classes. Fix $`k\ge2`$. For a modulus $`m`$ suppose the support of some cyclotomic multiple $`PC`$ lies in at most $`k`$ residue classes, in any positions. If $`m`$ is sufficiently large in terms of $`k`$, Dirichlet compression gives a divisor $`a\ge2`$ of $`m`$ and a presentation with $`1\le r<a`$, $`\delta\le B_k m^{-1/(k-1)}`$, and $`h(Q)\ge c(k)>0`$. Exponent normalization excludes collapse to one horizontal layer. The positive lower bound uses the number of occupied layers of the original lift; apply (DG4) to its irreducible carrier to transfer that bound. Choose $`H_k`$ sufficiently large to make $`\delta\le 1/48`$ and the error at most $`c(k)/2`$. Thus
```math
 m\ge H_k\big(n\log(2n)\big)^{(k-1)/2}
 \quad\Longrightarrow\quad h(P)\ge c(k)/2.                              \tag{DG5}
```
This condition bounds neither the degree of the initial multiplier nor its number of nonzero terms. In both (DG1) and (DG5) the first exponential cyclic resultant occurs by a constant times $`n`$, by the degree-uniform period theorem. For an unrestricted gap one still needs to force a presentation in this range for a hypothetical sequence of small measures, or control that sequence by a different argument. [Finite-layer lower bound and Dirichlet compression](a-gap-for-arbitrarily-spaced-residue-classes.md). [Degree-uniform period theorem](degree-uniform-average-of-cyclic-resultants.md).

## Deciding strip existence

Fix $`a>24r`$ and set $`D=\lfloor24rn/(a-24r)\rfloor`$. For every unit $`b`$ modulo $`a`$, test the masks
```math
 J=\{-jb,(1-j)b,\ldots,(r-j)b\}\pmod a,\qquad 0\le j\le r .
```
Every witness polynomial has nonzero constant term, so its mask contains zero. By (DG2)–(DG3) it suffices to seek a witness of degree at most $`D`$ in these masks. The collinear case has multiplier one. For each mask compute the rational vector space $`L`$ of polynomials $`S`$ of degree at most $`D`$ for which $`[T^i]PS=0`$ whenever $`i\bmod a\notin J`$, for $`0\le i\le n+D`$. Since $`P(0)\ne0`$, the first $`D+1`$ rows determine the coefficients of $`S`$ successively except at the allowed indices. In particular
```math
      \dim L\le (r+1)\big(1+\lfloor D/a\rfloor\big).                      \tag{DG6}
```

The following recursion finds a monic cyclotomic product in any nonzero rational polynomial subspace, if it contains one. First take the monic gcd $`G`$ of a basis. If $`G`$ has a noncyclotomic factor, discard the space. Otherwise divide every basis polynomial by $`G`$. If the resulting space $`U`$ contains the constant one, return $`G`$. In all other cases a cyclotomic product in $`U`$ must be divisible by some $`\Phi_j`$ of degree at most $`D`$. Enumerate $`j\le 2D^2`$, using $`\varphi(j)\ge\sqrt{j/2}`$, which follows from the prime-power formula for $`\varphi`$. Compute the kernels of remainder modulo these polynomials on $`U`$. Each nonzero kernel is a proper subspace because the basis of $`U`$ has gcd one. Recurse on each, multiplying a returned witness by $`G`$. The zero subspace has no witness. The argument proves soundness, completeness, and a recursion depth of at most $`\dim L`$. A monic common factor can be tested for being cyclotomic by successive exact divisions against the same finite list.

Fix $`r`$ and $`\varepsilon>0`$. For $`a\ge\varepsilon\sqrt n`$ and $`a\ge48r`$, (DG3) gives $`D/a\le48r/\varepsilon^2`$. If $`24r<a<48r`$ the degree $`n`$ is bounded in terms of the same parameters. The search trees therefore have bounded depth and polynomial branching. For $`n>r`$ there are at most $`(2n+24)r`$ candidate moduli, by (DG3), each with at most $`a(r+1)`$ masks. All calculations use rational linear algebra and univariate polynomial arithmetic in degrees polynomial in $`n`$. The coefficients of each $`\Phi_j`$ have bit size $`O(D+1)`$ by the unit modulus of its roots. Determinant bounds for linear systems and exact univariate gcd bounds preserve polynomial bit size over the bounded recursion depth. This proves the dense-input complexity assertion.

[Executable detector and exact self-checks](verify_intrinsic_residue_strips.gp).
