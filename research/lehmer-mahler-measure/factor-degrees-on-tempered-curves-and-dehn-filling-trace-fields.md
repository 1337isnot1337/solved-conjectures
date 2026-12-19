# Factor degrees on tempered curves and trace fields of Dehn fillings

Fix a Laurent polynomial $`F\in\mathbb Z[X^{\pm1},Y^{\pm1}]`$ with a two-dimensional Newton polygon. Suppose every nonzero root of every edge polynomial is a root of unity. Put $`H=\max(|a|,|b|)>0`$, and remove the Laurent monomial from $`F(T^a,T^b)`$. Omit identically zero sections. There are positive constants $`c_F,\eta_F`$ such that every noncyclotomic irreducible factor $`f`$ of positive degree with nonzero constant term satisfies
```math
 \deg f\ge c_F H,\qquad M(f)\ge1+\eta_F.
```
The constants are uniform over all slopes, including nonprimitive substitutions. The number of noncyclotomic factors, counted with multiplicity, is bounded in terms of $`F`$.

For the geometric $`A`$-polynomial this gives linear growth of trace-field degrees for hyperbolic Dehn fillings of a fixed one-cusped hyperbolic three-manifold. Garoufalidis and Jeon proved that growth assuming Lehmer’s conjecture. The argument here uses the cyclotomic edge polynomials to remove that hypothesis. The constants depend on the curve and on the manifold, respectively. [Garoufalidis and Jeon, Theorems 1.2, 2.2, 2.4 and 2.5](https://doi.org/10.1112/blms.13059).

## Curve components and translations

Factor $`F`$ over $`\mathbb Q`$. In every direction its leading face polynomial is the product of the corresponding face polynomials of the factors, by taking largest weights in a product. Thus the edge roots of every rational factor are roots of unity. A factor with one-dimensional polygon is a Laurent monomial times a univariate polynomial in a primitive monomial. Its roots are roots of unity by applying the face product for a normal to the segment. Its nonzero sections contribute only constants and cyclotomic factors. Work henceforth with a rationally irreducible factor with two-dimensional polygon, and let $`C`$ denote its zero set in the complex torus.

Each absolute component has two-dimensional polygon. The components are Galois conjugate with the same support after normalizing the monomials, and parallel segments would sum to a segment. Each component has finite translation stabilizer. Its defining irreducible Laurent polynomial has the same support after translation, so if it defines the same component the two polynomials differ by a scalar. Comparing coefficients shows that the translation annihilates every difference of support exponents, a rank-two sublattice. Thus the set $`E`$ of translations for which $`C`$ and its translate share any component is finite. Each ordered pair of components contributes the empty set or a coset of a finite stabilizer.

Let $`D_F`$ be the degree of an ordinary plane polynomial defining $`C`$ after clearing monomials and removing coordinate-axis factors. If an entire coset of a finite cyclic subgroup $`U`$ lies in $`C`$, then
```math
 |U|\le B_F:=\max(|E|,D_F^2).
```
Indeed either $`U\subset E`$, or translation by an element of $`U\setminus E`$ gives two plane curves meeting properly and containing the same coset. Bézout applies since translation does not increase their degrees.

## Removing conjugate opposites

Let $`(a,b)`$ be primitive and $`h\ge1`$. Take a nontorsion unit root $`x`$ of $`F(T^{ha},T^{hb})`$ and let $`f`$ be its minimal polynomial of degree $`d`$. Take the largest power of two $`K`$ such that $`f(T)=g(T^K)`$. The minimal polynomial of $`y=x^K`$ is $`g`$, of degree $`d/K`$. Its conjugate squares are distinct. Otherwise $`g(T)`$ and $`g(-T)`$ share a root, and irreducibility and the nonzero constant coefficient make $`g`$ even. For each $`\zeta^K=1`$, the point $`((\zeta x)^{ha},(\zeta x)^{hb})`$ lies in $`C`$. These points form a cyclic coset of order $`J_0=K/\gcd(K,h)`$, by primitivity of $`(a,b)`$. Hence $`J_0\le B_F`$ for every power substitution.

For any nontorsion algebraic integer $`y`$ with distinct conjugate squares, write $`e=[\mathbb Q(y):\mathbb Q]`$. For integer $`m>0`$ and $`0<\varepsilon<1/m`$ set $`\Phi(Z)=Z(1-Z^{-m})^\varepsilon`$ off the $`m`$ radial segments $`Z^m\in[0,1]`$. If every conjugate $`y'`$ satisfies, for $`j=2,4`$,
```math
 |y'|^{j(1/\varepsilon-m)}|(y')^{jm}-1|\le A,\qquad A>1,
```
then
```math
 \frac{\log4}{2(e+m)}\le\varepsilon\log A.                  \tag{1}
```
The function $`\Phi`$ has leading term $`Z`$ at infinity. The two banks of each segment map into two unit segments. To those segments add the radial intervals ending at all defined $`\Phi((y')^j)`$. The full preimage of the complement of this new tree maps properly and with degree one onto it, since its only point over infinity is the simple pole there. The complement of this preimage contains all branch points of the integral series $`\sqrt{\prod_{y'}(1-(y')^2/Z)(1-(y')^4/Z)}`$. The series is nonrational because the squares are distinct and the square and fourth-power orbits have different positive heights. Bertrandias’s criterion gives capacity at least one for this compact set. Its capacity equals that of the new tree by the normalization at infinity. The tree has at most $`2(e+m)`$ spokes of lengths at most $`A^\varepsilon`$, giving (1) by Dubinin’s inequality. [The conformal preimage and the boundary values](a-uniform-mahler-gap-for-boyds-primitive-specializations.md#the-deformed-radial-slits). [Dimitrov, Proposition 2.2, Theorem 3 and Corollary 5](https://arxiv.org/abs/1912.12545).

## Exponents near a Newton edge

Write $`H=\max(|a|,|b|)`$ for the primitive direction and suppose along a sequence $`d/(hH)\to0`$. If $`H`$ is bounded, $`x^h`$ lies in the finite set of roots of the corresponding nonzero primitive sections. All exterior conjugates then have $`h\log R\le C_F`$, contradicting Dimitrov’s $`d\log R\ge(\log2)/4`$ for at least one conjugate. Otherwise take $`H\to\infty`$ with $`(a,b)/H`$ convergent. If its limit has a unique maximizing support point, the leading exponent of the full section exceeds all others by at least $`\delta hH`$ for fixed $`\delta>0`$. The root equation gives $`R^{\delta hH}\le\|F\|_1`$ on all exterior conjugates, where $`\|F\|_1`$ is the coefficient length. Again Dimitrov gives a contradiction. [Dimitrov, Theorem 1](https://arxiv.org/abs/1912.12545).

The remaining limiting directions expose an edge. Use its primitive tangent vector as the first element of an integral basis of the character lattice. Orient the second basis vector to have positive pairing with the limiting direction. Reflect the first if necessary after passing to a subsequence. The coordinates now read $`(z,w)=(x^s,x^V)`$ with $`s=hs_0`$, $`V=hV_0`$, $`s_0\ge0`$, $`V_0\asymp_F H`$ and $`s_0/V_0\to0`$. Primitivity gives $`\gcd(s_0,V_0)=1`$, so $`s_0>0`$ eventually. After clearing monomials the fixed equation is
```math
 \sum_{j=0}^{J} A_j(z)w^j=0,
```
with $`J\ge1`$ and $`A_J`$ the edge polynomial up to a power of $`z`$. For exterior $`x`$, we have $`1\le|z|<2`$ uniformly for large $`V`$. Indeed for $`|z|\ge2`$, the leading row has $`|A_J(z)|\ge c |z|^{\deg A_J}`$ since all its nonzero roots are on the circle. The other rows are bounded by fixed powers of $`|z|`$. Dividing the equation by $`|w|^{J-1}`$ gives $`|z|^{V/s}=|w|\le C |z|^L`$ for fixed $`C,L`$, impossible for $`V/s\to\infty`$. On the annulus $`1\le|z|\le2`$ the same equation gives $`|w||A_J(z)|\le C`$.

Choose $`\ell`$ divisible by all orders of the nonzero edge roots and $`k\ge1`$ at least their largest multiplicity. Then $`(1-z^\ell)^k/A_J(z)`$ is bounded on that annulus after filling removable singularities. Thus $`R^{V/k}|1-z^\ell|\le C_0`$. For $`1\le J_0\le B_F`$ and $`j=2,4`$, factoring at $`z^\ell=1`$ gives a uniform bound
```math
 R^{V/k}|1-z^{jJ_0\ell}|\le C_1.
```
Set $`m=\ell s/\gcd(K,h)`$, a positive integer, and $`\varepsilon=4Kk/(V+4Kkm)`$. For $`y=x^K`$ the left side of the endpoint condition in (1) equals
```math
       R^{jV/(4k)}|1-z^{jJ_0\ell}|.
```
It is bounded by $`C_1`$ on exterior conjugates and by two on all others. Taking $`A=\max(2,C_1)`$ in (1) gives
```math
 \frac{d}{V}\ge\frac{\log4}{8k\log A}-\frac{J_0\ell s_0}{V_0}.
```
Here $`J_0\le B_F`$ and $`s_0/V_0\to0`$, contradicting $`d/(hH)\to0`$. This proves the uniform degree bound for all unit factors, for every power substitution.

## All factors and all substitutions

Let $`x`$ be a nonunit. Its minimal polynomial has leading or constant coefficient of absolute value at least two, so $`M(x)\ge2`$. All corners have the same absolute coefficient $`C`$: each univariate edge polynomial is its leading coefficient times a product of monic cyclotomics. Thus its two endpoint coefficients have equal absolute value, and all boundary coefficients are multiples of $`C`$. Choose a finite place above $`p`$ with $`|x|_p\ne1`$. Replacing $`x`$ by its inverse and negating the direction if necessary, take $`|x|_p>1`$, with $`|p|_p=p^{-1}`$. In a direction with unique maximizing vertex, its term strictly dominates every other boundary term at this place. Thus an interior term must have at least its absolute value. Each interior support point lies a fixed positive distance from the boundary. Its exponent is below the top by at least $`\delta_F hH`$, uniformly in direction, by maximizing the linear functional on a ball around that point. The interior coefficients are integers, so $`\delta_F hH\log|x|_p\le-\log|C|_p\le\log C`$. Since $`\log|x|_p\ge(\log p)/d`$ by the local ramification bound, this yields $`d\gg_F hH`$. If $`C=1`$ or there is no interior term, domination excludes such a root. For an exact normal to an edge there are only finitely many primitive directions. Then $`x^h`$ ranges over a fixed finite set of bounded absolute logarithmic height, and $`\log M(x)=d\,h_{\rm abs}(x^h)/h`$ again gives $`d\gg_F hH`$.

The full section has degree $`O_F(hH)`$ and at most $`\#\mathrm{supp}(F)`$ terms. The degree bound and Dobrowolski’s Lemma 1 bound each unit factor’s measure away from one. Summing degrees also proves the uniform factor-count bound. The sparse division-line theorem further applies to any unit root, since its measure is at most $`\|F\|_1`$ by multiplicativity and Jensen’s inequality, and the relation has width at most a fixed multiple of its degree. Hence the gap extends to all algebraic $`\beta`$ satisfying $`\beta^r=x^t`$ for nonzero integers $`r,t`$. For a nonunit every such $`\beta`$ is a nonunit. [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3). [Sparse division-line theorem](a-sparse-division-line-gap-without-field-torsion-bounds.md).

## The core geodesic of a hyperbolic Dehn filling

Let $`M`$ be a complete, orientable, finite-volume, one-cusped hyperbolic three-manifold in the setting of Garoufalidis and Jeon. Their Theorem 2.2 says that the edge polynomials of the primitive integral $`A`$-polynomial are cyclotomic products and that its corner coefficients are units. The geometric component has rank-two support. A segment equation would give $`m^u\ell^v=\mathrm{constant}`$, forcing a rational logarithmic tangent slope or a vertical tangent at the complete structure. Its actual slope is the nonreal cusp shape. For a large primitive filling slope $`(p,q)`$, their peripheral parameter $`t_0`$ satisfies $`A(t_0^{-q},t_0^p)=0`$. It is nontorsion because the core geodesic is loxodromic. The section is nonzero for all sufficiently large primitive slopes since two fixed distinct exponents can collide in only finitely many primitive directions. The primitive unit degree proof applies directly. The leading and constant coefficients come from corners for these slopes, so $`t_0`$ is a unit. Segment components contribute only torsion. The section degree gives the upper bound, and their unconditional Theorem 2.4 compares the parameter degree with the trace-field degree up to multiplicative constants depending only on $`M`$. Consequently
```math
 [K(M_{p/q}):\mathbb Q]\asymp_M\max(|p|,|q|)
```
throughout the hyperbolic fillings of $`M`$, absorbing finite small exceptions into the constants. This application uses only the primitive unit degree bound and their published comparison. [Garoufalidis and Jeon, published proof, Theorems 2.2 and 2.4](https://people.mpim-bonn.mpg.de/stavros/publications/printed/trace_fields_dehn_fillings.pdf).

### Counting filling slopes by degree and by core length

For a fixed manifold $`M`$, the number of primitive hyperbolic filling slopes with trace-field degree at most $`D`$ is of order $`D^2`$. Indeed the two-sided degree estimate sandwiches them between the primitive lattice points in two squares with sides proportional to $`D`$, up to finitely many exceptions. The number of primitive lattice points in such a square is of quadratic order by Möbius inversion. Identifying opposite slopes divides the count by two. This counts filling slopes and permits repeated trace fields.

There is a corresponding comparison between the length of the short core and the Mahler measure of its eigenvalue. Put $`d=\deg t_0`$ and choose the expanding eigenvalue. The hyperbolic Dehn surgery expansion gives $`\log|t_0|\asymp_M |p+q\tau|^{-2}\asymp_M H^{-2}`$ for cusp shape $`\tau\notin\mathbb R`$ and $`H=\max(|p|,|q|)`$. Also $`d\asymp_M H`$ and $`\log M(t_0)\asymp_M1`$: the lower bound is the fixed-curve gap above, and the upper bound is the logarithm of the fixed coefficient length of $`A`$. Thus the ratio of the geometric log-modulus to the mean positive log-modulus over all embeddings satisfies
```math
 \frac{\log|t_0|}{d^{-1}\log M(t_0)}\asymp_M\frac1H\asymp_M\frac1d.
```
Here the mean averages $`\max(0,\log|\sigma t_0|)`$ over all $`d`$ embeddings. In particular the core length tends to zero even though the Mahler measure of the same algebraic unit stays uniformly above one. [Garoufalidis and Jeon, Remark 3.5](https://doi.org/10.1112/blms.13059). [Neumann and Zagier, geometry of Dehn surgery](https://doi.org/10.1016/0040-9383(85)90004-7).

### An explicit degree bound for the figure-eight knot complement

In meridian and preferred-longitude eigenvalues $`(M,L)`$, dividing the geometric equation by $`M^4L`$ gives
```math
 L+L^{-1}-M^4-M^{-4}+M^2+M^{-2}+2=0.
```
For a primitive hyperbolic slope with $`pq\ne0`$ and $`|p|\notin\{2|q|,4|q|\}`$, put $`H_*=\max(|p|,4|q|)`$. Then the trace field has degree at least $`H_*/160`$. Sign choices in lifting peripheral holonomy affect only coefficient signs. [Dimofte and Garoufalidis, equation (4-20)](https://people.mpim-bonn.mpg.de/stavros/publications/printed/5papers.pdf#page=107).

In the parameter $`(M,L)=(\pm x^{-q},\pm x^p)`$ the three positive exponents are $`|p|,2|q|,4|q|`$. The difference $`t`$ between the largest and third-largest is at least $`H_*/2`$, since the smallest is at most $`2|q|`$. The two highest coefficients have modulus one and the absolute values of the other coefficients sum to six. Apply the residue-class argument for the top three exponents with six in place of three. In its notation $`U=t/K`$, with $`m`$ the first gap divided by $`K`$ when the second term survives. If the second term is absent, $`R^U\le6`$ gives degree at least $`t/40`$ for $`x`$. If present, $`R^U(1-R^{-m})\le6`$. When $`U\le64m`$ this gives $`U\log R\le\log(12U/m)\le\log768`$ by the same split at $`m\log R=1`$, so Dimitrov gives $`d\ge t/40`$. When $`U\ge64m`$, one has $`R^m<5/4`$, and the slit endpoint bound is $`6(1+5/4)(1+(5/4)^2)<64`$. Inequality (1) gives $`d/K\ge(U-21m)/24\ge43U/1536>U/40`$. Thus $`d=[\mathbb Q(x):\mathbb Q]\ge H_*/80`$. Choose integers $`r,s`$ with $`-qr+ps=1`$. The eigenvalue of the peripheral element $`\mu^r\lambda^s`$ is $`\pm x`$, so its trace gives $`x+x^{-1}`$ up to sign in the trace field. Its degree is at least $`d/2`$. [The residue-class proof](a-uniform-gap-for-factors-of-signed-five-term-polynomials.md#the-top-three-exponents).
