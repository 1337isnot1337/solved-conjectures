# A Mahler gap for growing coefficient blocks in arbitrary reciprocal signatures

Write $`m=\log M`$. Suppose a monic reciprocal integer polynomial $`P`$ of degree $`2d`$ has power sums $`s_j=1-(-1)^j`$ for $`1\le j<d-k`$, where $`0\le k<d`$. There is an absolute constant $`\eta>0`$ such that for all sufficiently large $`d`$,
```math
 k\le\eta\sqrt d,\quad M(P)>1
       \quad\Longrightarrow\quad m(P)\ge\frac{\log(11/4)}{24}.
```
If $`k=o(\sqrt d)`$, the limit inferior along such polynomials of positive measure logarithm is at least $`\log(11/4)/12`$. All numbers of expanding pairs are allowed. There is also no bound on the coefficients or irreducibility requirement in this assertion. This extends the [bounded central block obtained from the Newton sums](detecting-a-denominator-in-reciprocal-power-traces.md#a-uniform-integral-gap-for-the-same-trace-pattern).

More generally, fix $`s\ge1`$. An irreducible noncyclotomic integer polynomial with exponents in the intervals $`jN+[0,W]`$, $`0\le j\le s`$, and at least two occupied intervals has a uniform positive gap whenever $`W\le\eta_s\sqrt N`$ and $`N`$ is sufficiently large, for a constant $`\eta_s>0`$. Translations of all exponents by a common integer do not affect the assertion for Laurent polynomials. The number of terms in an individual block may grow, and its coefficients may grow arbitrarily. The inputs are a torus gap in bounded partial degree and an estimate for its univariate specializations. Amoroso and Zannier proved a lower bound depending only on a partial degree in Corollary 1.2. The elementary resultant below gives a specific constant for small partial degrees. [Amoroso and Zannier](https://www.numdam.org/item/ASNSP_2000_4_29_3_711_0.pdf#page=4).

## A Frobenius resultant in the variable of bounded degree

Let $`F(X,Y)\in\mathbb Z[X^{\pm1},Y]`$ be primitive and irreducible over the Laurent polynomial ring, of degree $`t>0`$ in $`Y`$ with nonzero constant coefficient in that variable. Work over $`\mathbb Q(X)`$ and write $`F=A\prod_{i=1}^t(Y-\alpha_i)`$. For any prime $`p`$ put
```math
 F_{[p]}(X,Z)=A(X)^p\prod_i(Z-\alpha_i^p),\qquad
 R_p(X)=\mathop{\mathrm{Res}}_Z\big(F_{[p]}(X,Z),F(X^p,Z)\big).
```
The first polynomial equals $`\mathop{\mathrm{Res}}_Y(F(X,Y),Z-Y^p)`$, so its coefficients are integral Laurent polynomials. In characteristic $`p`$ it equals $`F(X^p,Z)`$, by raising the factorization to the $`p`$th power with $`Z=Y^p`$. In the Sylvester determinant subtract the $`t`$ rows belonging to one polynomial from their corresponding rows for the other. Thus every coefficient of $`R_p`$ is divisible by $`p^t`$.

If $`R_p\ne0`$, its logarithmic measure is at least $`t\log p`$. On each circle fiber, take the product of differences of roots in the resultant. Each difference costs at most twice the product of the two root moduli truncated below at one. Including the leading coefficients gives
```math
 \log |R_p(x)|
   \le t^2\log 2+pt\,m_Y(F(x,Y))+t\,m_Y(F(x^p,Y)).
```
Integrate in $`x`$ and use Haar invariance. On the other hand, if $`R_p=0`$, some root $`\alpha`$ of $`F(X,Y)`$ satisfies $`F(X^p,\alpha^p)=0`$. Gauss's lemma and irreducibility give $`F(X,Y)\mid F(X^p,Y^p)`$ in the Laurent ring. For sufficiently large $`N`$ the nonzero polynomial $`F(T,T^N)`$ has the same coefficient content as $`F`$ because its terms have distinct exponents. It divides its own $`p`$th-power substitution. Every nonzero complex root therefore has a finite forward orbit under powering and is a root of unity. Primitivity forces its Mahler measure to equal one. The Boyd–Lawton convergence theorem now gives $`m(F)=0`$. In particular
```math
 m(F)>0 \quad\Longrightarrow\quad
 m(F)\ge\frac{\log(p/2^t)}{p+1}\qquad(p>2^t).
```
The divisibility also applies to every individual nonzero specialization when $`R_p=0`$. All its nonzero roots are then roots of unity, even if terms coalesce. [Boyd–Lawton convergence and its quantitative forms](https://doi.org/10.5802/aif.3611).

## Sampling several coefficient blocks

Let $`F=\sum_{j=0}^s a_j(X)Y^j`$. After a Laurent shift take all $`a_j`$ supported in $`[0,W]`$. Let $`K\ge2`$ be the number of nonzero terms of $`F`$. For coprime positive integers $`a,b`$ write $`G(T)=F(T^a,T^b)`$ and $`\delta=\min(1/a,(W+1)/b)`$. Whenever $`\delta`$ is sufficiently small in terms of $`s`$, one has
```math
 |m(G)-m(F)|\le C_s\delta\big(K+\log(2/\delta)\big).
```
The constant is independent of the coefficients. The smallness condition ensures $`a>s`$ or $`b>W`$. In either case distinct exponents in the rectangle remain distinct on the section, so $`G`$ has exactly $`K`$ terms.

Normalize $`|F(x,y)|`$ by $`B(x)=\max_j|a_j(x)|`$. The mean of $`\log B`$ agrees on the full torus and on the section. Its finitely many possible zeros have measure zero. Let $`U(v),V(v)`$ be the sublevel probabilities for $`|F|/B\le v`$ on those two spaces, respectively. They are one for $`v\ge s+1`$. Conditional on $`x=T^a`$, the angle of $`y=T^b`$ is uniform on a rotated grid of size $`a`$. For fixed $`x`$ the sublevel condition involves a single trigonometric inequality of degree at most $`s`$ in that angle. Conditional instead on $`y=T^b`$, the $`x`$-angle is uniform on a rotated $`b`$-point grid. For fixed $`y`$ the condition is the union over $`j`$ of the inequalities $`|F(x,y)|^2\le v^2|a_j(x)|^2`$. Each is determined by a real trigonometric polynomial of degree at most $`W`$. An identically zero difference gives the whole circle. Otherwise its at most $`2W`$ zeros partition the circle into arcs and endpoints. The discrepancy of an equally spaced grid on a single arc is at most twice its mesh in normalized units. Applying the better of the two conditional estimates and integrating gives $`|U(v)-V(v)|\le C_s\delta`$.

For small $`v`$, one has $`U(v)\le C_s v^{1/s}`$. Indeed the largest coefficient magnitude of the polynomial on a fiber is at most $`2^s`$ times its multiplicative Mahler measure by the elementary symmetric formulas. For $`|F|/B\le v`$, one of the distances from $`y`$ to its roots, divided by the maximum of one and that root's modulus, must be at most $`2^s v^{1/s}`$ for $`0<v<1`$. The circle arc satisfying that inequality has length $`O_s(v^{1/s})`$: for small normalized distance the root modulus is bounded above by two, and an arc in a disk of small radius has length of the same order. A constant nonzero fiber has normalized value one.

## Localizing the logarithmic singularity

Choose $`v_0=\delta^s`$, so $`V(v_0)\le C_s\delta<1/4`$. We prove the relative sublevel estimate
```math
 V(v)\ \le\ C(v/v_0)^{1/(K-1)} V(v_0)\qquad(0\lt v\lt v_0).
```
This step allows the normalizing denominator $`B`$ to have deep minima and high peaks on the same arc. Write $`E`$ for the section sublevel at $`v_0`$. On the unit interval of angles take the maximal dyadic intervals $`J`$ with $`|E\cap J|>|J|/4`$. They cover almost all of $`E`$ by Lebesgue differentiation. They are disjoint, and each parent has density at most $`1/4`$, so $`|E\cap J|\le |J|/2`$. Their lengths sum to at most $`4V(v_0)`$.

On each $`J`$, choose a coefficient $`a_j(T^a)`$ whose supremum in absolute value on $`J`$ equals $`B_J=\sup_J B(T^a)`$. For a trigonometric polynomial $`H`$ with at most $`K`$ terms the local Turán–Nazarov inequality gives
```math
 \sup_J|H|\le (C_0 |J|/|S|)^{K-1}\sup_S|H|
 \qquad(S\subseteq J,\ |S|>0).
```
Its constant is absolute since the frequencies in exponential notation are purely imaginary. Consequently $`|a_j(T^a)|\ge c^K B_J`$ outside a set of length at most $`|J|/4`$, for an absolute $`0<c<1`$. A one-term coefficient has constant modulus. At some point of this good set outside $`E`$ we therefore have $`|G|\ge v_0 c^K B_J`$. On the sublevel at $`v`$ inside $`J`$, $`|G|\le v B_J`$. Applying the same inequality to $`G`$ shows that this latter set has length at most $`C_0 c^{-K/(K-1)}(v/v_0)^{1/(K-1)}|J|`$. Summing proves the relative estimate with an absolute constant. [Turán–Nazarov inequality, Theorem 1.1](https://www.impan.pl/shop/publication/transaction/download/product/89801?download.pdf=).

Integrating $`V(v)`$ on $`(0,v_0)`$ against $`dv/v`$ now costs at most $`C(K-1)V(v_0)`$, and the integral of $`U(v)`$ on that interval is $`O_s(\delta)`$. On $`[v_0,s+1]`$ the discrepancy costs $`O_s(\delta\log(2/\delta))`$. The layer-cake identity for the logarithm proves the comparison, including its uniformity as some coefficients vary without bound.

For the asserted interval theorem reconstruct $`F`$ from the disjoint coefficient blocks of the irreducible polynomial, with $`a=1,b=N`$. It is irreducible in the Laurent ring. Indeed widths of a product add in each coordinate, so each nonunit factor has $`X`$-width at most $`W`$. After specialization its distinct monomials stay distinct, leaving a nonunit Laurent polynomial. Remove Laurent monomials and let $`t`$ be the actual positive $`Y`$-width. The zero-resultant alternative would force every root of the Laurent section to be a root of unity. Otherwise choose a fixed prime $`p>2^s`$ and use the explicit torus bound. Since $`K\le(s+1)(W+1)`$ and $`\delta=(W+1)/N`$ when $`N>W+1`$, a sufficiently small $`\eta_s`$ makes the error smaller than half the torus gap for all sufficiently large $`N`$. In particular, for $`W=o(\sqrt N)`$ the lower limit is at least $`\log(p/2^s)/(p+1)`$.

## Applying the transfer to the prescribed Newton sums

By coefficient agreement and reciprocity,
```math
 (X+1)P(X)=(X-1)(X^{2d}-1)+X^d B_0(X),\qquad
 B_0(X)=(X+1)X^{-k}A_0(X),\quad \deg A_0\le2k ,
```
where $`A_0`$ has integer coefficients. Use the Laurent polynomial
```math
 F(X,Y)=(X-1)(Y-Y^{-1})+B_0(X).
```
Its section at $`Y=X^d`$ has logarithmic measure $`m(P)`$. Every factor depending only on $`X`$ divides $`X-1`$, up to a unit. If all factors of positive $`Y`$-width have zero torus measure, each divides its own 11th-power substitution by the preceding resultant argument. All nonzero roots of the section are then roots of unity. Since $`P`$ is monic, $`M(P)=1`$ in that case. Consequently $`M(P)>1`$ gives $`m(F)\ge\log(11/4)/12`$ by applying the bound to one factor of $`Y`$-width at most two and using nonnegativity for the others.

Here $`W\le2k+1`$, $`K\le2k+6`$, and $`\delta\le(2k+2)/d`$. Taking $`k=o(\sqrt d)`$ makes both terms of the error vanish. Taking $`k\le\eta\sqrt d`$ with a sufficiently small absolute $`\eta`$ makes the limiting upper bound on the error strictly smaller than half the torus gap. This proves the finite-degree implication.

More generally, suppose irreducible noncyclotomic sections $`F(T^a,T^b)`$ of fixed positive $`Y`$-width at most $`s`$ have measures tending to one, while $`\delta\to0`$. After Laurent shifts, any nonunit factor of $`F`$ remains a nonunit on the section since distinct terms cannot collide in a rectangle with $`a>s`$ or $`b>W`$. Hence $`F`$ is irreducible, depends on $`Y`$, and has positive torus measure by the resultant test. The comparison forces
```math
 K\ \ge\ c_s\max\{a,b/(W+1)\}
```
eventually. Thus a sequence approaching one must have many occupied coefficient positions in every such description. The full reciprocal problem still allows arbitrary coefficient patterns. [Related comparison for monomial outer coefficients](a-uniform-gap-for-widening-reciprocal-blocks.md).

Every reciprocal unit nevertheless occurs as an individual factor of a monic quadratic section in these narrow bands. Its complementary factor can carry arbitrarily large logarithmic measure. [Canonical middle coefficients, degree and mass estimates](every-reciprocal-unit-as-a-factor-of-a-separated-quadratic-section.md).

The square-root width is sharp for convergence in this coefficient-independent comparison, even for monic irreducible reciprocal sections. [Sharpness construction](sharpness-of-the-square-root-block-width-for-torus-sampling.md).
