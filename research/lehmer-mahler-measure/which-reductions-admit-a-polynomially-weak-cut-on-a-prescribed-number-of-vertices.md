# Which reductions admit a polynomially weak cut on a prescribed number of vertices?

Let $`p`$ be prime, $`x\in\mathbb F_p^\times`$, and $`n=\lceil C\ln p\rceil`$ with fixed $`C>0`$. The additive walk on $`\mathbb F_p`$ uses the $`2n`$ labelled jumps $`\pm x^i`$, $`0\le i<n`$, with equal probabilities. Write $`\Phi_*(k)`$ for the least conductance of a nonempty set of at most $`k`$ vertices, and $`\lambda_*(k)`$ for the least Rayleigh quotient of the normalized Laplacian on nonzero functions supported on at most $`k`$ vertices.

Fix $`C\ge1/\ln2`$, $`0<\eta<1`$ and $`e>0`$, and put $`k=\lfloor p^\eta\rfloor`$. At every sufficiently large prime, simultaneously at all multipliers of order at least $`(\log_2 p)^2`$, one has
```math
 \begin{aligned}
  \Phi_*(k)\le p^{-e}
   &\quad\Longleftrightarrow\quad
       P(x)=0\bmod p\ \text{for some }P\ \text{with } CH+ed\le\eta,
  \\ \lambda_*(k)\le p^{-e}
   &\quad\Longleftrightarrow\quad
       P(x)=0\bmod p\ \text{for some }P\ \text{with } CH+ed/2\le\eta .
 \end{aligned}                                                            \tag{1}
```
Here $`P`$ ranges over monic irreducible unit polynomials in $`\mathbb Z[T]`$ with a nontorsion root, $`d=\deg P`$ and $`H=\ln M(P)`$. Both catalogues are finite and include equality. In particular the degree of a marked factor is less than $`\eta/e`$ for a cut and less than $`2\eta/e`$ for a Dirichlet test function.

For example, let $`C=1/\ln2`$, $`k=\lfloor p^{3/4}\rfloor`$, and take a root of $`T^3-T-1`$ modulo $`p`$. Its real root $`\beta`$ is between $`5/4`$ and $`4/3`$, and its two other roots have modulus $`\beta^{-1/2}`$. Thus $`1/4<\log_2\beta<1/2`$. The fixed-source estimates below give $`\lambda_*(k)<p^{-1/6}`$ and $`\Phi_*(k)>p^{-1/6}`$ at every sufficiently large such reduction. The same multiplier therefore separates the two tests.

## The two size profiles at a fixed unit

Fix such a $`P`$, allow any $`C>0`$ with $`CH<1`$, and take any reduction root at every sufficiently large reducing prime. Count the unit-circle conjugates with multiplicity as $`u`$. For $`a=1,2`$ set
```math
 w_{\sigma,a}(m)=\left(\sum_{i=0}^{m-1}|\sigma\alpha|^{ai}\right)^{1/a},
 \qquad V_a(m)=\prod_\sigma w_{\sigma,a}(m)\asymp_P e^{mH}m^{u/a},
 \qquad V_a=V_a(n),
```
where $`\alpha`$ is a root of $`P`$. The constants below may depend on $`P,C`$, uniformly in the reduction, $`p`$ and the integer $`1\le k\le p/2`$. The conductance profile on this whole range is
```math
 n\Phi_*(k)\asymp_{P,C}
 \begin{cases}
  1+\ln(V_1/k),& k\le V_1,
  \\ (V_1/k)^{1/d},& k\ge V_1 .
 \end{cases}                                                              \tag{2}
```
Thus at the critical size $`k\asymp e^{nH}`$ the conductance is of order $`(1+u\ln n)/n`$. In particular it tends to zero in every signature.

For the Dirichlet profile one has
```math
             n\lambda_*(k)\asymp_{P,C}(V_2/k)^{2/d}
              \qquad (V_2\le k\le p/2).                                 \tag{3}
```
Below $`V_2`$ monotonicity gives $`n\lambda_*(k)\gg_{P,C}1`$. The different powers of $`n`$ in $`V_1`$ and $`V_2`$ record the neutral conjugates.

## Shapes of the lifted sets

Use the real embedding space of $`O=\mathbb Z[\alpha]`$, with one real line per real place and one complex plane per conjugate pair. Evaluation at $`x`$ gives an ideal $`I`$ of additive index $`p`$. For a width $`m\ge d`$, divide each coordinate by $`w_{\sigma,a}(m)`$. In either scaling the order lattice has covolume $`c_P/V_a(m)`$ and the ideal lattice has covolume $`pc_P/V_a(m)`$. Their minimum nonzero lengths are at least $`V_a(m)^{-1/d}`$ and $`(p/V_a(m))^{1/d}`$, respectively. Indeed the norm of a nonzero order element has absolute value at least one, and for a nonzero ideal element it is divisible by $`p`$. Both covering radii are at most $`C_P`$ times the respective lower bounds: the Voronoi cell contains the ball of half the minimum length, and the cone from a farthest point to a perpendicular central disc in this ball has volume at most the covolume.

By counting Voronoi cells an order ball of radius $`S`$ contains $`\asymp_P V_a(m) S^d`$ points whenever $`S\ge C_P V_a(m)^{-1/d}`$ with a sufficiently large constant. For any sufficiently large $`k\le p/2`$, choose $`S=c_P'(k/V_a(m))^{1/d}`$ with $`c_P'>0`$ small. The ball has at most $`k`$ lattice points, its half-radius ball has $`\gg_P k`$ points, and reduction is injective throughout the ball by the ideal minimum. The threshold on $`k`$ is independent of $`m`$.

For a lower bound on digit support take $`a=1`$ and use integer digits in $`[-Q,Q]`$ on the full window. Their values contain all order points of a scaled ball of radius $`c_P Q`$ whenever $`Q\ge Q_0(P)`$. The real coefficient cube on the first $`d`$ powers contains a product of intervals and complex discs of fixed positive radii by the power basis. Each full block of $`d`$ powers multiplies this product by a power of $`\alpha`$. Adding the products gives radii comparable to $`w_{\sigma,1}(n)`$, even after discarding the last incomplete block. If an order point has a real representation of coefficient height $`T`$, subtract it from an integer representation of degree below $`n`$. The difference polynomial vanishes at all conjugates and is a real multiple of $`P`$. Rounding the cofactor and subtracting the resulting integral multiple from the integer representation gives height at most $`T+\|P\|_1/2`$. This proves the inclusion. [Power zonotope and bounded rounding](when-all-freiman-homomorphisms-of-a-power-sum-set-become-affine.md#the-shape-of-the-power-sums-and-the-ideal-lattice)

Write $`S_Q`$ for these integer digit sums after reduction. Since $`V_1=o(p)`$, a ball of fixed radius $`c_P Q_0`$ injects for large $`p`$, giving $`|S_{Q_0}|\gg_P V_1`$. More generally for $`V_1\le k\le p/2`$ some integer $`Q\ll_P (k/V_1)^{1/d}`$ satisfies $`|S_Q|\ge2k`$. For $`k\le c_P''p`$ choose the ball to contain at least $`2k`$ points by the order lattice count, and take $`c_P''`$ small enough that the ball still injects. For larger $`k`$, a ball of radius $`C_P(p/V_1)^{1/d}`$ contains representatives of every ideal coset, by the ideal covering radius.

## Cut and energy estimates

For a nonempty $`A`$ with $`|A|\le k`$ put $`e_i=|(A+x^i)\setminus A|/|A|`$, so that $`\sum e_i=n\Phi(A)`$. The Plünnecke inequality for different summands gives
```math
              |S_Q|\le |A|\prod_{i=0}^{n-1}(1+2Qe_i)
                     \le k\exp(2Qn\Phi(A)).                              \tag{4}
```
Indeed $`[-Q,Q]x^i`$ translates to $`[0,2Q]x^i`$, and adjoining the successive translates of $`A`$ introduces at most $`|A|e_i`$ points at a time. Apply the different-summand inequality to these intervals. [Finite digit sumsets from one cut](how-many-power-jumps-can-stay-inside-a-small-set.md#the-whole-digit-sumset-from-one-cut)

For $`k\ge V_1`$ take $`Q`$ as above with $`|S_Q|\ge2k`$. For $`k\le V_1`$, a fixed sufficiently large $`Q`$ gives $`|S_Q|\ge 2V_1`$ by the same order-ball count and injectivity. These choices in (4) give the respective lower bounds in (2).

For the upper bounds, in the scaled order ball of radius $`S=c_P'(k/V_a(m))^{1/d}`$ take the tent $`f(z)=(1-|z|/S)_+`$. Its first and second power sums are each $`\gg_P k`$. For a jump vector $`v`$ in the scaled coordinates, the first power sum of $`|f(z+v)-f(z)|`$ is $`\ll_P k\min(1,|v|/S)`$ and its second power sum is $`\ll_P k\min(1,|v|^2/S^2)`$. The summands are supported on the ball and its translate. The tent descends with its norms intact because the support injects. Its first power differences can only decrease upon projection by the triangle inequality. Its quadratic differences can only decrease since each projected inner product with a translate gains nonnegative cross terms.

With $`a=1`$, the sum of the scaled lengths of the first $`m`$ jumps is at most $`d`$, by bounding each length by the sum of its coordinate magnitudes. Integrating the cuts of the positive level sets of the projected tent gives $`n\Phi_*(k)\ll_P S^{-1}+n-m`$; each of the $`n-m`$ omitted jumps has escape at most one. Take $`m=n`$ if $`k\ge V_1`$. Otherwise choose the largest $`m\le n`$ with $`V_1(m)\le k`$. Consecutive volumes have bounded ratio, and $`V_1(n)/V_1(m)\gg_P e^{(n-m)H}`$. Using $`V_1(m+1)>k`$ gives $`n-m\ll_P1+\ln(V_1/k)`$, while $`S^{-1}\ll_P1`$. If $`k`$ is bounded or no $`m\ge d`$ qualifies, the trivial upper bound $`n\Phi_*(k)\le n`$ suffices. This proves (2). With $`a=2,m=n`$, the sum of the squared scaled jump lengths is at most $`d`$. The tent then gives $`n\lambda_*(k)\ll_P (V_2/k)^{2/d}`$ for $`k\ge V_2`$.

For the Dirichlet lower bound let $`E(h)=\sum_{i<n}\|hx^i/p\|_{\mathbb R/\mathbb Z}^2`$ for a character indexed by $`h`$. When $`T\le c_P`$ the nonzero modes of energy at most $`T^2`$ number at most
```math
             \#\{h\ne0:E(h)\le T^2\}\ll_P pT^d/V_2 .                    \tag{5}
```
In fact the centered phases have zero integer carries for the recurrence $`P`$ by Cauchy–Schwarz when $`T\|P\|_2<1`$. They are traces of $`\gamma\alpha^i`$ for one $`\gamma`$ in the trace dual $`I^\vee`$; the first $`d`$ traces determine it. In coordinates scaled by $`w_{\sigma,2}(n)`$ the trace vector has Euclidean norm comparable to the length of the scaled $`\gamma`$, by the power-basis Vandermonde bound applied to consecutive $`d`$-blocks. Distinct points of the scaled trace dual have separation $`\gg_P (V_2/p)^{1/d}`$: for a nonzero difference $`\gamma`$, one has $`\gamma I\subseteq O^\vee`$, so $`p|N(\gamma)|\gg_P1`$ by clearing the fixed denominators of $`O^\vee`$. Ball packing gives (5), with no additive constant for nonzero modes since a nonzero point costs the same separation from zero. [Trace recurrence and the scaled packing bound](the-best-spectral-gap-of-several-dilated-power-lists.md#counting-the-low-energy-modes)

Let $`f`$ be a unit vector on at most $`k`$ sites. In the orthonormal Fourier basis each squared coefficient is at most $`k/p`$. For $`k\ge V_2`$ take $`T=c_P'(V_2/k)^{1/d}`$. The principal character contributes at most $`k/p\le1/2`$, and (5) bounds the mass of the other modes with $`E(h)\le T^2`$ by $`O_P(kT^d/V_2)\le1/4`$ for small enough $`c_P'`$. The jump Laplacian has eigenvalue at least $`8E(h)/n`$ on mode $`h`$. At least $`1/4`$ of the mass has energy greater than $`T^2`$, proving (3).

At $`k\asymp e^{nH}`$ with $`u=0`$, (3) and the tent give $`n\lambda_*(k)\asymp_P1`$, allowing constant factors in $`k`$ by the same estimates. With $`u>0`$ the critical Dirichlet estimate obtained here is
```math
          \exp(c_P\log^* n)\ll_P n\lambda_*(k)\ll_{P,C}\ln n .           \tag{6}
```
The upper bound uses $`\lambda_*(k)\le\Phi_*(k)`$ by indicator testing. For the lower, the finite neutral carry estimate states that centered phases of squared energy at most $`A=\exp(c_P'\log^* n)`$ have a carry-free middle after dropping $`L=o(\ln n)`$ positions from each end, for small fixed $`c_P'>0`$. Apply the trace packing proof of (5) on that middle with $`T=\sqrt A`$; initial smallness was needed only to remove carries. The starting offset permutes the characters. The total Fourier mass in these low modes is at most $`k/p+O_P(k A^{d/2}/V_2(n-2L))=o(1)`$ since $`V_2(n-2L)\gg_P e^{nH} n^{u/2-o(1)}`$. This proves (6). [Effective localization of neutral carries](the-best-spectral-gap-of-several-dilated-power-lists.md)

## Selecting the polynomial at a moving multiplier

Either event in (1) gives a unit vector $`f`$ supported on at most $`k`$ sites with Dirichlet energy at most $`p^{-e}`$. For a cut take its normalized indicator. In either case $`H(|f|^2)\le\ln k`$. Apply the entropy and energy bound for a primitive marked factor with $`s=\ln k`$, $`\lambda=p^{-e}`$, and $`\rho=s/(n\lambda)`$. Here $`s/\ln p\to\eta<1`$ and $`\ln\rho=e\ln p+O_{C,\eta}(1)`$. The bound first gives $`d=O_e(1)`$ and $`\ln M(F)=O_C(1)`$, and then
```math
                 C\ln M(F)+\tfrac12 ed\le\eta+o_{C,\eta,e}(1).
```
The finitely many primitive factors with these bounds have bounded integer coefficients. For sufficiently large primes each selected factor therefore satisfies the inequality without the error. In particular $`\ln M(F)<1/C\le\ln2`$. Its leading and constant coefficients are nonzero integers of absolute value at most $`M(F)`$, so it is a monic unit polynomial up to sign. Cyclotomic factors on this finite list give reductions of bounded order. Indeed $`d\le4/e`$ eventually, so the same proof applies to every order exceeding a sufficiently large constant depending only on $`e`$. All surviving factors have $`CH<1`$. [Entropy and energy bound for a marked factor](what-an-almost-invariant-vector-costs-in-degree-and-mahler-measure.md)

Apply (2)–(3) to this list, using constants uniform by finiteness. For $`k`$ below the respective volume the local gap is $`\gg_{P,C}1/n`$ and cannot give a polynomially weak test. Above the volume, substituting $`k=\lfloor p^\eta\rfloor`$ into the conductance and Dirichlet formulas gives respectively
```math
 n^{u/d-1}p^{-(\eta-CH)/d},\qquad
 n^{u/d-1}p^{-2(\eta-CH)/d}
```
up to fixed multiplicative constants. This forces the stated degree and Mahler measure inequalities for every recurring marked source. Conversely, every polynomial in the proposed catalogue has $`CH<\eta`$, so these same estimates apply at every reduction root. Since $`u<d`$ for a nontorsion unit, the prefactor tends to zero and both boundary inequalities are attained. This proves (1). The full-window binary growth problem still requires estimates uniform over polynomials whose measures approach one and whose degrees grow.
