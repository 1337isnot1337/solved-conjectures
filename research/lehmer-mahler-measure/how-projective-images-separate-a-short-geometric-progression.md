# How projective images separate a short geometric progression

Let $`Q=\ln p`$, $`n=\lceil\log_2 p\rceil`$, and $`A_L=\{x^i:0\le i<L\}\subset\mathbb F_p^\times`$, where $`x`$ has order $`q>\sqrt p`$. In a projective image of $`A_L`$ omit zero and infinity when forming products. A projective transformation normalizes the multiplicative group of dilations precisely when it has the form $`t\mapsto ct`$ or $`t\mapsto c/t`$.

There are absolute constants $`c,C>0`$ such that, at every sufficiently large prime, for $`L\le cQ`$ and **every** nonnormalizing $`g\in\mathrm{PGL}_2(\mathbb F_p)`$,
```math
 |A_L\cap g(A_L)|\le C,\qquad
 |A_L\,g(A_L)|\gg L^2\quad (L\ge4).                                  \tag{1}
```
The coefficients of $`g`$ may depend on the prime and the multiplier. More generally the same conclusions hold for $`2L<q`$ if a nontorsion monic unit polynomial $`P`$ marked at $`x`$ has degree $`d`$, log Mahler measure $`H`$, and $`d\ln 32+4LH<Q`$. At an original-width slow mark let $`E`$ be minus the logarithm of its fair-binary collision probability. When $`E=o(Q)`$ the every-prime inverse gives a single such $`P`$ with $`d=o(Q)`$ and $`H\ll E/n`$. Thus (1) holds through $`L=\lfloor cQ/H\rfloor`$, in particular through $`\lfloor c nQ/E\rfloor`$ after adjusting the absolute constant. Here $`1/H`$ is at most a power of $`\ln(2Q)`$ by Dobrowolski, so the order restriction holds. This concerns projective images of the powers of one mark. It permits the original binary endpoint of that mark to be slow. [Every-prime inverse at the observed atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

## Lifting an incident projectivity

Take three distinct matches $`g(x^{i_j})=x^{h_j}`$. The inputs and the outputs are each pairwise distinct. A fourth match is equivalent to equality of the two cross ratios. Clearing denominators gives an integral polynomial comparison at $`x`$ of degree at most $`4(L-1)`$ and coefficient one-norm at most $`32`$, since each side is a product of four differences of powers. Only fourth points different from the three base points require this test.

For clarity, in any family of integral tests of degree at most $`D`$ and one-norm at most $`B`$, all of which vanish at $`x`$, one can find a single nontorsion $`\alpha`$ at which they all vanish if
```math
                 2D\ln B\lt Q,\qquad 2D^2\lt q.                              \tag{2}
```
If there is a nonidentity test $`F`$, choose a primitive irreducible factor $`P`$ with $`P(x)=0`$ modulo $`p`$, ignoring monomial factors. Its Mahler measure is at most $`B`$, since the primitive integral factors each have measure at least one. Its leading coefficient is a unit at $`p`$ since it divides the leading coefficient of $`F`$, of absolute value at most $`B<p`$. A cyclotomic factor of degree at most $`D`$ has order at most $`2D^2<p`$ in the ranges used here, hence cannot reduce to $`x`$. In general under (2) that order is smaller than $`q<p`$. For any other test $`G`$, a nonzero resultant satisfies
```math
                |\mathrm{Res}(P,G)|\le B^{\deg P}M(P)^D\lt p .
```
This contradicts divisibility by $`p`$. Thus every test vanishes at a root $`\alpha`$ of $`P`$, with specialization $`\alpha\mapsto x`$ over $`\mathbb Z_{(p)}`$. If every test is a polynomial identity, use an indeterminate $`\alpha`$ with the same specialization on integral polynomials. With a specified marked $`P`$ one may instead use $`d\ln B+DH<Q`$, without (2). These arguments also preserve nonvanishing whenever the reduction is nonzero.

Apply this to the cross ratios. The three native pairs determine one projective transformation $`G`$ in characteristic zero, and every matched pair belongs to its graph. Its input and output triples specialize distinctly, so the transformation specializes to $`g`$ with nonzero determinant. Equivalently one may use the explicit projective changes carrying each base triple to $`0,1,\infty`$, whose determinants are units at the chosen specialization. If $`G`$ were a dilation or an inverted dilation, its scalar would be a ratio or product of two base powers and the same identity would hold after reduction. Thus its graph in the algebraic torus is an irreducible curve of degree at most two which is not a torus coset. Indeed the only graphs of projectivities which are torus cosets have a monomial equation and are the two normalizing forms. Evertse's uniform bound for a curve in a torus applied to $`\langle\alpha\rangle^2`$ of rank two now gives an absolute number of points. This proves the first estimate in (1); fewer than four matches need no lifting. [Evertse, Theorem 1.2 and Corollary 1.4](https://pub.math.leidenuniv.nl/~evertsejh/00-torus.pdf#page=4)

For the product estimate count equalities $`x^i g(x^j)=x^{i'}g(x^{j'})`$ of finite nonzero values. At $`i=i'`$ there are at most $`L^2`$. For $`u=i'-i\ne0`$ there are at most $`L`$ choices for $`i,i'`$. The remaining pair lies on the graph of $`g^{-1}\circ(x^u\cdot)\circ g`$. This map has order greater than two since $`0<|u|<L<q/2`$. If it normalized the dilations it would have to be a dilation, since an inverted dilation has order two. Its two fixed points would then be $`0,\infty`$, forcing $`g`$ to preserve that unordered pair. The first estimate thus bounds the number of $`j,j'`$ by $`C`$. Summing over the fewer than $`2L`$ differences gives $`O(L^2)`$ collisions among at least $`L(L-2)`$ pairs. Cauchy–Schwarz proves (1). For longer lists one can apply the incidence bound to every pair of disjoint consecutive blocks of a chosen safe length, including a shorter last block. The input and output scalings preserve the nonnormalizing hypothesis, giving $`O((1+L/L_0)^2)`$ matches when $`L_0`$ is a safe length and $`L\le q`$.

## One fixed transformation and almost every sparse word

The fixed rational transformation $`f(t)=(t-2)/(t-3)`$ gives nearly the full count, both for products and sums. Discard the at most two indices where $`f(x^i)`$ is zero or undefined, and call the remaining index set $`I`$. For every fixed $`k\ge1`$, among the unordered $`k`$-multisets from $`I`$ at most $`C_k L^{k-1}`$ have another $`k`$-multiset with the same product of transformed powers. The same bound holds for the sum of the transformed powers. One also has
```math
             |A_L\,f(A_L)|=L|I|-O(L).                                  \tag{3}
```
For these three assertions it suffices to take $`L\le cQ/(k+1)^2`$, or, using the marked $`P`$ above, $`k(d+LH)\le cQ`$ and $`2L<q`$. One may take $`C_k\le\exp(\exp(\exp(Ck)))`$. In particular the ambiguous fraction among $`k`$-subsets, even against multisets, is $`L^{-1+o(1)}`$ or smaller if $`k\le c\ln\ln\ln L`$ and $`c`$ is small enough. In this last range the length hypotheses still apply with the indicated $`k`$.

For sums or products, clear the denominators in the equality of two $`k`$-word observations. The degree of the resulting polynomial in the multiplier is at most $`2kL`$ and its one-norm at most $`2k\,16^{2k}`$. Indeed each term is a product of at most $`2k`$ binomials of one-norm at most four. The mixed-product test similarly compares $`f(x^j)=x^{i'-i}f(x^{j'})`$ after clearing negative exponents and has degree $`O(L)`$ and bounded one-norm. The preceding lift covers all the identities in each family. Native factors and denominators at the retained sites are nonzero by specialization.

Work first with the product or sum equality on the torus in $`2k`$ independent variables, before restricting them to native powers. Clearing denominators gives a hypersurface of degree at most $`2k`$. Evertse's Theorem 1.2 covers its intersection with $`\langle\alpha\rangle^{2k}`$ by $`C_k`$ translates of subtori contained in the hypersurface. Its displayed bound, with dimension at most $`2k`$ and group rank at most $`2k`$, gives the stated triple exponential after enlargement. Ignore any translate on which a coordinate is identically a zero or a pole. For every other translate the original rational identity holds in its function field.

On a parametrization of this translate each coordinate is a constant times a character. Every nonconstant character direction, meaning its rational line in the character lattice, must occur at least twice. For products take a zero or pole divisor of its factor, and for sums take a pole divisor. Its irreducible components are level sets of the primitive character in that direction. A nonparallel character has no common divisor component, and thus cannot cancel that zero or pole. If the first $`k`$ coordinates have projection of dimension $`k`$, their directions are independent, and each must pair with exactly one of the last $`k`$ coordinates. In any of the resulting directions the two factors depend on just its primitive character $`t`$. Independence makes the paired ratio constant for a product equality and the paired difference constant for a sum equality.

Write the two arguments as $`v=c_1t^s`$ and $`c_2t^b`$, with $`s,b\ne0`$. Equality up to a nonzero scalar or an additive constant forces $`|b|=|s|`$ by degree. In the same orientation equality of the poles forces the arguments to coincide. In opposite orientations the second argument is $`c/v`$. For a constant ratio the zero and pole would require both $`c=4`$ and $`c=9`$. For a constant difference the pole requires $`c=9`$; then $`f(v)+f(9/v)=5/3`$, so the difference is nonconstant. Thus every full-projection translate simply pairs identical coordinates. On each other translate the first $`k`$ characters have rank at most $`k-1`$. A nonzero integral relation among them confines the input exponents to one affine hyperplane, since $`\alpha`$ has infinite order. It contains at most $`L^{k-1}`$ ordered inputs. This proves the two sparse-word claims, including repeated exponents. For subsets divide the bound by $`\binom{|I|}{k}`$ to obtain the displayed range for the ambiguous fraction.

For (3) use the three-variable surface $`f(X)=W f(Y)`$. On a positive-dimensional translate meeting the allowed coordinates, nonconstant $`X,Y`$ have parallel character directions by their divisors. If either is constant, both are constant since a nonconstant $`f`$ of a character has a zero and pole, whereas a character has neither on the torus. Then $`W`$ is constant too. Otherwise the equality makes $`W`$ depend on the common direction alone. Both $`f(X)`$ and $`f(Y)`$ have finite nonzero limits at zero and infinity in that parameter, so their ratio is a constant. The preceding classification of a constant ratio yields $`X=Y`$ and $`W=1`$. Evertse's bound therefore leaves only $`O(1)`$ native solutions with $`W\ne1`$ in the group $`\langle\alpha\rangle^3`$. Each determines $`j,j'`$ and the nonzero integer $`i'-i`$, with at most $`L`$ choices for $`i`$. The number of ordered off-diagonal collisions is $`O(L)`$, proving (3).

## Two common product readings at the full binary width

There are also two field parameters that distinguish **every binary word at every high-order mark of the same prime**, when used together with its ordinary additive endpoint. Take $`b=-1`$, so $`x^i-b`$ never vanishes for $`0\le i<n`$ and $`q>2n`$. For uniform independent $`a_1,a_2\in\mathbb F_p`$, record for a binary support $`J`$ its usual sum and both products
```math
 \prod_{i\in J}\frac{x^i-a_1}{x^i+1},\qquad
 \prod_{i\in J}\frac{x^i-a_2}{x^i+1}.                                  \tag{4}
```
The probability that any two different words agree in all three readings at any mark of order greater than $`2n`$ is at most
```math
           (3^n-1)(n-1)(2n/p)^2=p^{-(2-\log_2 3)+o(1)} .              \tag{5}
```
In particular one common pair works at every sufficiently large prime. Zero is an allowed output.

Indeed the ternary difference mask of a confusable pair is a nonzero polynomial of degree below $`n`$, with at most $`n-1`$ possible additive-root marks. At such a mark the positive and negative positions have disjoint sets of distinct powers. Their two normalized products, as polynomials in $`a`$, cannot be identical since the roots on at least one side occur on no other side. Their equality has at most $`n`$ roots. Add every $`a=x^i`$ in the full window to the bad set so that even a vanishing common factor is covered, irrespective of the common chosen positions. Both parameters have to lie in this same set of size at most $`2n`$. Summing over masks and marks proves (5). The argument uses the original additive sum itself; the preceding sparse-word estimates instead use a fixed transformation at every prime.

## Exact mixed products and a certificate of binary growth

Write $`g(t)=(at+b)/(ct+e)`$ with primitive integer coefficients of maximum absolute value $`B`$ and determinant nonzero modulo $`p`$. Let $`I`$ contain the indices $`0\le j<L`$ with $`g(x^j)`$ finite and nonzero. Suppose $`P`$ is a marked monic irreducible nontorsion unit polynomial of degree $`d`$ and log Mahler measure $`H`$ below a sufficiently small absolute constant. For $`L\le q`$ and $`d\ln(8B^2)+3LH<Q`$, form the rational function
```math
 R_g(t)=g(t)g(1/t)=\frac{ab(t+t^{-1})+a^2+b^2}
                             {ce(t+t^{-1})+c^2+e^2}.
```
If $`R_g`$ is nonconstant, **all** mixed products are distinct:
```math
     \left|\{x^i g(x^j):0\le i\lt L,\ j\in I\}\right|=L|I|.               \tag{6}
```
If $`R_g\not\equiv1`$, there is also no contact $`g(x^i)=x^j`$ with $`1\le i,j\le L`$. These tests hold simultaneously for all the indicated transformations and exponents. For example (6) includes every nonzero rational translation $`g(t)=t+s`$ and makes (3) exact for $`g(t)=(t-2)/(t-3)`$ in this range.

By Smyth's gap a root $`\alpha`$ of $`P`$ has an inverse conjugate, giving an automorphism of $`\mathbb Q(\alpha)`$ taking $`\alpha`$ to $`\alpha^{-1}`$. A coincidence in (6) clears to an integral polynomial of degree at most $`3L`$ and coefficient one-norm at most $`8B^2`$. Its value at $`\alpha`$ vanishes by the norm test. Every denominator and numerator at a retained site stays nonzero, also after the automorphism. Multiply the lifted equality by its inverse-conjugate equality. This gives $`R_g(\alpha^j)=R_g(\alpha^{j'})`$. When $`R_g`$ is nonconstant it is an invertible linear fractional function of $`t+t^{-1}`$. Hence $`\alpha^j=\alpha^{j'}`$ or $`\alpha^j=\alpha^{-j'}`$. Nontorsion and nonnegative exponents imply $`j=j'`$, and then $`i=i'`$ as well. [Smyth's nonreciprocal gap](https://doi.org/10.1112/blms/3.2.169)

A contact lifts by the same test and gives $`R_g(\alpha^i)=1`$. A constant other than one is impossible. In the nonconstant case $`\alpha^i+\alpha^{-i}`$ is rational, so $`K=\mathbb Q(\alpha^i)`$ has degree at most two. Write $`e_0=[\mathbb Q(\alpha):K]`$ and $`\beta=N_{\mathbb Q(\alpha)/K}(\alpha)`$. The identity $`\beta^i=(\alpha^i)^{e_0}`$ makes $`\beta`$ a nontorsion unit and gives $`h_{\mathrm{Weil}}(\beta)=e_0 h_{\mathrm{Weil}}(\alpha)`$. Consequently $`H=[K:\mathbb Q]h_{\mathrm{Weil}}(\beta)\ge\ln M(\beta)\ge\ln((1+\sqrt5)/2)`$, by the integral trace and norm of a quadratic unit. This contradicts the hypothesis on $`H`$.

Conversely, suppose an observed contact with $`R_g\not\equiv1`$, or an off-diagonal mixed-product coincidence with $`R_g`$ nonconstant, occurs at a high-order mark. The original collision exponent then satisfies
```math
 \frac{E}{n}\gg\min\left(1,\frac QL,
                   \frac{\ln(2+\ln B)}{\ln(2B)}\right).               \tag{7}
```
Indeed put $`h=E/n`$. At sufficiently small $`h`$ the observed-atom inverse gives one marked polynomial with $`H\ll h`$ and $`d\ll nh/\ln(2+1/h)`$, since the maximum endpoint atom is at least the collision probability. The preceding proof forces $`d\ln(8B^2)+3LH\ge Q`$. Either $`Lh\gg Q`$ or $`h\ln(2B)/\ln(2+1/h)\gg1`$. Inverting this increasing function of $`h`$ gives (7). In particular a single such observation with bounded coefficients and $`L=O(\ln p)`$ forces a fixed positive growth exponent for the ordinary binary sumset. [Quantitative inverse at the observed atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)
