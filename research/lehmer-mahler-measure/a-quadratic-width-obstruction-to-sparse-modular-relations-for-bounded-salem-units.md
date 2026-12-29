# Quadratic-width exclusion of sparse modular relations for bounded Salem units

Fix an integer $`s\ge2`$, a nonempty finite set $`S`$ of rational primes, and $`r\ge1`$. There are constants $`c>0`$ and $`B`$ depending on these data and infinitely many distinct Salem numbers $`\lambda`$ of unbounded degree $`d`$ for which

- $`M(\lambda)=\lambda\le B`$;
- $`\mathbb Q(\lambda)`$ has at least $`2r`$ degree-one places at every $`p\in S`$, and $`\lambda`$ reduces to one at each of the specified places;
- for every $`p\in S`$, **every** choice of at most $`s`$ distinct powers of $`\lambda`$ in width $`cd^2`$ is linearly independent in $`O_{\mathbb Q(\lambda)}/pO_{\mathbb Q(\lambda)}`$.

The same family excludes these sparse relations simultaneously at all but finitely many rational primes, with a degree threshold and width constant independent of the prime. The primes, support size and number of degree-one places may be prescribed before constructing the sequence. The measure ceiling depends on those choices. Indeed an auxiliary prime outside $`S`$ will supply a binomial congruence of width $`d`$ and a positive measure lower bound for the whole sequence. Thus the theorem distinguishes a prescribed finite search from a search at a prime chosen using the input. [Five-power necessity near measure one](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md). [Full-period obstruction at a growing set of primes under a logarithmic measure ceiling](many-small-degree-local-places-without-short-relations-on-salem-powers.md).

## Sparse specializations and the width saved by rotating the exponents

Let $`G(X,Y)`$ be a nonzero Laurent polynomial over a field. Assume it has no nonunit factor in the single variable $`X`$, and $`G(X,X^j)`$ has simple nonzero roots for all sufficiently large positive $`j`$. Suppose its Newton polygon has more than $`s`$ vertices. There is a constant $`c_G>0`$ such that, for all sufficiently large $`j`$, any nonzero Laurent polynomial vanishing on all nonzero roots of $`G(X,X^j)`$ and having at most $`s`$ terms has exponent width **greater than** $`c_Gj^2`$. Roots are taken over the algebraic closure.

To prove this, translate the least exponent of a putative polynomial to zero and write $`E`$ for its width. Among its residues modulo $`j`$, the largest cyclic gap has length at least $`j/s`$. After a common shift of exponents by an integer between zero and $`j`$, all the residues lie in $`[0,(1-1/s)j]`$: rotate the first residue after a largest gap to zero. Writing each shifted exponent as $`v+ju`$, $`0\le v\lt j`$, lifts the polynomial to $`R(X,Y)`$ with at most $`s`$ nonzero terms and
```math
                 \deg_X R\le(1-1/s)j,\qquad \deg_Y R\le E/j+1.
```
Different original exponents give different monomials. The common monomial shift preserves vanishing at nonzero roots.

For each irreducible Laurent factor $`F`$ of $`G`$, clear monomial factors so that its minimum exponent in each variable is zero. Write $`b=\deg_Y F\ge1`$, $`a=\deg_X F`$. For large $`j`$ its specialization has exponent width at least $`bj-a`$. All of these nonzero roots are simple, since they occur in the squarefree specialization of $`G`$. Each is a root of $`\mathop{\mathrm{Res}}_Y(F,R)`$ by substituting $`Y=X^j`$. Unless this resultant vanishes identically its degree in $`X`$ is at most
```math
                       b(1-1/s)j+a(E/j+1).
```
Choose $`c_G=1/(4s(1+\max_F a))`$. When $`E\le c_G j^2`$ and $`j`$ is large this degree is strictly less than $`bj-a`$. Consequently $`F`$ divides $`R`$ in the Laurent polynomial ring, by the resultant criterion and primitivity in $`Y`$. Each factor occurs only once in $`G`$, again by its specialized squarefreeness. Hence $`G`$ divides $`R`$. The Newton polygon of a product is the Minkowski sum of the polygons, so the product with any nonzero Laurent polynomial retains at least the number of vertices of the original two-dimensional polygon. This contradicts the support size of $`R`$.

## A fixed Laurent polynomial at all prescribed primes

Set $`L=\mathop{\mathrm{lcm}}(\{2\}\cup S)`$, and take a multiple $`R_0`$ of $`L`$ at least $`r`$. Put $`b=2s+2`$, $`A=Lb`$, and
```math
 \begin{aligned}
     V_i&=X^{Li(i-b)-R_0}Y^{Li}\quad(1\le i\le b),
 \\ W&=\sum_{i=1}^b(V_i+V_i^{-1})-2b,\qquad
     G=1+(X+X^{-1})W .
 \end{aligned}
```
All exponents of $`W`$ are divisible by every $`p\in S`$. In characteristic $`p`$ its specialization $`W(X,X^j)`$ has zero derivative. At a root of $`G(X,X^j)`$, the value of $`W`$ is nonzero, so the logarithmic derivative $`X(d/dX)G(X,X^j)=(X-X^{-1})W(X,X^j)`$ is nonzero except possibly at $`\pm1`$. At these points all specialized $`V_i`$ are one and $`G=1`$. This proves squarefreeness in all the stated characteristics, for every positive $`j`$.

The coefficient of $`Y^A`$ is $`X^{-R_0}(X+X^{-1})`$. The coefficient of $`Y^0`$ is $`1-2b(X+X^{-1})`$. These are coprime in the Laurent ring in $`X`$, proving the required primitivity. For each $`\lceil b/2\rceil\le i\le b`$, consider the linear form $`x-(2i-b)y`$ on exponent vectors. Among the terms of $`W`$ the exponent of $`V_i`$ is its unique minimum, of value $`-Li^2-R_0`$: on every positive-index site this follows by completing a square, while on inverse sites and the constant site the values are nonnegative. Multiplication by $`X+X^{-1}`$ selects $`X^{-1}V_i`$, strictly below the added constant. Thus $`G`$ has more than $`s`$ distinct exposed vertices in every characteristic in $`S`$. The negative of these sites and the displayed range also show that the polygon is two-dimensional.

## Local places and one expanding pair over the integers

Put $`P_S=\prod_{p\in S}p`$ and $`u_i=1+iP_S`$ for $`1\le i\le R_0`$. These and their inverses are distinct rational numbers and reduce to one at every $`p\in S`$. The centered reciprocal Laurent polynomial
```math
           B_0(X)=\prod_{i=1}^{R_0}(X+X^{-1}-u_i-u_i^{-1})
```
has coefficients integral at all prescribed primes. For $`v=u_i`$ or $`u_i^{-1}`$, and all $`j`$, $`G(v,v^j)`$ is a $`p`$-adic unit since $`G(1,1)=1`$. Choose a positive exponent $`a_p`$ greater than twice the largest $`v_p(B_0'(v))`$, with $`v_p(p)=1`$. Translating a Laurent polynomial by a power of $`X`$ leaves this derivative valuation at a unit root unchanged.

Choose an odd auxiliary prime $`q`$ coprime to $`A P_S`$. In the reciprocal Laurent polynomial ring choose an integral $`H_0`$ satisfying
```math
 \begin{aligned}
 H_0&\equiv B_0(X)G(X,Y)\pmod {p^{a_p}}\quad(p\in S),
 \\ H_0&\equiv XY^A+(XY^A)^{-1}+q\pmod {q^2}.
 \end{aligned}
```
For clarity, use only the union of the supports on the right, closed under simultaneous inversion of both variables. Apply integer CRT to each inverse pair of coefficients, and to the constant. The coefficient of $`XY^A`$ and its inverse can be fixed equal to one. Indeed the largest $`X`$-power in the $`Y^A`$ coefficient of $`B_0G`$ is $`X^1`$, with coefficient one. No term with larger $`Y`$-power occurs.

Choose an integer $`C`$ divisible by $`q^2\prod p^{a_p}`$ and satisfying $`2C>\|H_0\|_1`$. Put $`H=H_0-C(Y^A+Y^{-A})`$. For infinitely many positive integers $`j`$ we have $`m=Aj+1=q^v`$, since powers of $`q`$ return to one modulo $`A`$. For large such $`j`$,
```math
                 X^m H(X,X^j)= X^m Q_j(X+X^{-1})
```
is a monic reciprocal polynomial of degree $`d=2m`$, with $`Q_j`$ monic integral of degree $`m`$. The congruence at $`q^2`$ gives $`Q_j(T)\equiv C_m(T)+q\bmod q^2`$, where $`C_m(X+X^{-1})=X^m+X^{-m}`$. This passes from Laurent coefficients to trace coefficients by an integral triangular change of basis. Now $`C_m(T)\equiv T^m\bmod q`$ by Frobenius, and $`C_m(0)=0`$ since $`m`$ is odd. Thus $`Q_j`$ is Eisenstein.

At $`X=\exp(i\ell\pi/(Aj))`$, $`0\le\ell\le Aj`$, the added term equals $`-2C(-1)^\ell`$. The remaining Laurent sum is real with absolute value bounded by $`\|H_0\|_1`$. It follows that $`Q_j`$ has $`Aj=m-1`$ distinct roots in $`(-2,2)`$ and is negative at $`2`$. Its last root is above $`2`$. At a compact trace embedding the discriminant $`T^2-4`$ of the inverse pair is negative, so it is nonsquare in the totally real trace field. The reciprocal lift is therefore irreducible and its exterior root $`\lambda_j`$ is Salem. Its measure is bounded by $`\|H\|_1`$, independent of $`j`$. At the auxiliary prime the reduction of the minimal polynomial is $`X^{2m}+1`$. Thus $`\lambda_j^d+1\in qO_K`$ and the nonzero norm of this element yields $`q\le2M(\lambda_j)`$. In particular these measures lie in a bounded interval separated from one if $`q>2`$.

At each $`p\in S`$, apply Hensel's lemma to the $`2R_0`$ specified roots of the local model $`B_0(X)G(X,X^j)`$. The derivative valuation at each is the fixed one used to choose $`a_p`$. The resulting $`p`$-adic roots are distinct since the Hensel corrections have valuations larger than those of all their pairwise differences. They give the required degree-one places.

Finally, reduction of the minimal polynomial at $`p`$ includes all the nonzero roots of $`G(X,X^j)`$. Each such root can be realized as an image of $`\lambda_j`$ in $`\overline{\mathbb F}_p`$: the map on $`\mathbb Z[\lambda_j]`$ with this prescribed residue extends to a residue map on $`O_K`$ by integrality and lying over. A relation in $`O_K/pO_K`$ would vanish on every one of those roots. The specialization bound then excludes width up to $`c_Gj^2`$. Since $`d=2(Aj+1)`$ and $`S`$ is finite, a common positive constant times $`d^2`$ works at every prescribed prime. [Exact specialization and Salem checks](verify_quadratic_modular_relation_barrier.gp).

## Only finitely many rational primes can provide a short relation

There is in fact a finite set $`T`$, disjoint from the prescribed $`S`$, such that the conclusion on width $`cd^2`$ holds simultaneously at **every** prime outside $`T`$, for all sufficiently large degrees in this same family. Both $`c`$ and the degree threshold can be chosen independently of that prime. The auxiliary $`q`$ belongs to $`T`$.

First $`H`$ is irreducible in the rational Laurent ring: any fixed nonmonomial factor has positive exponent width after $`Y=X^j`$ for every sufficiently large $`j`$. A rational factorization would contradict the irreducibility of the displayed specializations. Its distinct absolute factors are Galois conjugate up to Laurent units. After monomial normalization they all have the same exponent supports. Their Newton polygons are two-dimensional, since so is the Newton polygon of their product. Indeed the polygon of $`H`$ is that of $`B_0G`$: CRT uses no terms outside it, the possible extra terms at $`Y^{\pm A}`$ are on their horizontal faces and the constant lies inside it. The vertices of $`B_0G`$ remain nonzero in characteristic zero since the extreme horizontal coefficients of $`B_0`$ are both one and the vertices of $`G`$ have coefficients one. Thus $`H`$ also has more than $`s`$ vertices.

Choose a number field over which all the absolute factors are defined. Outside a finite set of rational primes their reductions remain distinct and absolutely irreducible, with the same supports. This follows by excluding denominators, zero coefficient reductions and pairwise proportionality, and applying the Ostrowski–Noether theorem to each normalized factor. Further exclude the prime divisors of one nonzero determinant of two exponent differences from each factor. [Ostrowski–Noether theorem, Section 5](https://kaltofen.math.ncsu.edu/bibliography/85/Ka85_jsc.pdf).

Let $`F`$ be any of these reduced factors over the algebraic closure in a remaining characteristic. Normalize it to a polynomial with both minimum exponents zero, and put $`D_j=X\partial_X+jY\partial_Y`$. Then $`F\nmid D_jF`$ for every integer $`j`$. Indeed the support of $`D_jF`$ is contained in that of $`F`$. Divisibility would give $`D_jF=aF`$ for a scalar $`a`$, possibly zero, by the degree bounds in each variable. This would put all exponents $`(u,v)`$ on one line $`u+jv=a`$ in the residue field, contrary to the determinant condition. Therefore $`\mathop{\mathrm{Res}}_Y(F,D_jF)`$ is nonzero, with degree in $`X`$ bounded solely by the bidegree of $`F`$.

After substituting $`Y=X^j`$, every common nonzero-root factor of $`F(X,X^j)`$ and its logarithmic derivative, **with its gcd multiplicity**, divides this resultant in the Laurent ring in $`X`$ by the polynomial Bézout identity for the resultant. Hence $`F(X,X^j)`$ has at least $`(\deg_Y F)j-O_H(1)`$ distinct nonzero roots. In positive characteristic a zero of multiplicity $`a`$ costs at least $`a-1`$ in the derivative gcd, which suffices for this lower bound. A hypothetical modular relation on the maximal order still vanishes on all these roots. The rotated-width resultant argument applies to each absolute factor with the loss of only $`O_H(1)`$ in the distinct root count. All bidegrees and degree losses are bounded independently of the prime. Their product would divide the lifted relation, contradicting its support. Reinsert the prescribed primes using the earlier direct proof to obtain the stated set $`T`$.

Removing the Eisenstein congruence and bounding the cyclotomic degree yields a second family for which the exclusion holds at every rational prime. [All-prime integral basis theorem](short-power-lattices-at-all-primes-for-bounded-salem-units.md).
