# Star trees without low trace degrees on an interval of smooth periods

Fix an integer $`k\ge2`$. For every sufficiently large $`Y`$ there is an irreducible Salem polynomial $`H_Y`$ of degree at most $`C_kY^{1+1/k}`$ for which **every** period $`n=2^a3^b`$ in
```math
                   C_k Y^{(1+1/k)/2}\lt n\le Y
```
has scalar statistic $`A_n=0`$. More generally, fix $`1\le s<k`$. If
```math
                   C_{k,s}Y^{(1+1/k)s/(s+1)}\lt n\le Y,
                                                                    \tag{ST1}
```
then no prime $`p\nmid6`$ dividing $`\mathrm{Res}(H_Y,\Phi_n)`$ has trace degree at most $`s`$. A prime of trace degree $`f`$ satisfies $`p^f\equiv\pm1\bmod n`$. The statistic $`A_n`$ counts the logarithmic contributions from degree one, with all common roots and all their valuation levels. [Scalar statistic and degree-dependent detection theorem](trace-degrees-on-cycles-supported-on-two-and-three.md#how-much-of-the-logarithmic-norm-integer-traces-recover).

Writing $`d_Y=\deg H_Y`$, the endpoint satisfies $`Y\ge c_k d_Y^{k/(k+1)}`$, and the interval contains smooth periods comparable to $`Y`$ (for example with exact three-part nine). The measures tend to $`(1+\sqrt5)/2`$ from below for $`k=2`$ and to $`k-1`$ from below for $`k\ge3`$. Thus the obstruction covers a family of bounded measures for each fixed $`k`$. The Salem family with measures below the plastic number has a different, shorter interval of simultaneous vanishing. These limits leave open the possibility of stronger detection for a sequence of measures tending to one. [The subplastic family](trace-degrees-on-cycles-supported-on-two-and-three.md#simultaneous-vanishing-below-the-square-root-of-the-degree).

At one prescribed period the entire primitive residue ring can also be prescribed as $`(\mathbb Z/c\mathbb Z)[X]/(\Phi_n)`$ for any $`c>1`$ coprime to six, with Salem measure below the golden ratio. In particular $`c=5`$ gives primitive norm $`5^{n/3}`$ and no scalar trace. [Single-period construction](#prescribing-the-whole-primitive-norm-at-one-period).

## The exact contribution from coincident arms

For integers $`D_1,\ldots,D_h\ge2`$, use a tree with a central vertex and $`h`$ paths of $`D_i-1`$ vertices attached at their endpoints. Write $`F_j(X)=(X^j-1)/(X-1)`$. Its transformed characteristic polynomial is
```math
 C(X)=(X+1)\prod_i F_{D_i}(X)
             -X\sum_i F_{D_i-1}(X)\prod_{j\ne i}F_{D_j}(X).
                                                                    \tag{ST2}
```
Indeed the path characteristic polynomial on $`j-1`$ vertices evaluated at $`t+t^{-1}`$ is $`t^{1-j}F_j(t^2)`$ by the path recurrence. Expand the central vertex in the determinant, obtaining its diagonal term and one negative term for the edge to each path. With $`N=1+\sum_i(D_i-1)`$ the result is $`t^N\det((t+t^{-1})I-A)=C(t^2)`$ for adjacency matrix $`A`$. In particular $`C`$ is monic, integral and reciprocal of degree $`N`$. [Related Coxeter polynomials of star-like trees](https://www.sciencedirect.com/science/article/pii/S0022314X1500058X).

Suppose every $`D_i`$ is supported on two and three. For a smooth $`n>2`$ dividing some arm put $`I=\{i:n\mid D_i\}`$, $`r=|I|`$, $`L_I=\mathop{\mathrm{lcm}}_{i\in I}D_i`$ and $`b_I=\sum_{i\in I}L_I/D_i`$. The multiplicity of $`\Phi_n`$ in $`C`$ is exactly $`r-1`$. Let $`C_n=C/\Phi_n^{r-1}`$. With subscript $`(6)'`$ denoting the positive part prime to six, the remaining cyclotomic norm is
```math
   |\mathrm{Res}(\Phi_n,C_n)|_{(6)'}
                  = (b_I)_{(6)'}^{\varphi(n)} .                        \tag{ST3}
```
In particular this norm has no factor prime to six when exactly one arm is divisible by $`n`$.

To prove ST3, evaluate at a primitive complex $`n`$th root $`z`$. For $`i\in I`$ the simple zero has $`(F_{D_i}/\Phi_n)(z)=D_i u`$ with $`u=z^{-1}/((z-1)\Phi_n'(z))`$, and $`-z F_{D_i-1}(z)=1`$. Divide ST2 by $`\Phi_n^{r-1}`$ and take the value at $`z`$. The surviving sum is
```math
 C_n(z)=u^{r-1}\left(\prod_{j\notin I}F_{D_j}(z)\right)
                  \frac{\prod_{i\in I}D_i}{L_I}\,b_I .                 \tag{ST4}
```
It is nonzero. At a prime above $`p\nmid6`$, $`z`$ still has exact order $`n`$ and $`\Phi_n`$ has simple reduction. Hence $`u`$ is a local unit, as is $`F_{D_j}(z)`$ for $`j\notin I`$. The remaining rational prefactor is supported on two and three. At every such prime ST4 therefore has exactly the valuation of the rational integer $`b_I`$. Taking the cyclotomic norm gives ST3. A noncyclotomic irreducible factor $`H`$ of $`C`$ divides $`C_n`$, so every $`p\nmid6`$ contributing to its primitive resultant divides $`b_I`$.

## Covering the periods and excluding small trace degrees

Set $`T=Y^{1/k}`$, and let $`u,v`$ be the least powers of two and three at least $`T`$, respectively. Use the $`k`$ arm parameters
```math
             D_i=u^i v^{k+1-i}\quad(1\le i\le k).
```
For $`k=2`$ append one further arm of parameter two. Every smooth $`n=2^a3^b\le Y`$ divides one of the first $`k`$ arms. Indeed use $`i=\max(1,\lceil a/\log_2 u\rceil)`$, which is at most $`k`$. For $`i>1`$ one has $`2^a>u^{i-1}\ge T^{i-1}`$, giving $`3^b\le T^{k+1-i}\le v^{k+1-i}`$. For $`i=1`$ the three-part is at most $`Y\le v^k`$.

The first $`k`$ arm parameters lie between $`W=Y^{1+1/k}`$ and $`3^{k+1}W`$. For $`n>2`$ the extra arm never enters $`I`$. Its smallest and largest indices among the long arms give all prime powers in $`L_I`$. When there are at least two indices, the gcd of those two extreme arm parameters is divisible by $`n`$. Thus $`L_I\le (3^{k+1}W)^2/n`$. For a single index the same bound follows from $`n\le D_i`$. In particular,
```math
             b_I\le k\,3^{2k+2}W/n.                                    \tag{ST5}
```
Any contributing prime $`p\nmid6`$ satisfies $`p\le b_I`$ by ST3. If its trace degree is at most $`s`$, then $`n-1\le p^s`$. Combined with ST5 this gives $`n^{1+1/s}\le 2k\,3^{2k+2}W`$ for $`n>2`$, proving ST1. This is simultaneous for every included period and all primes dividing the Salem resultant.

## The Salem factor and its measure ceiling

Deleting the central vertex produces disjoint paths whose adjacency spectra are strictly in $`(-2,2)`$. By interlacing, the adjacency matrix of the tree has at most one eigenvalue above two, and by bipartiteness its negative has the same multiplicity. All its eigenvalues are real. The substitution in ST2 therefore allows at most one exterior root of $`C`$, which must be a positive real number. There is one for all sufficiently large $`Y`$, since $`C(1)/\prod_i D_i=2-h+\sum_i 1/D_i<0`$. Denote it by $`\beta`$.

The monic irreducible factor of $`\beta`$ has constant term of absolute value one. The product of its conjugate moduli forces it to contain the unique interior root $`\beta^{-1}`$. The remaining conjugates have modulus one, and the factor is reciprocal. Every other irreducible factor is cyclotomic by Kronecker's theorem. The degree bound follows from $`d_Y\le N\le C_k W`$.

At $`x>1`$ each summand $`x F_{D_i-1}(x)/F_{D_i}(x)=(x^{D_i}-x)/(x^{D_i}-1)`$ is less than one and tends to one as a long arm grows. For $`k\ge3`$, ST2 gives $`\beta<k-1`$, and at any fixed $`1<x<k-1`$ the quotient $`C(x)/\prod F_{D_i}(x)`$ tends to $`x+1-k<0`$. Thus $`\beta\to k-1`$. For $`k=2`$ the fixed arm contributes $`x/(x+1)`$, giving the limiting equation $`x+1=2+x/(x+1)`$ and the strict upper bound by its positive root. These strict bounds and limits imply $`d_Y\to\infty`$ by Northcott finiteness. Hence the noncyclotomic factor has degree at least four eventually and is Salem. Its unique exterior conjugate rules out a torsion ratio between two distinct roots by conjugating the first root to $`\beta`$.

## Prescribing the whole primitive norm at one period

Let $`n=2^a3^b`$ with $`a\ge3,\ b\ge2`$, and let $`c>1`$ be any integer coprime to six. There is an irreducible Salem polynomial $`H`$ of degree at most $`(c-1)n+1`$ and measure less than $`(1+\sqrt5)/2`$ such that
```math
 |\mathrm{Res}(H,\Phi_n)|=c^{\varphi(n)},\qquad
 A_n=\frac{\varphi(n)}2\log c_{\rm sc},\qquad
 c_{\rm sc}=\prod_{\substack{p\mid c\\p\equiv\pm1\bmod n}}p^{v_p(c)}.
                                                                    \tag{ST6}
```
The maximal modulus obtained by a single scalar trace at the primes away from six is exactly $`c_{\rm sc}`$. Thus a prescribed set of primes can carry the whole primitive norm, with a freely chosen common depth at each prime across all the primitive traces.

Use ST2 for the three arm parameters $`n,(c-1)n,2`$ and let $`V=C/F_n`$. Both long-arm path polynomials are divisible by $`F_n`$, so this quotient is integral of degree $`(c-1)n+1`$. At a primitive $`n`$th root $`z`$ the quotient $`F_{(c-1)n}/F_n`$ evaluates to $`c-1`$ by its geometric series. The two surviving edge terms therefore give
```math
                         V(z)=c(1+z).                                  \tag{ST7}
```
The factor $`1+z`$ is a unit since $`\Phi_n(X)=X^{n/3}-X^{n/6}+1`$ takes the value one at minus one. The star has a unique noncyclotomic factor by the interlacing proof. Its exterior root is strictly below the golden ratio by the two-long-arm estimate. It exceeds one because $`2-3+1/n+1/((c-1)n)+1/2<0`$. A real quadratic reciprocal integer unit greater than one is at least $`(3+\sqrt5)/2`$, so this factor already has degree at least four. As $`n`$ grows, its measure tends to the golden ratio uniformly in $`c`$ because both long-arm parameters are at least $`n`$.

Fix $`p\mid c`$. If a cyclotomic factor $`\Phi_m`$ of $`V`$ had resultant divisible by $`p`$ with $`\Phi_n`$, their reductions would share a root. Since $`p\nmid n`$, the prime-to-$`p`$ part of $`m`$ would be $`n`$. The case $`m=n`$ is excluded by ST7. Write $`m=np^j`$ with $`j\ge1`$, choose a primitive $`m`$th root $`z'`$ and set $`w=(z')^n`$. Both $`w`$ and $`w^{c-1}`$ differ from one, as $`p\mid c`$. Divide ST2 by its three path factors, all nonzero at $`z'`$, and set
```math
                      A=(w-1)^{-1}+(w^{c-1}-1)^{-1}.
```
The two long-arm quotients sum to $`2+(1-z')A`$, and the short-arm quotient is $`z'/(z'+1)`$. If $`C(z')=0`$, clearing $`z'+1`$ gives
```math
                        (1+A)((z')^2-1)-z'=0 .
```
This is a nonzero polynomial of degree at most two over $`\mathbb Q(w)`$, since the linear coefficient is minus one. But $`[\mathbb Q(z'):\mathbb Q(w)]=\varphi(n)>2`$ by coprimality. This excludes every cyclotomic factor consuming any $`p\mid c`$. The argument uses the same reduction-of-order fact as the classical cyclotomic resultant formula. [Cyclotomic resultants](https://doi.org/10.5486/pmd.1997.1721).

It follows from ST7 that $`H(z)`$ has precisely the valuation of $`c`$ at every prime above $`p\mid c`$. At every other prime it is a unit. Consequently $`H(z)/c`$ is a global unit in $`\mathbb Z[z]`$, giving the canonical residue ring $`\mathbb Z[z]/H(z)\mathbb Z[z]\simeq(\mathbb Z/c\mathbb Z)[X]/(\Phi_n)`$. In particular $`\deg H\ge\varphi(n)`$ by reduction modulo any prime dividing $`c`$. Taking the norm proves the first identity in ST6. If $`p\equiv\pm1\bmod n`$, all $`\varphi(n)/2`$ primitive traces split into distinct lifts in $`\mathbb Z_p`$. The valuation at each is $`v_p(c)`$ since $`H(X)=X^{\deg H/2}Q(X+X^{-1})`$ and $`X`$ is a unit. At a prime of higher trace degree there is no scalar primitive trace. Taking the sum of valuations and then separately their maximum proves the remaining claims.

For $`c=5`$, the primitive norm is $`5^{n/3}`$ and its sole prime has trace degree **exactly $`n/12`$**. Indeed $`5^j`$ is one modulo four, excluding the negative sign. The orders at $`2^a`$ and $`3^b`$ are $`2^{a-2}`$ and $`2\cdot3^{b-1}`$: for even $`j`$, $`v_2(5^j-1)=2+v_2(j)`$ and $`v_3(5^j-1)=1+v_3(j)`$ by lifting the exponent, with odd $`j`$ ineligible modulo three. The least common multiple is $`n/12`$. Thus the entire residue ring is a product of exactly four copies of $`\mathbb F_{5^{n/12}}`$, by factorization of $`\Phi_n`$ over the finite field. In particular an exponentially large primitive norm and a primitive prime ideal coexist with complete scalar vanishing in this bounded-measure family. Conversely, choosing $`c`$ supported on primes congruent to one modulo $`n`$ makes the ratio $`A_n/\log c_{\rm sc}`$ exactly $`\varphi(n)/2`$. These are single-period statements with a polynomial varying with the period.

## One Salem polynomial prescribing all the divisor periods

Fix $`M=2^{a_0}3^{b_0}`$, with $`a_0\ge3,\ b_0\ge2`$, and use arm parameters $`M,(c-1)M,2`$ in ST6. Then **the same Salem factor** gives all of ST6 at every $`n\mid M`$ divisible by $`72`$. Indeed the geometric-series evaluation ST7 works at every nontrivial $`M`$th root. In the exclusion of order $`np^j`$, use $`w=(z')^M`$. It has exact order $`p^j`$ since $`n\mid M`$ and $`p\nmid M`$. The field degree is again $`\varphi(n)>2`$, giving the same quadratic contradiction.

Let $`F`$ be the product of $`\Phi_n`$ over these divisors. The combined residue ring has the exact presentation
```math
 \mathbb Z[X]/(H,F)\simeq(\mathbb Z/c\mathbb Z)[X]/(F),\qquad
 \deg F=(2^{a_0}-4)(3^{b_0}-3)\le\deg H\le(c-1)M+1 .                 \tag{ST8}
```
For each $`p^u\mid c`$ with $`u=v_p(c)`$, the equality of ideals at each period gives $`H\equiv0\bmod(p^u,\Phi_n)`$. The different $`\Phi_n`$ divide $`X^M-1`$ and their reductions modulo $`p`$ are pairwise coprime by separability. They are comaximal also modulo $`p^u`$, by lifting a Bézout identity and inverting a nilpotent correction. Chinese remaindering, first across periods and then across the prime powers of $`c`$, gives $`F\mid H\bmod c`$. Thus the left ring surjects onto the right. Their orders both equal $`c^{\deg F}`$ by multiplicativity of the resultant and ST6. Reduction modulo any $`p\mid c`$ implies the degree bound; summing the totients over the rectangle gives the displayed degree.

For $`c=5`$ this puts the entire residue ring over the single rational prime five while $`A_n=0`$ at every one of these periods. Choosing $`M=2^{\lfloor\log_2Y\rfloor}3^{\lfloor\log_3Y\rfloor}`$ includes every smooth multiple of $`72`$ at most $`Y`$, with $`\deg H\le4Y^2+1`$. Each such period contributes the nontrivial primitive order $`5^{n/3}`$. Schinzel's primitive-divisor theorem provides an ideal of exact order once the index exceeds its degree-dependent threshold. Even simultaneously for many periods, the presence of such ideals and large primitive norms is compatible here with zero logarithmic weight at scalar primes. [Schinzel, *Primitive divisors of the expression*](https://doi.org/10.1515/crll.1974.268-269.27).

[Exact checks of the star norms and the prescribed-prime examples](verify_star_cyclotomic_periods.gp).

A uniform positive lower bound for $`A_n/n`$ at periods exceeding the known degree-dependent threshold would imply the reciprocal Mahler gap by the asymptotic formula for each fixed polynomial. The star calculation identifies an earlier range where even existence of a primitive ideal with small trace degree fails. It leaves the weighted multiplicity at the larger periods unresolved. [Large-period asymptotic and threshold](trace-degrees-on-cycles-supported-on-two-and-three.md).
