# Two distinct rational-graph witnesses bound the primitive exponents

Two different four-term relations impose a restriction even when both are reciprocal. Fix $`\eta>0`$. Let $`P_1,P_2`$ be distinct primitive integer polynomials up to sign, each with four nonzero terms, least exponent zero and largest absolute coefficient at most $`C`$. If both are reciprocal up to sign and have a common nontorsion reciprocal root $`\alpha`$, write their exponents as $`0,a_i,b_i,a_i+b_i`$. Then
```math
 \frac{\max(a_1+b_1,a_2+b_2)}{\gcd(a_1,b_1,a_2,b_2)}
       \ll_\eta (1+\log C)^{3+\eta}.
```
In particular any Salem number admitting two distinct four-term hosts of coefficient bound $`C`$, reciprocal or otherwise, has degree $`O_\eta((1+\log C)^{3+\eta})`$. Thus a sufficiently high-degree Salem number for fixed $`C`$ has at most one such host, counting polynomials up to integer content, monomial shift and sign. This conclusion does not require that the common noncyclotomic factor be unique. The proof gives the following general bound for sections of rational curves.

## The two curves and their sections

For $`i=1,2`$ let $`R_i(U)=N_i(U)/D_i(U)`$ be rational functions over $`\mathbb Q`$ with coprime nonzero numerator and denominator, represented by primitive integral coefficient lists of height at most $`C`$ and ordinary degree at most $`L`$. Require that the nonzero orders of their zeros and poles in $`\mathbb C^\times`$ have greatest common divisor one, for each function separately. In particular both functions are nonmonomial. Take integers $`a_i,b_i`$ and consider the Laurent sections
```math
           F_i(T)=D_i(T^{a_i})\,T^{b_i}-N_i(T^{a_i}).
```
Assume both are nonzero and not associates in $`\mathbb Q[T^{\pm1}]`$. Suppose a nontorsion number $`\alpha\in\overline{\mathbb Q}^\times`$ is a root of both and $`g=\gcd(a_1,b_1,a_2,b_2)>0`$, taken positive. Define $`E=\max_i(|a_i|,|b_i|)/g`$. There is an effective constant depending only on $`L,\eta`$ such that
```math
                        E\ll_{L,\eta}(1+\log C)^{3+\eta}.
```
Here reciprocal conjugacy, integrality, and a nondegeneracy assumption on vanishing subsums are all unnecessary. The conclusion concerns the four original exponent parameters after division by their common content.

## Irreducibility after independent monomial substitutions

For one of the functions write $`F(U,V)=D(U)V-N(U)`$. Its graph in the two-dimensional torus contains no positive-dimensional torus coset. Otherwise the irreducible graph would itself be a coset, so $`U^p R(U)^q`$ would be constant for a nonzero integer pair $`(p,q)`$. A zero or pole at a nonzero finite point forces $`q=0`$, and then $`p=0`$ as well.

For every positive integer $`m`$, the Laurent polynomial $`F(X^m,Y^m)`$ is absolutely irreducible. Over $`\mathbb C(X)`$ its monic form is $`Y^m-R(X^m)`$. For any prime $`p\mid m`$ at least one zero or pole of $`R`$ in $`\mathbb C^\times`$ has order prime to $`p`$. Its preimages under $`X\mapsto X^m`$ have the same order in the divisor of $`R(X^m)`$, so this rational function is not a $`p`$th power. The binomial irreducibility criterion over a field containing all roots of unity now applies. Equivalently, if adjoining a chosen $`m`$th root had degree $`h<m`$, its Galois group would be a subgroup of order $`h`$ of the $`m`$th roots of unity. The chosen root raised to $`h`$ would belong to $`\mathbb C(X)`$, making $`R(X^m)`$ a $`p`$th power for some $`p\mid m/h`$. Finally $`D(X^m)`$ and $`N(X^m)`$ are coprime, so Gauss's lemma gives the Laurent polynomial assertion.

It follows that $`F`$ also stays absolutely irreducible on substituting any two linearly independent monomials of a torus. In a saturated rank-two lattice, an integer matrix for these monomials is invertible over $`\mathbb Q`$. A second monomial map, from its adjugate with a possible sign, composes with it to a power map in both coordinates. Any two nonunit Laurent factors would remain nonunits under this injective substitution, contradicting the result for the power map. Split off any unused lattice coordinates as independent Laurent variables. This is the step where the zero and pole multiplicities matter.

## Descent on a common subtorus

Work in $`\mathbb G_m^4`$ with two graph equations on the first and last pair of coordinates. The normalized exponent vector $`(a_1,b_1,a_2,b_2)/g`$ specifies an injective one-parameter subtorus, and its value at the nontorsion parameter $`\beta=\alpha^g`$ lies on both graphs. Retain both equations when passing to connected subtori containing the curve. In torus coordinates at any node, the two pairs of characters jointly generate the character lattice since the original four coordinates restrict surjectively to a subtorus. Each restricted equation is nonzero and nonunit at the level of Laurent polynomials because its one-parameter section is nonzero and has the given root.

Every positive-dimensional coset through the point lying in both zero sets would project to a coset inside each original graph. Both projections must be points by the first graph property, so the translating subtorus would annihilate all four restricted characters. They span the character lattice, making the translating subtorus trivial. Thus the point is outside every positive-dimensional coset contained in any common irreducible component.

In dimension $`j\ge2`$ the two restricted equations have no common geometric hypersurface component. A row whose two monomials have rank two is absolutely irreducible by the preceding argument, and has support of affine rank two since its rational function has a nonzero finite zero or pole. Two such rows could share a hypersurface only if they were associates. Their one-parameter sections would then also be associates, contrary to hypothesis. A rank-one row is a univariate polynomial in a character times a monomial. Its geometric factors all have segment support, and so cannot divide a rank-two row. Two rank-one rows must use independent directions if $`j\ge2`$, since their directions span the current character space. A rank-zero row would give a constant section and cannot occur.

Apply the quantitative rank-one intersection theorem to the two restricted equations in dimension $`j`$. Clearing monomials bounds their degrees by a constant at each node and their logarithmic coefficient heights by $`O_{L,\eta}(1+\log C)`$: monomial substitutions identify terms and use at most $`2(L+1)`$ original coefficients per row. The one-parameter cocharacter remains primitive, and its size is comparable to $`E`$ because the accumulated character maps come from finitely many injective integer matrices. For $`\epsilon=\eta/(3+\eta)`$ the theorem either bounds $`E^{(1-\epsilon)/(j-1)}\ll_{L,\eta}1+\log C`$, or puts the point in a torsion hypersurface with a nonzero character of bounded size. In the latter case the parameter is nontorsion, so the character annihilates the entire one-parameter curve. Restrict to the kernel of its primitive part, using a fixed integral coordinate change for each possible character. This yields only finitely many child matrices at the next smaller dimension, uniformly in the coefficients. In dimension one the normalized cocharacter is a generator, whose original coordinates are consequently bounded. The longest exponent in the first alternative is $`3/(1-\epsilon)=3+\eta`$, proving the bound. [Amoroso, Sombra and Zannier, Theorem 2.3 and Remark 2.4](https://arxiv.org/pdf/1412.8059#page=5).

## Four-term witnesses and their measures

A reciprocal or antireciprocal polynomial with four distinct terms has the form
```math
       A+B T^a+\delta T^b(B+A T^a),\qquad 0\lt a\lt b,\quad\delta=\pm1.
```
If $`|A|=|B|`$, it splits into binomials with torsion roots only. Otherwise its two-variable equation is a graph with one simple zero and one simple pole in $`\mathbb C^\times`$, distinct from one another. The general theorem with $`L=1`$ gives the joint-width bound. The same conclusion holds for two arbitrary four-corner rows $`A_i+B_iT^{a_i}+C_iT^{b_i}+D_iT^{a_i+b_i}`$ with nonzero coefficients and $`A_iD_i\ne B_iC_i`$, provided their actual sections are nonassociate.

The root $`\beta=\alpha^g`$ has degree at most the width of either normalized nonzero section, thus $`O_{L,\eta}((1+\log C)^{3+\eta})`$. If $`\alpha`$ is Salem, its positive powers preserve its degree: all conjugate-power fibers have equal cardinality, and the fiber of the unique expanding conjugate power has size one. If either original four-term host is nonreciprocal up to sign, the single-host estimate already gives the stronger degree bound with exponent $`2+\eta`$ for a Salem factor. These facts give the stated uniqueness at large degree. [Nonreciprocal four-term host bound](a-degree-bound-in-the-coefficient-height-for-reciprocal-factors-of-quadrinomials.md).

For unrestricted signatures the common-root result gives a Mahler-measure gap without bounding $`g`$. Put $`K=\mathbb Q(\beta)`$ and $`u=N_{\mathbb Q(\alpha)/K}(\alpha)`$. Then $`u^g=\beta^{[\mathbb Q(\alpha):K]}`$, whence
```math
         \log M(\alpha)=[K:\mathbb Q]h(u)
                       =[K:\mathbb Q(u)]\log M(u).
```
The element $`u`$ is nontorsion. For fixed $`L,C`$ its degree is bounded and its height is bounded above by the logarithmic measure of the actual host, itself at most $`\log(2(L+1)C)`$ by multiplicativity and the coefficient length. Northcott gives finitely many possible values for $`\log M(\alpha)`$. For varying $`C`$, Dobrowolski applied to $`u`$ and the degree estimate show that any hypothetical sequence with $`m=\log M(\alpha)\to0`$ and two distinct four-term witnesses for reciprocal units requires $`\log\log C\gg m^{-1/3}\log(1/m)`$. The implied constant is absolute for the four-term assertion. [Degree-to-measure estimate](a-degree-bound-in-the-coefficient-height-for-reciprocal-factors-of-quadrinomials.md#consequences-for-mahler-measure).

## Single-graph tests independent of coefficient size

There are two elementary exceptions one can decide even when the coefficients are unbounded. Assume $`a,b>0`$, put $`g=(a,b)`$, and let $`\alpha`$ be a nontorsion root of $`D(T^a)T^b-N(T^a)`$ where $`R=N/D`$ is nonmonomial of degree at most $`L`$. Write $`U=\alpha^a`$ and $`V=\alpha^b=R(U)`$. Both are nonzero and $`D(U)\ne0`$. Bézout's identity gives $`\mathbb Q(\alpha^g)=\mathbb Q(U,V)=\mathbb Q(U)`$.

If $`\alpha`$ is conjugate to its inverse, then $`R(U)R(U^{-1})=1`$. Unless this holds identically as a rational-function equation, $`U`$ is a zero of the nonzero polynomial obtained by clearing $`X^{-L}`$ from $`N(X)N(X^{-1})-D(X)D(X^{-1})`$, of degree at most $`2L`$. Thus a Salem root of degree greater than $`2L`$ forces the **whole rational function** to commute with inversion.

Independently, if $`\alpha`$ is a multiple root of the section, differentiation gives $`bR(U)=aU R'(U)`$. Therefore $`U`$ is a zero of
```math
              bND-aX(N'D-ND').
```
This polynomial has degree at most $`2L`$ and is nonzero, since the logarithmic derivative of a rational function with a zero or pole in $`\mathbb C^\times`$ cannot be a constant multiple of $`1/X`$. Hence $`\deg(\alpha^g)\le2L`$ for every multiple root. In particular every genuine Salem root of a nondegenerate four-corner graph with $`L=1`$ is simple, even with arbitrary rational coefficients. For two nonproportional functions on the very same pair of powers one can likewise use $`N_1D_2-N_2D_1`$ to bound $`\deg(\alpha^g)`$ by the sum of the two degrees.

## Five terms on two parallel rows

There is a coefficient-independent application when the two sides of a five-term relation consist of a trinomial and a binomial. Let
```math
     P(U)=p_0+p_1U^j+p_2U^k,\qquad B(U)=q_0+q_1U^l,
     \qquad 0\lt j\lt k,\quad l>0
```
with all coefficients nonzero rationals. Suppose a Salem number $`\alpha`$ satisfies $`P(\alpha^a)+\alpha^bB(\alpha^a)=0`$ with $`a>0`$. Common polynomial factors of the two rows cause no difficulty here: at the Salem point a zero of the binomial would give a rational power, impossible by reciprocity. Put $`h=\gcd(j,k,l)`$ and replace $`U`$ by the coordinate $`\alpha^{ah}`$, dividing the three indices by $`h`$. If $`\deg\alpha>2\max(k,l)/h`$ with the original indices, the inversion identity of the previous section forces
```math
                     P(U)P(U^{-1})=B(U)B(U^{-1})
```
identically. Indeed the power $`\alpha^{ah}`$ has full Salem degree, and clearing Laurent denominators gives a polynomial of degree at most the displayed threshold.

The largest positive frequencies give $`k=l`$ and $`p_0p_2=q_0q_1`$. If $`j\ne k-j`$, both frequencies occur in the trinomial product with nonzero coefficients and are absent from the binomial product. Thus $`k=l=2j`$ and $`p_2=-p_0`$ from the vanishing middle frequency. The constant term then gives $`p_1^2=(q_0+q_1)^2`$. Write $`p_1=\delta(q_0+q_1)`$, $`\delta=\pm1`$, $`s=p_0/q_0`$, and $`V=U^j`$ with the original coordinates. Since $`q_1=-s^2q_0`$, the complete polynomial factors as
```math
       P(U)+Y B(U)=q_0(1-\delta sV)
                          \big(s+\delta V+Y(1+\delta sV)\big).
```
The first factor cannot vanish at the Salem point because a nonzero power would be rational. The second is exactly a reciprocal or antireciprocal four-term relation after inserting the two powers. If two specialized terms coincide, the resulting section has fewer terms. This proves a converse to disguising a reciprocal quadrinomial by a fifth term for all these supports with bounded normalized row widths and sufficiently large Salem degree. The separation exponent $`b`$ and all coefficient sizes are unrestricted. [Five-term disguise of a reciprocal quadrinomial](reciprocal-factors-in-finite-rank-torus-models-of-sparse-polynomials.md#finite-measures-for-four-terms-and-the-fifth-term-threshold).

## Removing common multiplicities from a rational function

There is an exact alternative for two arbitrary nonmonomial rational functions of bounded degree, allowing a common divisor in their zero and pole multiplicities. For each row let $`h_i`$ be the positive gcd of those multiplicities away from zero and infinity, and put $`s_i=\mathop{\mathrm{ord}}_0(R_i)`$. Factor over $`\mathbb Q`$ to write
```math
             R_i(U)=c_i\,U^{s_i}S_i(U)^{h_i},\qquad c_i\in\mathbb Q^\times,
```
where $`S_i`$ has multiplicity gcd one away from zero and infinity. One obtains this by taking the primitive rational irreducible factors of the numerator and denominator and dividing their exponents by $`h_i`$ after removing powers of $`U`$. Both $`h_i`$ and $`|s_i|`$ are bounded by $`L`$. The logarithmic coefficient heights of the reduced functions and constants are $`O_L(1+\log C)`$ by the fixed-degree factor bound (or by the ordinary coefficient bound in terms of Mahler measure).

Set $`K=\mathop{\mathrm{lcm}}(h_1,h_2)`$ and choose $`z^K=\alpha`$. For each row some choice of $`\xi_i^{h_i}=c_i`$ satisfies
```math
            z^{K(b_i-s_i a_i)/h_i}=\xi_i S_i(z^{K a_i}).
```
Clear denominators in the two resulting sections, keeping Laurent monomial units immaterial. **Either these sections are associates for the chosen branches, or the original primitive joint width satisfies the same bound $`E\ll_{L,\eta}(1+\log C)^{3+\eta}`$.** Indeed the field generated by the two $`\xi_i`$ has degree at most $`h_1h_2`$, and their heights are $`h_{\rm abs}(c_i)/h_i`$. The quantitative theorem allows a number field of this bounded degree, and the geometric irreducibility and coset arguments apply over its algebraic closure. The reduced sections are nonzero: if $`a_i\ne0`$ a nonmonomial rational function of a nonconstant monomial cannot agree identically with a monomial; when $`a_i=0`$ the original nonzero section having a root forces $`b_i\ne0`$ and finite nonzero function value at one. Writing $`a_i'=K a_i`$ and $`b_i'=K(b_i-s_i a_i)/h_i`$, their joint gcd divides $`K g`$, since $`K b_i=h_i b_i'+s_i a_i'`$. Thus a bound for the normalized new exponents bounds the normalized original exponents up to a constant depending only on $`L`$.

Consequently, at large Salem degree, a second equation of this bounded complexity must reproduce the exact same univariate Laurent polynomial after this finite extraction of powers, up to a scalar and monomial. The alternative includes the squaring example below, where the branches agreeing at the shared Salem root give identical reduced equations.

## Why the graph condition is needed

Let $`R(U)=(2U-1)/(U-2)`$. The two graph sections $`T^b=R(T)`$ and $`T^{2b}=R(T)^2`$ give distinct Laurent polynomials after clearing denominators, with a common Salem root $`\tau_b\in(2,5/2)`$ for every $`b\ge3`$. The second equation has all its nonzero finite divisor multiplicities even. Its section factors as a difference of squares, and the first section is one of its factors. The coefficient bounds and rational-function degrees stay fixed while the primitive joint exponent width grows without bound. The nontorsion common roots have unbounded degree. [The five-term Salem construction](reciprocal-factors-in-finite-rank-torus-models-of-sparse-polynomials.md#finite-measures-for-four-terms-and-the-fifth-term-threshold).

The general even-degree reduction allows signed witnesses with arbitrarily many terms. It supplies neither a second four-term presentation nor a common bounded-degree rational-graph presentation for an arbitrary small-measure reciprocal polynomial. [Signed witnesses for the full problem](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md).

The low-degree exception occurs explicitly. The Salem polynomial $`H=X^4-X^3-X^2-X+1`$ divides both $`(1-X)H=1-2X+2X^4-X^5`$ and $`(1+X)H=1-2X^2-2X^3+X^5`$. The [exact verifier](verify_sparse_end_gap_bounds.gp) checks these and two other four-term hosts of the same root, including simplicity, and the recovery of primitive branches after power extraction.
