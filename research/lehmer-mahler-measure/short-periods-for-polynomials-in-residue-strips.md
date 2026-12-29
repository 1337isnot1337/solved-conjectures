# Exponential cyclic resultants for polynomials in a strip of residue classes

Let $`P(T)=Q(T^a,T^b)`$ be an irreducible integral Laurent polynomial with a nonzero root which is not a root of unity. Here $`a,b`$ are coprime positive integers. After multiplication by a Laurent monomial write
```math
 Q(X,Y)=\sum_{j=0}^r A_j(X)Y^j,\qquad A_0A_r\ne0,\quad r\ge1.
```
Let $`w`$ be the difference of the largest and smallest horizontal exponents in the support of $`Q`$, and let $`K`$ be its number of nonzero monomials. All logarithmic Mahler measures below use probability Haar measure. Suppose $`a>r`$ or $`b>w`$. Put
```math
 \delta=\min(1,r/a,w/b),\qquad
 D(r)=\frac{(\log\log(5r))^3}{(\log(2r))^4}.
```
There are absolute effective constants $`c,C>0`$ such that
```math
 h(P)\ \ge
 \max\!\left(\frac{\log 2}{r(8r+1)},cD(r)\right)
 -CK\delta\log(2K/\delta).                                          \tag{RS1}
```
The error is zero when $`w=0`$. The bounds allow both end coefficients $`A_0,A_r`$ to vary, with unrestricted integer coefficients on every layer.

In particular, for fixed $`r`$ and $`K\delta\log(2K/\delta)\to0`$, every such sequence has an absolute positive lower bound depending only on $`r`$. For any $`\beta>0`$ there is a period $`s\le C_{r,\beta}\deg P`$ with $`|\mathrm{Res}(P,T^s-1)|\ge e^{\beta\deg P}`$, for all sufficiently late members. The degree and resultant here use the ordinary polynomial obtained by removing monomial factors. If $`r`$ varies and the error is $`o(D(r))`$, there is such a period by $`C_\beta\deg P(1+D(r)^{-1})`$. These conclusions follow from the degree-uniform mean (DA1), taking its averaging interval to begin at a sufficiently large multiple of $`\deg P(1+1/h(P))`$. [Degree-uniform short cyclic resultants](degree-uniform-average-of-cyclic-resultants.md#the-period-of-the-first-exponential-count).

The exponents on layer $`j`$ are $`bj`$ modulo $`a`$. For fixed $`r`$ the criterion includes arbitrarily many coefficients when $`K\log(2Ka)=o(a)`$, with unrestricted horizontal width. It also includes $`w=o(\sqrt{b/\log(2b)})`$ for fixed $`r`$, since $`K\le(r+1)(w+1)`$. Neither reciprocity nor a restriction on the number of exterior roots enters the proof. A hypothetical sequence of reciprocal units with measures tending to one must evade every such presentation with bounded $`r`$ and vanishing error. The argument supplies no presentation for an arbitrary minimal polynomial. Earlier strip estimates treat the specific family with two exterior monomials and a single middle Laurent coefficient. Dobrowolski's sparse-polynomial bound applies when the total number of monomials is bounded. [Widening reciprocal blocks](a-uniform-gap-for-widening-reciprocal-blocks.md) and [Dobrowolski, *Mahler's measure of a polynomial in terms of the number of its monomials*](https://doi.org/10.4064/aa123-3-1).

## An elementary arithmetic certificate for the torus measure

The exponent map $`(i,j)\mapsto ai+bj`$ is injective on the support rectangle. A collision would have difference $`k(b,-a)`$ for a nonzero integer $`k`$. Coordinate widths add under multiplication of Laurent polynomials, by taking leading and trailing coefficients in that coordinate. Thus the same injectivity holds on the rectangle of every factor, after translation. Each nonmonomial factor specializes to a nonmonomial, so irreducibility of $`P`$ implies that of $`Q`$ in the Laurent ring. In particular $`Q`$ is primitive as a polynomial in $`Y`$ over $`\mathbb Q[X^{\pm1}]`$.

Take a prime $`4r<p<8r`$ by Bertrand's postulate. Let $`A=A_r`$, and write $`\beta_i(X)`$ for the $`r`$ roots over an algebraic closure of $`\mathbb Q(X)`$, with multiplicities. For $`j\ge1`$ define
```math
 s_j(X)=\sum_i\beta_i(X)^j,\qquad N_j(X)=A(X)^j s_j(X).
```
The rescaled roots $`A\beta_i`$ satisfy the monic integral Laurent polynomial $`A^{r-1}Q(X,Y/A)`$. Their power sums $`N_j`$ are integral Laurent polynomials. Newton sums and Frobenius in characteristic $`p`$ give $`N_{jp}(X)\equiv N_j(X)^p\equiv N_j(X^p)\pmod p`$. Hence
```math
 D_j(X)=N_{jp}(X)A(X^p)^j-N_j(X^p)A(X)^{jp}
 \ \in\ p\mathbb Z[X^{\pm1}].
```
At least one $`D_j`$ for $`1\le j\le r`$ is nonzero. Otherwise the first $`r`$ Newton sums, in characteristic zero, identify the multisets $`\{\beta_i(X)^p\}`$ and $`\{\beta_i(X^p)\}`$. Then $`Q(X,Y)`$ divides $`Q(X^p,Y^p)`$ over $`\mathbb Q(X)`$, hence in the Laurent polynomial ring by primitivity. Specialization gives $`P(T)\mid P(T^p)`$. Every nonzero root of $`P`$ would have finite forward orbit under powering by $`p`$, contradicting the hypothesis.

At a point $`x`$ of the unit circle with $`A(x)\ne0`$ put $`g(x)=\log|A(x)|+\sum_i\log^+|\beta_i(x)|`$. Jensen gives $`\int g=h(Q)`$. Both $`|A(x)|^j`$ and $`|N_j(x)|/r`$ are at most $`\exp(jg(x))`$, including where $`g(x)<0`$. For a nonzero $`D_j`$ the integral polynomial $`D_j/p`$ has nonnegative logarithmic measure. Thus
```math
 \log p\le h(D_j)\le\log(2r)+j(p+1)h(Q).
```
This gives the first term in (RS1) before specialization.

## Relative heights improve the dependence on the strip width

Keep the same $`p`$. The Laurent polynomial
```math
 E(X)=\mathrm{Res}_Y\bigl(Q(X,Y),Q(X^p,Y^p)\bigr)
```
is nonzero. If it vanished, irreducibility and primitivity would give the divisibility already excluded. For a prime $`q\ne p`$ sufficiently large, a primitive $`q`$th root $`\xi`$ avoids the zeros of $`EA_0A_r`$. Over $`L=\mathbb Q(\xi)`$, every root of $`Q(\xi,Y)`$ therefore is nonzero and has degree at most $`r`$. A torsion root $`\beta`$ of order divisible by $`p`$ would give $`[L(\beta):L]\ge p-1>r`$, using the coprime cyclotomic conductors. For torsion order coprime to $`p`$, simultaneous $`p`$th powering is an automorphism on the cyclotomic field generated by $`\xi,\beta`$. It gives $`Q(\xi^p,\beta^p)=0`$ and hence $`E(\xi)=0`$. Thus every root in this specialization is nontorsion.

Factor the fiber into its distinct irreducible factors over $`L`$, with representatives $`\beta_j`$, degrees $`d_j`$ and multiplicities $`e_j`$. Its mean vertical measure over all embeddings of $`L`$ satisfies
```math
 \frac1{[L:\mathbb Q]}\sum_\sigma g(\sigma\xi)
 \ \ge\ \sum_j e_j d_j h_{\rm Weil}(\beta_j).
```
Indeed take a finite splitting field, with place weights normalized for the absolute height. At every finite place the product of the absolute value of the leading coefficient and the factors $`\max(1,|\beta_i|_v)`$ equals the maximum coefficient absolute value by the nonarchimedean Gauss norm. This maximum is at most one, since evaluation of an integral Laurent polynomial at a root of unity is integral. Summing at the infinite places and using the product formula for the leading coefficient gives the inequality. It includes nonintegral roots.

Amoroso and Delsinne's unconditional relative height bound over an abelian extension of $`\mathbb Q`$ gives $`d_j h_{\rm Weil}(\beta_j)\ge c D(d_j)`$. The minimum of $`D(d)`$ for $`1\le d\le r`$ is at least an absolute multiple of $`D(r)`$, by eventual monotonic decrease and positivity at each bounded index. Hence the orbit mean is at least $`c'D(r)`$. [Amoroso and Delsinne, Theorem 1.3](https://amoroso.users.lmno.cnrs.fr/files-height/CRM.pdf).

More generally let $`q\ge2`$ be any integer coprime to $`p`$ with $`\varphi(q)>(2pr+2)w`$. Translate the horizontal support into $`[0,w]`$. The two polynomials in the resultant have respective bidegrees at most $`(w,r),(pw,pr)`$, so $`\deg(EA_0A_r)\le(2pr+2)w`$ by the resultant's homogeneity in each coefficient list. The cyclotomic polynomial $`\Phi_q`$ has degree $`\varphi(q)`$ and cannot divide this nonzero product. The same coprime-conductor argument applies and gives a finite arithmetic conclusion for every such order. The integer polynomial
```math
 J_q(Y)=\mathrm{Res}_X(\Phi_q(X),Q(X,Y))
```
has degree $`r\varphi(q)`$, no zero or root of unity, and $`h(J_q)\ge c'\varphi(q)D(r)`$.

The coefficient polynomials share no complex nonzero zero since they are primitive in the one horizontal variable. The vertical measure $`g(x)=h_Y(Q(x,Y))`$ extends continuously over vanishing leading coefficients. One way to see this is to homogenize a one-variable polynomial of degree at most $`r`$ and factor into normalized projective linear forms. Its Mahler measure in multiplicative units is the modulus of the scalar factor times the product of the maximum norm of each linear factor's two coefficients, which is continuous and positive off the zero polynomial. Returning to primes $`q`$, the embeddings of $`\xi`$ give the grid of nonidentity $`q`$th roots. Their means therefore converge to $`\int g=h(Q)`$. This proves the second term in (RS1) before specialization.

## An explicit period from a finite cyclotomic fiber

For every $`q\ge2`$ coprime to $`p`$ with $`\varphi(q)>(2pr+2)w`$, put $`d=r\varphi(q)`$ and $`H_q=h(J_q)`$. The actual period $`aq`$ satisfies
```math
 \log|\mathrm{Res}(P,T^{aq}-1)|
 \ge aH_q-Cd^3(1+H_q)\log(2d)\log(2aq)-d\log q.                    \tag{RS2}
```
This period is specified by the exponents before inspecting any resultant of $`P`$.

Separate the grid $`T^{aq}=1`$ according to $`T^a=\xi`$. The slices with $`\xi`$ of order properly dividing $`q`$ contribute the absolute value of the nonzero integer resultant of $`P`$ with $`(T^{aq}-1)/\Phi_q(T^a)`$. For each primitive $`q`$th root $`\xi`$, the $`a`$ preimages have their $`b`$th powers running bijectively over $`y^a=\xi^b`$, by $`\gcd(a,b)=1`$. The product of polynomial moduli in this slice is
```math
 |A_r(\xi)|^a\prod_{Q(\xi,\beta)=0}|\beta^a-\xi^b|.
```
For each root write $`z=\beta`$ when $`|\beta|\le1`$ and $`z=\beta^{-1}`$ otherwise. Its factor after division by $`\max(1,|\beta|)^a`$ is $`|1-v|`$, with $`v=\xi^{-b}z^a`$ or $`v=\xi^b z^a`$, respectively. Since $`|v|\le1`$ and $`v^q=z^{aq}`$, it is at least $`|1-z^{aq}|/q`$. As $`\xi`$ ranges over primitive roots, these $`\beta`$ form the full root list of $`J_q`$. The logarithm of the whole contribution is therefore at least
```math
 aH_q-d\log q
 +\log|\mathrm{Res}(J_q,Y^{aq}-1)|-aqH_q .
```
The Baker–Wüstholz estimate (EB4) applied to the nontorsion integer polynomial $`J_q`$ gives (RS2). [Period estimate for arbitrary integral polynomials](periods-and-exterior-roots-of-reciprocal-end-blocks.md).

For example, fix $`r`$, take $`b\le a`$, $`w\ge2r`$, and choose the least prime $`q>(2pr+2)w+1`$. Then $`aw-br\le\deg P\le aw+br`$, so $`aq`$ lies between positive multiples of $`\deg P`$ depending only on $`r`$. Here $`q`$ is comparable to $`w`$ by Bertrand's postulate and $`H_q\ge c_r(q-1)`$. Consequently, along any sequence with
```math
 w^3\log(2w)\log(2aw)=o(a)
```
this prescribed period has $`\log|\mathrm{Res}(P,T^{aq}-1)|\ge c'_r aq`$ for all sufficiently late members. This uses all horizontal coefficients and allows arbitrary coefficient heights. It also works simultaneously for a positive proportion of integers $`q`$ in $`[W,2W]`$, where $`W=8(2pr+2)w`$ and $`w\to\infty`$. Use precisely the candidates coprime to $`p`$ with $`\varphi(q)/q\ge1/4`$. Their totients are comparable to $`w`$ and exceed the required degree. The interval mean of $`\varphi(q)/q`$ tends to $`1/\zeta(2)>3/5`$, by summing $`\varphi(q)/q=\sum_{d\mid q}\mu(d)/d`$ and bounding the rounding error by $`O(\log(2W)/W)`$. Since the ratio is at most one, the proportion with ratio at least $`1/4`$ is at least $`7/15-o(1)`$. Removing multiples of $`p\ge5`$ leaves at least $`4/15-o(1)`$. Every indicated $`aq`$ satisfies the exponential bound.

## Comparing the closed circle with the two-torus

Assume $`w>0`$; if $`w=0`$, removing a monomial gives a function of $`Y`$ alone and the measures agree. Write
```math
 B(x)=\left(\sum_{j=0}^r |A_j(x)|^2\right)^{1/2},\qquad
 f(x,y)=|Q(x,y)|/B(x)\le\sqrt{r+1}.
```
The mean of $`\log B`$ is the same on the two-torus and the circle $`(T^a,T^b)`$. Write $`U(t),V(t)`$ for the distribution functions of $`f`$ on these two spaces, respectively. Conditional on $`T^a=x`$, the second coordinate is uniform on a translate of the $`a`$-grid. For fixed $`x`$ the real trigonometric polynomial $`|Q(x,y)|^2-t^2B(x)^2`$ has degree at most $`r`$ in the second angle. Its nonpositive set consists of $`O(r)`$ intervals and points, including the entire circle in the identically zero case. The normalized grid count of each interval or point differs from its Haar measure by at most $`2/a`$. Conditioning in the other direction similarly gives degree $`w`$ in the first angle. Consequently
```math
 \sup_{t\ge0}|U(t)-V(t)|\le C\delta.
```

Let $`H`$ be the largest coefficient modulus of $`Q`$. Collision-freeness gives the same largest modulus and $`K`$ terms for $`P`$. Also $`B(x)\le KH`$. For $`0<t\le1/K`$, apply the one-variable sparse sublevel estimate with parameter $`1/2`$ to $`P`$ at threshold $`KHt`$. For the independent fiber at each $`x`$, its largest coefficient has modulus at least $`B(x)/\sqrt{r+1}`$ and, more precisely, at least $`B(x)/\sqrt K`$ since at most $`K`$ layers are occupied. The same sparse sublevel estimate applies to its at most $`K`$ nonzero terms. A monomial fiber has normalized modulus one. With $`\gamma=1/(2(K-1))`$, this gives
```math
 \max(U(t),V(t))\le 6K(Kt)^\gamma\qquad (0\lt t<1/K).
```
[Brunault, Guilloux, Mehrabdollahei and Pengo, Theorem 4.6](https://arxiv.org/pdf/2203.12259).

In fact $`f\le\sqrt K`$ by Cauchy–Schwarz. Both logarithms are integrable. Integrate the distribution difference against $`dt/t`$ on $`(0,\sqrt K)`$. Up to $`1/K`$ use the minimum of $`C\delta`$ and the power bound above, which costs at most $`C\delta(1+\log(2K/\delta))/\gamma`$. The remaining integral costs $`C\delta\log(2K)`$. This bounds $`|h(P)-h(Q)|`$ by the error in (RS1).

## A reciprocal example with both end coefficients nonconstant

Let $`u=2^t`$, $`t\ge1`$, $`a=u^4+u^3+u^2+u+1`$, $`n=4u^5`$ and $`s=u-1`$. For every nonempty subset $`S\subseteq\{1,\ldots,s\}`$ take
```math
 P_S(T)=T^n+1+2\sum_{k\in S}
 \left(T^{ak}+T^{ak+1}+T^{n-ak}+T^{n-ak-1}\right).
```
Since $`n`$ is a power of two, $`P_S(T+1)\equiv T^n\bmod 2`$. Its constant term is $`2+8|S|\equiv2\bmod4`$, so Eisenstein at two gives irreducibility. This even value at one exceeds two, whereas a nontrivial cyclotomic polynomial takes value one or a prime at one. Thus $`P_S`$ is the minimal polynomial of a nontorsion reciprocal unit.

Here $`n=4(u-1)a+4`$, so all the exponents belong to the four residue classes $`0,1,3,4\bmod a`$. Take $`b=1,r=4`$. The layers at zero and four both have multiple monomials, the width is $`w=4(u-1)`$, and $`K=2+4|S|\le 2+4s`$. The error in (RS1) tends to zero uniformly over all $`2^s-1`$ choices. Also $`w^3\log(2w)\log(2aw)=o(a)`$. The periods $`aq`$ selected by (RS2) depend only on $`t`$ and achieve an exponential count for every one of these polynomials simultaneously. Reciprocity alone leaves the signature undetermined.

## The same obstruction for every cyclotomic multiple

Let $`P`$ be a primitive irreducible nontorsion polynomial, with nonzero constant term. Normalize its exponent support by requiring the gcd of the differences between its exponents to be one. Every putative sequence with Mahler measures tending to one admits this normalization: if $`P(T)=S(T^g)`$ with $`g>1`$, then $`S`$ is irreducible, has the same Mahler measure by Haar invariance, and has smaller degree. This leaves a sequence of distinct normalized polynomials when the logarithmic measures are positive and tend to zero.

For **every** product $`C`$ of cyclotomic polynomials, with arbitrary multiplicities, suppose that up to a sign and a Laurent monomial
```math
                    P(T)C(T)=Q(T^a,T^b),\qquad a\ge2 .
```
Use the same coprimality and separation assumptions on $`a,b,r,w`$ as in (RS1). Then **(RS1) bounds $`h(P)`$ using the width and number of terms of the undivided multiple**. This permits choices of $`C`$ with unbounded degree and unbounded coefficients.

To prove this, factor $`Q`$ over the integral Laurent polynomial ring. A nonconstant irreducible horizontal factor $`S(X)`$ with a nontorsion nonzero root would give $`S(T^a)\mid P(T)C(T)`$ up to Laurent units. No root of $`S(T^a)`$ is torsion, since its $`a`$th power would be a torsion root of $`S`$. Thus $`S(T^a)`$ divides $`P`$, and by irreducibility it equals $`P`$ up to a rational scalar and a monomial. This contradicts the exponent normalization when $`a\ge2`$. It follows that some irreducible factor $`V(X,Y)`$ of positive vertical width has a specialization containing a nontorsion root. Indeed such a root of $`P`$ must come from some factor, and the horizontal factors cannot supply it.

The proof of both torus bounds above applies to this $`V`$. In the nonvanishing step, a divisibility $`V(X,Y)\mid V(X^p,Y^p)`$ would force the finite nonzero root set of $`V(T^a,T^b)`$ to be closed under $`p`$th powering, which is impossible in the presence of its nontorsion root. This argument works even when that univariate specialization is reducible. The vertical width of $`V`$ is at most $`r`$. After decreasing the absolute constant in the relative-height bound as needed, its two lower bounds are therefore at least those in (RS1). All other integral Laurent factors have nonnegative logarithmic Mahler measure, by successive applications of Jensen's formula to leading coefficients. Consequently $`h(Q)\ge h(V)`$. The distribution comparison for $`Q`$ and $`Q(T^a,T^b)`$ uses the coefficients of $`Q`$ itself, independent of its factorization. Finally $`h(Q(T^a,T^b))=h(P)`$ because $`h(C)=0`$. This proves the assertion.

In particular, after exponent normalization a sequence approaching measure one must evade the bounded-width, vanishing-error criterion **under all cyclotomic multipliers at once**. Whenever the resulting bound for $`h(P)`$ is positive, (DA1) applies to $`P`$ at its own degree. This gives an exponential cyclic resultant at a period of order $`\deg(P)(1+1/h(P))`$ or smaller even if $`C`$ has arbitrarily many torsion zeros.

## A bounded cyclotomic divisor and prescribed periods for the original polynomial

One can replace the arbitrary multiplier by a divisor $`C_0`$ of bounded degree. Let $`w_V,r_V`$ be the coordinate widths of the irreducible factor $`V`$ carrying $`P`$ in the preceding argument. Up to scalar and monomial normalization, its specialization is $`P C_0`$, where
```math
                         \deg C_0\ \le\ 24 w_V r_V\ \le\ 24wr.          \tag{RS3}
```
Indeed specialization gives this divisibility into $`P C`$ and contains the unique nontorsion irreducible factor $`P`$. Use primitive integral Laurent factors throughout so the remaining scalar is a unit, by primitivity of $`PC`$. The support rectangle of $`V`$ fits inside the original widths after translation. Its number of nonzero terms is bounded by $`(w_V+1)(r_V+1)`$. For fixed widths (RS3) leaves only finitely many possible multipliers since a cyclotomic polynomial of order $`d`$ has degree $`\varphi(d)\to\infty`$.

The number of distinct torsion points on $`V=0`$ is at most 22 times the area of its Newton polygon. The infinite alternative in the Beukers–Smyth theorem requires a geometric factor given by a monomial equal to a root of unity. Its Galois conjugate binomials have a product defined over the rationals up to Laurent units. Rational irreducibility would therefore make $`V`$ their product up to such units. Substitution into these equations gives only torsion roots or a constant or identically zero polynomial, inconsistent with $`V(T^a,T^b)`$ having a nontorsion root and being nonzero. The area is at most $`w_Vr_V`$, and $`T\mapsto(T^a,T^b)`$ is injective on the multiplicative group by coprimality. This bounds the number of distinct cyclotomic roots in the specialization. [Beukers and Smyth, *Cyclotomic points on curves*, main theorem](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7).

For multiplicities put $`\mathcal D=aX\partial_X+bY\partial_Y`$. The curves $`V`$ and $`\mathcal DV`$ have no common component in the algebraic torus. Otherwise rational irreducibility, by taking the Galois orbit of a common geometric factor, would give $`V\mid\mathcal DV`$. The support of the derivative lies in that of $`V`$, so width additivity in both variables forces the quotient to be a scalar times a monomial. Containment of the translated support rectangle forces this translation to be zero. Thus all monomials of $`V`$ would have the same exponent weight $`ai+bj`$, impossible for the present specialization. Both curves have bidegrees coordinatewise at most $`(w_V,r_V)`$. Their closures after removing monomial factors have no common component at infinity; by the bidegree intersection formula on $`\mathbb P^1\times\mathbb P^1`$ their total intersection multiplicity is at most $`2w_Vr_V`$.

A specialization root of multiplicity $`t\ge2`$ contributes at least $`t-1`$ to that intersection. The coprime exponent vector can be completed to a unimodular matrix, giving a local torus coordinate system in which the specialization curve has transverse coordinate one. Quotient the local intersection algebra by this transverse coordinate minus one. The restrictions are then the specializing polynomial and its logarithmic derivative in $`T`$; their orders are $`t`$ and $`t-1`$. The quotient has length $`t-1`$, so the original intersection algebra has at least that length. Summing over torsion roots and adding the bound for distinct roots gives (RS3). If $`w_V=0`$, irreducibility of the one-variable carrier and its nontorsion root already give $`C_0=1`$.

For a repeated torsion root, $`V=X-4Y+3`$ specializes at $`(T^4,T)`$ to $`(T-1)^2(T^2+2T+3)`$. The single excess multiplicity is detected by $`\mathcal DV=4X-4Y`$ at $`(1,1)`$.

For instance let $`F=Y^3-Y-1`$ and $`V(X,Y)=XF(Y)+Y^3F(1/Y)`$. At every sufficiently large $`a\equiv15\bmod120`$ with $`b=1`$, the only cyclotomic factor of $`V(T^a,T)`$ is $`T^4+1`$, with multiplicity one. The remaining factor is a Salem minimal polynomial with exponent-difference gcd one: its coefficients at exponents $`0,2,3`$ are $`1,-1,-1`$. Multiplying $`V`$ by $`(X-1)^j`$ gives a presentation with cyclotomic multiplier $`(T^4+1)(T^a-1)^j`$ for arbitrary $`j`$. The divisor in the carrier has degree four for every $`j`$. [Exact cyclotomic order list for the plastic seed](short-period-groups-of-salem-automorphisms.md#an-explicit-progression-and-finite-checks).

The explicit periods also survive multiplication and division by these torsion factors. Use any $`q`$ coprime to $`p`$ with $`\varphi(q)>(2pr+2)w`$ as in (RS2), and form $`d_V=r_V\varphi(q)`$ and $`H_{V,q}`$ from $`V`$ in place of $`Q`$. The proof on primitive horizontal fibers leading to (RS2) applies to $`V`$ before any use of the other fibers. It gives the same right-hand side with $`d_V,H_{V,q}`$ for the logarithm of the absolute resultant against $`\Phi_q(T^a)`$. This grid has no zero of $`C_0`$, by the nontorsion fiber certificate. Each root $`\zeta`$ of $`C_0`$, including multiplicities, contributes at most $`2^{\varphi(q)}`$, since $`|\Phi_q(\zeta^a)|`$ is a product of $`\varphi(q)`$ chord lengths. The complementary grid factor of $`T^{aq}-1`$ has positive integer absolute resultant with $`P`$. Thus
```math
 \log |\mathrm{Res}(P,T^{aq}-1)|
 \ \ge\ aH_{V,q}-C d_V^3(1+H_{V,q})\log(2d_V)\log(2aq)
           -d_V\log q-24w_Vr_V\varphi(q)\log2.                         \tag{RS4}
```
For fixed $`r`$, $`q`$ of size comparable to $`w`$ with $`\varphi(q)`$ comparable to $`q`$, and $`w^3\log(2w)\log(2aw)=o(a)`$, the last loss is $`o(aq)`$ and the height lower bound is $`H_{V,q}\ge c_r\varphi(q)`$. The same prime or positive proportion of multipliers $`q`$ as above therefore yields an exponential resultant of $`P`$ itself. If the original multiplier has artificially increased the horizontal width, the periods at that scale may exceed the degree scale of $`P`$. To obtain a linear period directly from the carrier, take $`q`$ of size comparable to $`w_V`$ using its own width cutoff. For $`b\le a`$ and $`w_V\ge2r_V`$, (RS3) gives
```math
 aw_V-br_V-24w_Vr_V\ \le\ \deg P\ \le\ aw_V+br_V .
```
In the stated asymptotic regime $`aq`$ is then comparable to $`\deg P`$. Whether every prospective small-measure polynomial has a strip meeting the necessary width and specialization bounds remains open.
