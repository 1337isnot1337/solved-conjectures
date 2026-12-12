# Periodic points in varying degree and an exact Salem family

Let $`P`$ be the minimal polynomial of a non-torsion algebraic unit $`\alpha`$ of degree $`n`$. Its integral companion matrix $`C`$ acts on $`\mathbb R^n/\mathbb Z^n`$. The finite group of points fixed by $`C^s`$ is isomorphic to the additive cokernel of $`C^s-I`$, by applying this matrix to representatives in $`\mathbb R^n`$. Its order is
```math
 R_s=|\det(C^s-I)|=|N_{\mathbb Q(\alpha)/\mathbb Q}(\alpha^s-1)|.
```

## What a proof using short periods would require

For every $`s\ge1`$ and integer $`J\ge2`$,
```math
 \frac{\log R_s}{n}\le\frac{\log J}{J-1}
          +\frac{J+1}{3}\frac{s}{n}\log M(\alpha).                    \tag{1}
```
Indeed $`R_s`$ divides each $`R_{js}`$ by the geometric sum identity. Apply the archimedean Vandermonde bound for $`\prod_{j=1}^{J-1}(1-X^j)^{J-j}`$ at each conjugate of $`\alpha^s`$. This gives
```math
 R_s^{J(J-1)/2}\le J^{nJ/2}M(\alpha)^{sJ(J^2-1)/6}.
```
The bound includes contributions from primes varying with the input. [Archimedean estimate](ramification-weighted-residue-orders.md#the-finite-inequality). [Silverman's congruence method, Theorem 2.1](https://www.numdam.org/item/10.5802/jtnb.820.pdf).

Consequently if $`M(\alpha)\to1`$, then for each fixed $`A>0`$ one has $`\max_{1\le s\le An}(\log R_s)/n\to0`$. First let the inputs vary at fixed $`J`$, then send $`J`$ to infinity. A theorem giving a period $`s\le An`$ with $`\log R_s\ge cn`$ for every non-torsion unit, with fixed $`A,c>0`$, would therefore prove Lehmer's conjecture. Choose $`J`$ with $`\log J/(J-1)\lt c/2`$ in (1). General integer polynomials reduce to these units by multiplicativity, since a nonmonic primitive irreducible polynomial with positive leading coefficient, or a monic irreducible polynomial with absolute constant term greater than one, has measure at least two. The converse has since been proved. For bounded logarithmic measure the first exponential fixed-point count occurs at a period comparable to the degree divided by the logarithmic measure. A uniform linear bound remains open. [Degree-uniform mean and proof of equivalence](degree-uniform-average-of-cyclic-resultants.md).

### A consequence at ramified primes

Let $`v`$ run over primes of $`\mathbb Q(\alpha)`$ above a rational prime $`p`$, with local ramification index $`e_v`$ and residue degree $`f_v`$. Retain the set $`U`$ of those where $`\alpha^b=1`$ in the residue field, for some integer $`b\ge1`$. Set $`a=\lceil\log_p n\rceil`$, $`a_v=\lceil\log_p e_v\rceil`$, and $`s=bp^a`$. Then
```math
 \sum_{v\in U}e_v f_v\max\{\log p,\log(n/e_v)\}
 \le \log R_s,\qquad s\le bpn .                                      \tag{4}
```
Indeed $`(\alpha^b-1)^{p^{a_v}}`$ vanishes modulo $`p`$ at $`v`$, so $`\alpha^{bp^{a_v}}\equiv1\bmod p`$ by Frobenius. Raising to the $`p`$th power lifts a congruence modulo $`p^j`$ to one modulo $`p^{j+1}`$ for $`j\ge1`$, also at two. In the local integer ring this gives $`\alpha^s\equiv1\bmod p^{1+a-a_v}`$. The place contributes at least $`e_v f_v(1+a-a_v)\log p`$ to $`\log R_s`$. Since $`1+a-a_v\ge\max(1,\log_p(n/e_v))`$, summation proves (4).

Combining (1) and (4), along any proposed counterexample sequence the sum on the left divided by $`n`$ tends to zero whenever $`bp\log M(\alpha)\to0`$. Both $`p`$ and $`b`$ can vary. In particular, for fixed $`p,b`$ the proportion of local degree contributed by unramified places in $`U`$ is $`o(1/\log n)`$. This strengthens the unweighted vanishing and still allows most of the local degree to have large residual multiplicative order. [Earlier bound](ramification-weighted-residue-orders.md#consequences-for-any-sequence-approaching-one).

## A family with two cyclic factors

Take $`F=x^3-x-1`$, $`F^*=1-x^2-x^3`$ and $`G_m=x^mF+F^*`$. There is a fixed positive even integer $`L`$ such that for all sufficiently large $`m\equiv1\bmod L`$ the entire $`G_m`$ is a Salem minimal polynomial of degree $`n=m+3`$. At $`s=2m`$ its companion matrix has fixed-point group
```math
 \bigl(\mathbb Z/(2|b_m|)\mathbb Z\bigr)^2,\qquad
 b_0=2,\quad b_1=1,\quad b_{j+2}=b_{j+1}-2b_j.                    \tag{2}
```
On this progression $`\log R_{2m}/n\to\log2`$. The Mahler measures tend to the real root of $`F`$, approximately $`1.324718`$. Along a subsequence the least odd prime divisor of the exponential count tends to infinity. At every prime and every period $`s\le An`$, the number of independent directions fixed modulo that prime is $`O_A(\sqrt n)`$.

### A bound in each characteristic and irreducibility

For any field $`k`$, any $`s\ge1`$, and integers $`j\ge1`$, $`r`$ with $`jm\equiv r\bmod s`$,
```math
 \deg\gcd_k(G_m,x^s-1)\le 3j+|r|.                                   \tag{3}
```
Modulo the gcd we have $`x^s=1`$ and $`x^mF=-F^*`$. Raising to the $`j`$th power gives an annihilating polynomial
```math
 x^{\max(r,0)}F^j-(-1)^j x^{\max(-r,0)}(F^*)^j .
```
It is nonzero. In each characteristic $`F`$ and $`F^*`$ are coprime because $`F+F^*=-x(x+1)`$ and $`F(0)=F(-1)=-1`$. Each has degree three and nonzero constant term. This proof includes common roots with their multiplicities. Among $`0,m,\ldots,Qm`$ modulo $`s`$ there are two residues at distance at most $`s/Q`$ by partitioning $`[0,s)`$ into $`Q`$ equal intervals. Taking $`Q=\lceil\sqrt{s/3}\rceil`$ gives $`3j+|r|\le2\sqrt{3s}+3`$. For a companion matrix over $`k`$, the cyclic module $`k[x]/(G_m)`$ identifies the fixed-space dimension with this gcd degree.

If a root of unity of order $`q`$ is a root of $`G_m`$, its cyclotomic polynomial over $`\mathbb Q`$ divides $`G_m`$ and $`x^q-1`$. Hence $`\varphi(q)\le2\sqrt{3q}+3`$. Only finitely many $`q`$ qualify. Indeed $`\varphi(q)\ge c_0 q^{2/3}`$ for an absolute $`c_0>0`$ by multiplicativity, since $`p-1\ge p^{2/3}`$ for primes $`p\ge5`$ and the primes two and three cost a constant. Take $`L`$ to be the least common multiple of these finitely many $`q`$ and two. At any root of unity of such an order and any $`m\equiv1\bmod L`$, $`G_m`$ agrees with $`G_1`$. With $`t=x+x^{-1}`$ one has $`x^{-2}G_1=t^2-t-4`$. This irreducible quadratic has a root greater than two, while every conjugate of $`\zeta+\zeta^{-1}`$ for a root of unity $`\zeta`$ is in $`[-2,2]`$. Hence no $`G_m`$ on this progression has a cyclotomic divisor.

The cubic $`F`$ has a real root $`\theta>1`$ and two complex conjugate roots of modulus $`\theta^{-1/2}`$. For $`0\le u\lt1`$, Rouché's theorem on the unit circle gives $`x^m F+uF^*`$ precisely one root outside the circle. Continuity at $`u=1`$ leaves at most one strictly outside. On a small disk around $`\theta`$ lying outside the circle, $`x^{-m}G_m`$ tends uniformly to $`F`$. Thus for large $`m`$ there is one simple exterior root, real and tending to $`\theta`$. Any factor apart from its minimal polynomial would be monic with all roots in the closed unit disk and constant term a unit, hence cyclotomic by Kronecker's theorem. This proves irreducibility. Reciprocity, $`n>2`$ and the unique exterior root give the Salem property. [Salem–Boyd construction](https://www.math.fsu.edu/~hironaka/papers/SalemBoyd.pdf).

### Computing the integral fixed-point group

Write $`\omega=(1+\sqrt{-7})/2`$, so $`\omega+\bar\omega=1`$, $`\omega\bar\omega=2`$, and $`\eta=\omega/\bar\omega=(\omega-2)/2`$ satisfies $`2\eta^2+3\eta+2=0`$. Then $`b_j=\omega^j+\bar\omega^j`$ satisfies (2) and is odd for $`j\ge1`$. The number $`\eta`$ is not a root of unity since $`\eta+\eta^{-1}=-3/2`$ is not an algebraic integer.

The required cokernel is the additive group of $`\mathbb Z[x]/(G_m,x^{2m}-1)`$. After inverting two, $`x^m-1`$ and $`x^m+1`$ are comaximal. Modulo $`x^m-1`$ the relation $`G_m=0`$ becomes $`-x(x+1)=0`$. Since $`x`$ is a unit and $`m`$ is odd, substituting $`x=-1`$ gives $`-2=0`$ in this branch, so the branch vanishes. In the other branch the relation is $`-(x-1)(2x^2+3x+2)=0`$. Here $`x-1`$ is invertible since $`x^m+1`$ evaluates to two at one. The remaining ring is therefore
```math
 \mathbb Z[1/2,\eta]/(1+\eta^m)
     =\mathbb Z[1/2,\omega]/(b_m),
```
because $`\bar\omega`$ is a unit after inverting two and $`\bar\omega^m(1+\eta^m)=b_m`$. This has additive group $`(\mathbb Z/|b_m|\mathbb Z)^2`$.

For the part at two, multiplying $`|G_m(x)|`$ over the complex roots of $`x^m=1`$ gives two, using $`G_m=-x(x+1)`$ there. Over $`x^m=-1`$ it gives $`2\cdot2^m|1+\eta^m|^2`$. Thus $`R_{2m}=4b_m^2`$. Modulo two, $`x^{2m}-1=(x^m-1)^2`$ with $`x^m-1`$ squarefree. The only common root with $`G_m`$ is one. Its multiplicity in $`G_m`$ is at least two because $`G_m(1)=-2`$ and $`G'_m(1)=-m-3`$. The fixed space modulo two has dimension two, so the group of order four at two is $`(\mathbb Z/2\mathbb Z)^2`$. This proves (2).

Finally $`\log|1+\eta^m|=o(m)`$ by Gelfond's estimate for the fixed algebraic number $`\eta`$ on the unit circle. Apply the estimate to $`\eta^{2m}-1`$ and use $`|1-\eta^m|\le2`$. This gives the asserted limit from the exact count. To see exponential size along infinitely many $`m`$ by elementary means alone, use density of $`\eta^m`$ on the circle on the stated progression and take $`|1+\eta^m|\ge1`$. [Chothi, Everest and Ward, Lemma 6.2](https://ueaeprints.uea.ac.uk/id/eprint/18601/1/sintdynsys.pdf#page=12).

For any finite list of odd primes, enlarge $`L`$ by taking its least common multiple with the residue orders of $`\eta`$ at all primes above them in $`\mathbb Q(\sqrt{-7})`$. Both $`\omega`$ and $`\bar\omega`$ are units at those places. For $`m\equiv1`$ modulo the enlarged modulus, $`1+\eta^m`$ reduces to $`1+\eta=1/\bar\omega`$, also a unit. Thus none of the listed primes divides $`b_m`$. Taking successively longer lists and increasing $`m`$ proves the assertion about prime divisors. The example realizes an exponential determinant carried by two integral cyclic factors. The corresponding period lower bound for an arbitrary non-torsion unit remains open.

### An explicit progression and finite checks

One can take $`L=12`$. The elementary totient estimate above permits $`c_0=2/6^{2/3}>1/2`$, so $`q\ge8^6`$ is excluded. Of the smaller $`q`$, exactly 64 satisfy the square-root bound in (3). The complete list of pairs $`(q,m\bmod q)`$ where $`\Phi_q`$ divides $`G_m`$ is
```math
 (2,0),\quad(8,7),\quad(12,10),\quad(18,14),\quad(30,21).
```
None meets $`m\equiv1\bmod12`$. The following PARI/GP calculation checks the finite list with exact polynomial arithmetic. The existence proof above works independently of this enumeration.

```gp
F = x^3-x-1; Fs = 1-x^2-x^3;
pairs = List(); count = 0;
{for(q=1, 8^6-1,
  u = eulerphi(q)-3;
  if(u>0 && u^2>12*q, next);
  count++; z = Mod(x, polcyclo(q));
  for(j=0, q-1,
    if(z^j*subst(F,x,z)+subst(Fs,x,z)==0, listput(pairs,[q,j]))));}
print([count,Vec(pairs)]);
```

Direct integer Smith forms of the companion matrices at every odd index from 1 through 41 also give (2). The group computation applies at all those odd indices, including any for which the polynomial is reducible.

## A prescribed period for every fixed nonreciprocal Pisot seed

More generally fix any nonconstant monic $`F\in\mathbb Z[x]`$ of degree $`r`$, with $`F(0)\ne0`$ and $`\gcd(F,F^*)=1`$. Put $`G_m=x^m F+\epsilon F^*`$ for $`\epsilon=\pm1`$, and let $`H_m`$ be its complete noncyclotomic part, with multiplicities. For both signs the period $`2m`$ satisfies
```math
 \log|\mathop{\mathrm{Res}}(H_m,x^{2m}-1)|
   =m\log\!\big(M(F+F^*)M(F-F^*)\big)+O_F(\log(2m)).
```
The coefficient of $`m`$ is at least $`\log2`$. Both $`F+F^*`$ and $`F-F^*`$ are nonzero integer polynomials, and one has leading coefficient of absolute value $`1+|F(0)|\ge2`$. If $`F`$ is the minimal polynomial of a nonreciprocal Pisot number, $`H_m`$ is a single Salem minimal polynomial for all sufficiently large $`m`$. Its degree is $`n=m+O_F(1)`$, so this gives at least $`2^{n-o(n)}`$ fixed points at the specified period. The error depends on the seed.

To prove the formula, for $`\tau=\pm1`$ take the product of $`|G_m(z)|`$ over $`z^m=\tau`$, omitting its zeros. This equals the product for the fixed polynomial $`A_\tau=\tau F+\epsilon F^*`$ on the same grid. For any fixed nonzero integer polynomial $`A`$ this product has logarithm $`m\log M(A)+O_A(\log(2m))`$. Factor $`A`$ over $`\mathbb C`$. The full product of one root factor with root $`\gamma`$ equals $`|\gamma^m-\tau|`$ in absolute value. Off the unit circle its logarithm is $`m\log^+|\gamma|+O_\gamma(1)`$, with the zero root contributing zero logarithm. For a non-torsion root on the unit circle, Baker's bound for $`|\gamma^{2m}-1|`$, and the upper bound of two for each of $`|\gamma^m\pm1|`$, give a logarithmic error $`O_\gamma(\log(2m))`$. A torsion root outside the grid has finitely many nonzero possible full products. At a torsion root in the grid, omitting the root itself gives $`m`$ by differentiation of $`x^m-\tau`$. The remaining omitted factors are distances between distinct fixed roots and fixed torsion points, and the leading coefficient is omitted at only boundedly many points. This proves the claimed grid estimate, including repeated roots of $`A`$. [Baker estimate, Chothi, Everest and Ward, Lemma 6.1](https://ueaeprints.uea.ac.uk/id/eprint/18601/1/sintdynsys.pdf#page=12).

Write $`G_m=C_m H_m`$. The argument for (3) with degree $`r`$ gives $`\varphi(q)\le2\sqrt{rq}+r`$ for every cyclotomic order $`q`$ in $`C_m`$. The polynomial used in that argument stays nonzero over $`\mathbb Q`$ since $`F,F^*`$ are coprime, nonconstant, and have nonzero constant terms. Only finitely many orders occur. Each torsion root $`\zeta`$ of $`G_m`$ is simple for sufficiently large $`m`$ because $`F(\zeta)\ne0`$ and
```math
 G'_m(\zeta)=m\zeta^{m-1}F(\zeta)+O_F(1).
```
Consequently $`C_m`$ ranges over a finite set. Its product on the $`2m`$-grid with zeros omitted has logarithm $`O_F(\log(2m))`$, by the fixed-polynomial estimate and $`M(C_m)=1`$. At each omitted point the restored factor $`|H_m(\zeta)|=|G'_m(\zeta)/C'_m(\zeta)|`$ is comparable to $`m`$ with constants depending only on $`F`$. Subtracting the logarithmic contribution of $`C_m`$ and restoring these finitely many factors proves the formula.

For the Pisot case, the same Rouché argument as in the example above gives a unique simple exterior root tending to the Pisot seed. Every remaining monic irreducible factor is cyclotomic by Kronecker, since $`G_m`$ has constant term a unit. The degrees of $`C_m`$ are bounded, so $`H_m`$ eventually has degree greater than two. Reciprocity of the remaining roots gives the Salem property.
