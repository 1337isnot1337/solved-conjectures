# The exact worst exponents for reversing binary power sums

At width $`n=\lceil\log_2 p\rceil`$, the largest exponent needed to generate all integer relations on $`1,x,\ldots,x^{n-1}`$ is $`0.19810492\ldots`$. The first relation distinguishing $`x`$ from $`x^{-1}`$ has worst exponent $`0.08554445\ldots`$. The plastic number gives the first extremum, and a degree-six Salem number gives the second.

## Two heights at logarithmic width

Fix $`C\ge1/\ln2`$ and put $`n=\lceil C\ln p\rceil`$ at a prime $`p`$. Coefficient vectors $`z\in\mathbb Z^n`$ represent polynomials $`z(T)=\sum_{i=0}^{n-1}z_iT^i`$ of height $`\|z\|_\infty`$. For a mark $`x\in\mathbb F_p^\times`$ of order at least $`n`$, put

```math
 \begin{aligned}
 L&=\{z:z(x)=0\pmod p\},
 \\ G(x)&=\min\{Q\ge1:\ \langle z\in L:\|z\|_\infty\le Q\rangle_{\mathbb Z}=L\},
 \\ R(x)&=\min\{\|z\|_\infty:z\in L,\ z(x^{-1})\ne0\pmod p\}.
 \end{aligned}                                                        \tag{1}
```

For large $`p`$, the two evaluations on $`1,T`$ are independent modulo $`p`$, so $`1\le R(x)\le G(x)`$. A height-$`Q`$ relation is a difference of sums of $`Q`$ binary words, by distributing positive and negative coefficients separately at each site. Reversal sends a word value $`z(x)`$ to $`x^{n-1}z(x^{-1})`$. Thus $`R`$ includes order one if reversal fails on individual words. At orders $`Q\ge\max(2,G)`$ every Freiman homomorphism on the binary sumset, into any abelian group, extends affinely to $`\mathbb F_p`$. After subtracting its value at zero, the two-term rule makes the map additive on the occupied sites of each binary word. Equation (1) then gives the extension.

Let $`\mathcal P`$ be the monic irreducible noncyclotomic integer polynomials of positive degree and constant coefficient $`\pm1`$. Let $`\mathcal P_{\mathrm{rec}}`$ be those whose roots are closed under inversion. For $`P\in\mathcal P`$ of degree $`d`$ put $`M(P)=\prod_{P(z)=0}\max(1,|z|)`$ and $`s_C(P)=\max(0,1-C\ln M(P))/d`$. For either order cutoff $`j=1,2`$,

```math
 \begin{aligned}
 \limsup_{p\to\infty}\ \max_{\mathop{\mathrm{ord}}_p(x)\ge n^j}
       \frac{\ln G(x)}{\ln p}&=\sup_{P\in\mathcal P}s_C(P),
 \\ \limsup_{p\to\infty}\ \max_{\mathop{\mathrm{ord}}_p(x)\ge n^j}
       \frac{\ln R(x)}{\ln p}&=\sup_{P\in\mathcal P_{\mathrm{rec}}}s_C(P).
 \end{aligned}                                                        \tag{2}
```

Each positive supremum is attained. Writing $`\gamma`$ for the corresponding right side, the height is $`O_C(p^\gamma)`$ at every sufficiently large prime if $`\gamma>0`$, and $`p^{o_C(1)}`$ uniformly if $`\gamma=0`$. For positive $`\gamma`$, a positive proportion of the primes in every sufficiently large dyad admit a mark of order at least $`n^2`$ with height $`p^{\gamma+o(1)}`$. When $`\gamma=0`$, the uniform bound and the lower bound one give the exponent at every eligible mark.

## A positive exponent forces one of finitely many polynomials

Fix $`\eta>0`$ and suppose $`G(x)>p^\eta`$. Choose a fixed integer $`t>\max(2,2/\eta)`$. The Fourier and Hankel argument for integral generation applies because $`(\ln p)(n+\sqrt t\,p^{1/t})=o(p^\eta)`$. It gives a primitive polynomial $`D`$ of degree between one and $`t-1`$, with nonzero end coefficients and $`D(x)=0\bmod p`$. Every signed return of width $`m=n-2t`$ is divisible by $`D`$ over $`\mathbb Q`$. Here a signed return has coefficients in $`\{-1,0,1\}`$ and vanishes at $`x`$. The proof uses a short nonzero modular character on the window, vanishing integer Hankel determinants and the minimal recurrence on a trimmed interval. [Short characters and the Hankel minors](how-binary-growth-controls-the-generators-of-all-modular-relations.md#the-hankel-minors-and-the-native-partition)

There must be a nonzero signed return at width $`m`$. Otherwise its binary sumset $`A`$ has $`2^m\ge2^{-2t}p`$ points. Cauchy–Davenport gives $`kA=\mathbb F_p`$ for $`k=2^{2t+1}`$ and large $`p`$. Choose a coefficient representative $`w_a\in[0,k]^n`$ of every residue $`a`$. The height-$`(k+1)`$ relations $`w_a+e_i-w_{a+x^i}`$ generate $`L`$. Sum the corresponding forward or backward edges along a path of coordinate steps representing any element of $`L`$. Its endpoints have the same residue, so the representatives cancel. This contradicts $`G>p^\eta`$.

Trim the initial monomial from a nonzero signed return and fix its leading sign. The resulting monic polynomial has unit constant term and every root has modulus strictly below two, by comparison of its leading term with the earlier geometric sum. Primitivity and Gauss's lemma now give a monic irreducible factor $`P`$ of $`D`$ with $`P(x)=0\bmod p`$. It has unit constant term and degree $`d<t`$, and its coefficient of degree $`d-i`$ has magnitude at most $`2^i\binom di`$. These polynomials form a finite list depending only on $`\eta`$. Its cyclotomic members have bounded orders at every reduction and drop out since $`\mathop{\mathrm{ord}}_p(x)\ge n`$. If $`R(x)>p^\eta`$, the bounded word $`P`$ also vanishes at $`x^{-1}`$. Unless $`P`$ is reciprocal, this puts $`p`$ among the prime factors of one of finitely many nonzero resultants of $`P`$ with its reciprocal.

## The scale at a fixed label

Let $`\alpha`$ be a root of one remaining $`P`$, let $`u`$ count its conjugates on the unit circle with multiplicity, and put

```math
 V_n=\prod_{\sigma}\sum_{i=0}^{n-1}|\sigma\alpha|^i
     \asymp_P n^uM(P)^n,\qquad B=(p/V_n)^{1/d}.                     \tag{3}
```

At every marked root of $`P`$ and all sufficiently large $`p`$, one has $`B\le G(x)\ll_P 1+B`$. At a reciprocal label one also has $`B\le R(x)\le G(x)`$. The comparisons allow $`B`$ to tend to zero. [The scaled ideal lattice and integer rounding](when-all-freiman-homomorphisms-of-a-power-sum-set-become-affine.md#the-shape-of-the-power-sums-and-the-ideal-lattice)

Indeed, write $`I`$ for the kernel of evaluation at $`x`$ on $`O=\mathbb Z[\alpha]`$. It has index $`p`$. A word of height $`Q`$ has norm at most $`Q^dV_n`$ in absolute value. If $`Q<B`$, a word in $`L`$ must vanish natively since every nonzero element of $`I`$ has norm divisible by $`p`$. Such words cannot generate $`L`$, which contains the non-native constant $`p`$. They vanish also at $`x^{-1}`$ when $`P`$ is reciprocal. For the other direction divide each embedding coordinate by its geometric sum in (3). The scaled ideal has covolume $`\asymp_P B^d`$ and shortest length at least $`B`$ by the norm. Its covering radius is $`O_P(B)`$: the cone from a farthest point of its Voronoi cell to a central perpendicular disc of radius $`B/2`$ fits inside the cell. Midpoint shortening then generates the ideal by vectors of length $`O_P(B)`$. The real coefficient cube of the first $`n`$ powers in scaled coordinates contains a ball of radius $`\gg_P1`$, by summing the products of intervals and discs supplied by the consecutive full blocks of $`d`$ powers. A real representation of an element of $`O`$ can be rounded at additive coefficient cost $`\|P\|_1/2`$ by rounding the cofactor of its difference from an integer representation. Thus ideal generators lift with height $`O_P(1+B)`$. Shifts of the bounded monic polynomial $`P`$ generate the native kernel, proving the upper bound.

## Uniform bounds and dyadic realization

For fixed $`\eta`$ the list is finite, so all constants in (3) can be maximized over it. A positive supremum in (2) is attained since the polynomials with $`s_C(P)\ge\eta`$ have bounded degree and bounded measure, hence bounded coefficients. If $`\gamma>0`$, use the finite list with $`\eta=\gamma/2`$ and apply (3). If $`\gamma=0`$ use arbitrary $`\eta>0`$. This proves both uniform upper bounds. Conversely fix a maximizing label when $`\gamma>0`$. The primes splitting completely in its splitting field have positive density in each large dyad by Chebotarev. Among $`X<p\le2X`$ remove prime divisors of $`\prod_{a\le X^{1/3}}|N(\alpha^a-1)|`$. The log of this nonzero product is $`O_P(X^{2/3})`$ by $`|N(\alpha^a-1)|\le2^dM(P)^a`$. The removed primes number $`O_P(X^{2/3}/\ln X)`$. Every root at each remaining split prime has order greater than $`X^{1/3}`$. The lower bounds in (3) prove (2) at both cutoffs.

For a fixed positive threshold $`\eta`$ unequal to every positive $`s_C(P)`$ in the relevant class, the prime-density statement is more precise. For order at least $`n`$, the event that some mark exceeds $`p^\eta`$ is, up to finitely many primes, the event that one of the finitely many labels with $`s_C(P)>\eta`$ has a root modulo $`p`$. Every such root has order at least $`n`$ for large $`p`$, since $`p\le2^dM(P)^{\mathop{\mathrm{ord}}_p(x)}`$ and $`C\ln M(P)<1`$. Chebotarev identifies the density with the proportion of elements of the joint splitting group fixing a root of at least one label. The same density holds for the cutoff $`n^2`$ after the preceding negligible prime deletion. At any one prime the number of marks exceeding the threshold is $`O_{C,\eta}(1)`$.

## The two maximizing degrees at the binary width

Set $`C=1/\ln2`$. Let $`\theta=1.324717957\ldots`$ be the real root of $`T^3-T-1`$ and $`\lambda=1.401268367\ldots`$ the largest real root of $`T^6-T^4-T^3-T^2+1`$. Both are their polynomials' Mahler measures. The two right sides of (2) are respectively

```math
  \frac{1-\log_2\theta}{3}=0.19810492\ldots,\qquad
  \frac{1-\log_2\lambda}{6}=0.08554445\ldots .                       \tag{4}
```

The cubic exponent exceeds $`3/16`$, since $`\theta<4/3`$ and $`(4/3)^{16}<2^7`$. In degree two the smallest nontorsion unit measure is the golden ratio $`\varphi`$, by the integral trace and norm $`\pm1`$. Here $`\varphi^3>4`$ gives an exponent below $`1/6`$. All degrees at least six contribute at most $`1/6`$. Odd-degree irreducibles of degree greater than one are nonreciprocal, and Smyth's theorem gives $`M\ge\theta`$ for every nonreciprocal candidate. This settles degree three, degree five and the nonreciprocal part of degree four, since $`\theta>5/4`$ and $`(5/4)^4>2`$. The minimum for reciprocal degree four exceeds $`17/10`$. [Smyth's nonreciprocal theorem](https://doi.org/10.1112/blms/3.2.169) · [Boyd's exhaustive reciprocal tables, Table 1](https://doi.org/10.1090/S0025-5718-1980-0583514-9)

For the reciprocal maximum, degree two has measure greater than two. The degree-six minimum is $`\lambda`$, and $`\lambda<141/100<\sqrt2`$ gives exponent greater than $`1/12`$. Degrees at least twelve contribute at most $`1/12`$. For degrees four, eight and ten the reciprocal minima exceed $`17/10,32/25,117/100`$, respectively. Since $`(17/10)^3>4`$, $`(32/25)^3>2`$ and $`(117/100)^6>2`$, each gives an exponent below $`1/12`$. These bounds cover all reciprocal irreducibles at the indicated degrees. When a table excludes polynomials of the form $`F(T^a)`$ for $`a>1`$, their reciprocal ancestor $`F`$ has the same measure and a strictly larger exponent whenever the exponent is positive. [Boyd's exhaustive reciprocal tables](https://doi.org/10.1090/S0025-5718-1980-0583514-9) · [Mossinghoff, Rhin and Wu, Theorem 1 and Table 1](https://doi.org/10.1080/10586458.2008.10128872)

For the plastic cubic $`u=0`$ in (3); for the degree-six Salem example $`u=4`$. Their respective dyadic lower bounds are therefore of orders $`p^{(1-\log_2\theta)/3}`$ and $`p^{(1-\log_2\lambda)/6}(\ln p)^{-2/3}`$. Formula (2) applies at every fixed $`C\ge1/\ln2`$. A positive exponent for arbitrarily large $`C`$ is equivalent to the existence of nontorsion units with measure arbitrarily close to one. Smyth's theorem makes those units reciprocal once their measure is below $`\theta`$.
