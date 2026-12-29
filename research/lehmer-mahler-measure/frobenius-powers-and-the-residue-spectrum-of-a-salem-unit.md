# How much of a Salem unit's spectrum survives modulo a prime

Let $`\beta>1`$ be a Salem number of degree $`n`$, let $`E=\mathbb Q(\beta)`$, and put $`L=\log\beta`$ and $`\rho=|\mathrm{disc}(E)|^{1/n}`$. Multiplication by $`\beta`$ on $`O_E/pO_E`$ is an operator on an $`n`$-dimensional space over $`\mathbb F_p`$. Write $`r_p(\beta)`$ for the degree of its minimal polynomial, equivalently the dimension of $`\mathbb F_p[\bar\beta]`$. Write $`s_p(\beta)`$ for the number of its distinct eigenvalues over $`\overline{\mathbb F}_p`$. The distinction matters at ramified primes and at primes dividing the index of the power basis.

For fixed $`p`$ and any fixed Salem ceiling, every bounded positive power of $`\beta`$ has $`r_p\ge(1-o(1))n\log\log n/\log n`$, uniformly even when its exponent varies. If $`L\to0`$, then $`s_p(\beta)\ge(1-o(1))n\log(1/L)/\log n`$. The second assertion counts distinct eigenvalues, so raising their Jordan multiplicities cannot meet this lower bound. Both follow by putting several Frobenius powers into one integer lattice. All logarithms in the asymptotic statements are natural.

## A simultaneous estimate for any set of rational primes

Choose a finite set of primes $`\mathcal P`$ and integers $`J_p\ge1`$. Use the grid of positive integers
```math
 U=\left\{\prod_{p\in\mathcal P}p^{i_p}:0\le i_p\lt J_p\right\},
 \quad T=|U|=\prod_p J_p,\quad N=nT,\quad
 K=\sum_{u\in U}u=\prod_p\frac{p^{J_p}-1}{p-1}.
```
Then the following finite inequality holds, with all primes weighted according to the dimension they lose:
```math
 \sum_{p\in\mathcal P}\left(\frac{nJ_p}{r_p(\beta)}-1\right)\log p
 \ \le\ \log\!\frac{nT}{\rho}
      +2\left(1-\frac1{nT}\right)K L.                              \tag{FR1}
```
In particular, with every $`J_p=1`$, one can sum over all primes. At primes not dividing $`[O_E:\mathbb Z[\beta]]`$ the reduction generates the full algebra, so only finitely many terms contribute. The product of primes with $`r_p(\beta)\le n/(1+\epsilon)`$ is therefore at most $`(ne^{2L}/\rho)^{1/\epsilon}`$.

To prove (FR1), each $`\beta^u`$ generates $`E`$. Indeed equality of the $`u`$th powers of two distinct conjugates would give a root-of-unity quotient. Sending one of the pair to $`\beta`$ would then produce a second conjugate of absolute value $`\beta`$. The minimal polynomials of $`\beta^u`$ for different $`u`$ are distinct because their unique exterior roots have distinct moduli. The tuple $`\xi=(\beta^u)_{u\in U}`$ consequently generates the full rational product algebra $`E^T`$, and $`\mathbb Z[\xi]`$ is a full-rank order in $`O_E^T`$.

Fix $`p\in\mathcal P`$ and group the coordinates into $`T/J_p`$ sets of the form $`a,ap,\ldots,ap^{J_p-1}`$ with $`p\nmid a`$. In the finite algebra $`O_E/pO_E`$ the element $`\bar\beta^a`$ has a monic annihilator of degree at most $`r_p=r_p(\beta)`$, since it lies in $`\mathbb F_p[\bar\beta]`$. Multiplying by a monomial if needed gives a monic polynomial of degree exactly $`r_p`$. Take a monic integral lift $`D`$. By Frobenius, $`D`$ kills every coordinate in the set modulo $`pO_E`$. For its tuple $`\xi_a`$ and $`0\le k<nJ_p`$, the vectors
```math
 D(\xi_a)^{\lfloor k/r_p\rfloor}\xi_a^{\,k\bmod r_p}
                   \ \in\ p^{\lfloor k/r_p\rfloor} O_E^{J_p}
```
are an integral basis of $`\mathbb Z[\xi_a]`$: as polynomials in $`\xi_a`$ they are monic of successive degrees. The basis determinant in an integral basis of $`O_E^{J_p}`$ is therefore divisible by $`p^{\sum_{k<nJ_p}\lfloor k/r_p\rfloor}`$, with the sum starting at zero. The full order $`\mathbb Z[\xi]`$ lies in the product of the orders of these tuples. The product of their indices divides its index at $`p`$. For $`m=nJ_p`$ and $`h=m\bmod r_p`$ one has
```math
 2\sum_{k=0}^{m-1}\lfloor k/r_p\rfloor
      =m(m/r_p-1)+h(1-h/r_p).
```
The last term is nonnegative. This argument uses the whole finite algebra, including its nilpotent elements.

The polynomial $`P`$ defining the full order is the product of the minimal polynomials of the $`\beta^u`$. Its discriminant in absolute value equals $`|\mathrm{disc}(E)|^T[O_E^T:\mathbb Z[\xi]]^2`$. The archimedean Vandermonde determinant, bounded row by row by Hadamard, gives $`|\mathrm{disc}(P)|\le N^N M(P)^{2N-2}`$. Here $`\log M(P)=K L`$. Comparing the two sides and dividing by $`N`$ proves (FR1). Matveev previously sharpened Dobrowolski's height bound using a discriminant in the degree parameter. The additional quantities in (FR1) are the simultaneous minimal-polynomial degrees in the possibly nonreduced rings $`O_E/pO_E`$. [Matveev, *A relationship between the Mahler measure and the discriminant of algebraic numbers*](https://doi.org/10.4213/mzm1729).

The determinant argument is also valid for any non-torsion algebraic unit $`\alpha`$ for which no two distinct conjugates have a root-of-unity quotient. Use $`L=\log M(\alpha)`$. Every positive power still has the same degree, and $`M(\alpha^u)=M(\alpha)^u`$ separates the different power polynomials. Consequently (FR1)–(FR4) and (FR8) apply also to these inputs of the general Lehmer problem, regardless of the number of expanding conjugates.

## The minimal polynomial and its distinct roots

For the first assertion apply (FR1) with a single fixed $`p`$ and $`J=\lfloor(\log\log n-\log\log\log n)/\log p\rfloor`$, taking $`n`$ large. Then $`J\log p\sim\log\log n`$, $`K=O_p(p^J)=o(\log n)`$, and $`\rho\ge1`$. Thus, for every $`u\ge1`$ with $`\beta^u\le B`$,
```math
 r_p(\beta^u)\ \ge\ (1-o_{p,B}(1))\,
                    \frac{n\log\log n}{\log n}.                       \tag{FR2}
```
This holds for all such $`u`$ in the same field. In (FR1) the field-discriminant term can improve the bound when it is known.

To remove the contribution of nilpotence, over $`\overline{\mathbb F}_p`$ write the minimal polynomial as $`\prod_z(X-z)^{h_z}`$. The element is a unit, so every $`z`$ is nonzero. If $`u=p^a v`$, $`p\nmid v`$, the degree after taking the power is exactly
```math
 r_p(\beta^u)=\sum_{w\in\{z^u\}}\max_{z^u=w}\lceil h_z/p^a\rceil .
                                                                         \tag{FR3}
```
Indeed the factor $`X^u-z^u`$ has multiplicity exactly $`p^a`$ at $`z`$. Taking the least common multiple of the annihilators on all primary summands gives (FR3). In particular $`r_p(\beta^{p^a})\le s_p(\beta)+n/p^a`$.

Now let $`L\to0`$. The degrees tend to infinity by Northcott finiteness. For completeness (FR1) itself gives $`L\gg1/n`$. Take $`J_q=2`$ at a prime $`4n<q<8n`$ from Bertrand's postulate. Since $`r_q\le n`$ and $`\rho\ge1`$, one gets $`\log2\le2(q+1)L`$. Consequently $`\log(1/L)=O(\log n)`$, which suffices to keep $`\log J=o(\log n)`$ below. Choose $`\log n\le p^a<p\log n`$. Put $`b=\log(1/L)`$ and $`J=\lfloor(b-\sqrt b)/\log p\rfloor`$ for sufficiently small $`L`$. Apply (FR1) to $`\gamma=\beta^{p^a}`$, still of degree $`n`$. Its logarithmic measure is $`p^a L`$, which is allowed to grow. The term $`K p^a L`$ is $`O_p(e^{-\sqrt b}\log n)=o(\log n)`$. Hence $`r_p(\gamma)\ge(1-o(1))n b/\log n`$. The error $`n/p^a\le n/\log n`$ in (FR3) is of lower order, proving
```math
          s_p(\beta)\ \ge\ (1-o_p(1))\,
                         \frac{n\log(1/L)}{\log n}.                    \tag{FR4}
```
Equivalently the squarefree part of the reduced minimal polynomial has at least this degree when each distinct irreducible factor is included once. Indeed reduction of the characteristic polynomial of multiplication on $`O_E`$ keeps its roots with multiplicity; the minimal polynomial of the reduced operator has exactly the same distinct roots. [Earlier inequalities for the local degree at bounded residue orders](ramification-weighted-residue-orders.md).

This forces simultaneous restrictions at an actual prime of $`E`$ above $`p`$. Put $`S=n\log(1/L)/\log n`$. For all sufficiently large degrees in such a sequence, at least $`S/4`$ distinct eigenvalues come from primes $`v`$ with
```math
 e_v\le 4n/S,\qquad f_v\ge\log_p S-O_p(1),\qquad
             \mathrm{ord}_{k_v^\times}(\beta\bmod v)\ge\sqrt{S}/4 .
                                                                       \tag{FR8}
```
Every eigenvalue is a residue of $`\beta`$ at some residue-field embedding: quotienting $`O_E/pO_E`$ by its nilradical gives the product of the fields $`k_v`$. The primes with $`e_v>4n/S`$ supply at most $`\sum f_v\le S/4`$ eigenvalues, since $`\sum e_vf_v=n`$. The union of all fields of degrees at most $`h`$ in $`\overline{\mathbb F}_p`$ has at most $`\sum_{i=1}^h p^i`$ elements. Choosing $`h=\lfloor\log_p S\rfloor-c_p`$ with a fixed sufficiently large $`c_p`$ makes this at most $`S/8`$. Finally the number of roots of unity of orders below $`\sqrt S/4`$ is at most the sum of those orders, which is less than $`S/8`$ for large $`S`$. Removing these three sets from (FR4) proves (FR8). Thus the long residue orbit and moderate ramification occur at the same place. This counts eigenvalues; one residue field can contribute several of them.

Bounded measure alone cannot force (FR4) with a diverging numerator. In the two branches $`G_m=X^m(X-2)\pm(1-2X)`$ with $`m=2^k-1`$, the reduction at two is $`(X-1)^{2^k}`$. For large $`k`$ the Salem generator tends to two and has degree $`m+O(1)`$, but $`s_2=1`$. Its possibly large nilpotent contribution is retained in (FR2). [Family construction and cyclotomic factors](primitive-units-in-salem-boyd-families.md).

## Detecting repeated traversal on a rational graph

Suppose $`G_m=X^m A-B`$ is a presentation of $`\lambda=\beta^j`$, with $`\lambda`$ a Salem number and $`\beta>1`$ in its field. For $`p^a\Vert j`$ put $`\gamma=\beta^{j/p}`$. The characteristic-polynomial congruence (PU1) gives $`G_m(\gamma)\in p^a O_E`$. The binomial expansion improves this congruence by one power after raising to $`p`$. Using $`G_m(\gamma^p)=0`$ as in (PU4) gives the stronger divisibility
```math
 C_p(\gamma)\in p^a O_E,\qquad
 C_p(X)=\frac{B(X)^pA(X^p)-A(X)^pB(X^p)}p.                            \tag{FR5}
```
If $`C_p\ne0`$, put $`t_p=v_p(\mathrm{content}(C_p))`$. Whenever $`a>t_p`$, the reduction of $`p^{-t_p}C_p`$ gives a nonzero annihilator of $`\bar\gamma`$. The degree of that reduction after dropping its largest monomial factor is at least $`r_p(\gamma)`$. Thus for bounded $`\lambda`$ and fixed $`p`$, (FR2) forces
```math
 p(\deg A+\deg B)\ \ge\ (1-o_{p,B}(1))\,\frac{n\log\log n}{\log n}
                         \qquad(a>t_p).                              \tag{FR6}
```
This applies to varying rational functions and to bad reductions where the logarithmic derivative test in (PU2) degenerates. It requires no separation or simple-root hypothesis on the residue polynomial. [Earlier prime-power and Frobenius obstructions (PU1)–(PU5)](primitive-units-in-salem-boyd-families.md).

There is also a fixed-seed conclusion. Let $`A`$ be a fixed nonreciprocal irreducible Pisot polynomial, $`B=\pm A^*`$. Then $`C_p\ne0`$ in characteristic zero for every prime. Otherwise the rational function $`\phi=B/A`$ would satisfy $`\phi(X^p)=\phi(X)^p`$. Its finite set of nonzero finite zeros and poles would contain all $`p`$th roots of each of its elements, which is impossible for a nonempty finite set in characteristic zero. This set is nonempty because the Pisot pole is not canceled. In this family (PU1) bounds the possible prime divisors of $`j`$ by a constant depending on $`A`$, since the coefficient length is bounded and $`N/n\to1`$. Consequently for all sufficiently large indices, the winding number $`j`$ of the displayed geodesic divides the fixed product $`\prod_{p}p^{t_p}`$ over that finite set. The bound detects how far a graph that agrees with Frobenius modulo $`p^2`$ continues to agree at higher powers.

## Relations on a general plane curve

The vanishing test also works when the relation is nonlinear in both variables. Let $`F\in\mathbb Z[X,Y]`$ have bidegree $`(h,k)`$ with $`h,k>0`$, and suppose $`F(\lambda,\lambda^m)=0`$. For $`p^a\Vert j`$ and $`\gamma=\lambda^{1/p}`$ form
```math
 \Psi_p=\frac{F(X^p,Y^p)-F(X,Y)^p}{p},\qquad
                     R_p(X)=\mathrm{Res}_Y(F,\Psi_p).
```
When $`R_p\ne0`$, its degree is at most $`2phk`$. If $`a>v_p(\mathrm{content}(R_p))`$ then $`r_p(\gamma)\le2phk`$. In particular (FR2) gives the same lower bound as (FR6) with $`2phk`$ on the left. The integer $`m`$ and the coefficient sizes are unrestricted.

Indeed $`\Psi_p`$ is integral by Frobenius. Applying the coefficient congruence to $`F(X,X^m)`$ gives $`F(\gamma,\gamma^m)\in p^a O_E`$. The first term in the numerator of $`\Psi_p(\gamma,\gamma^m)`$ is zero, so the value of $`\Psi_p`$ belongs to $`p^{pa-1}O_E\subseteq p^aO_E`$. The Sylvester determinant expresses $`R_p`$ as an integral polynomial combination of $`F`$ and $`\Psi_p`$. Therefore $`R_p(\gamma)\in p^aO_E`$. Dividing out its coefficient content at $`p`$ proves the claim. The bidegree bound follows by counting the rows from each polynomial in the Sylvester matrix.

For an absolutely irreducible $`F`$ defining a curve in the algebraic torus with both coordinates nonconstant, $`R_p`$ can vanish identically only on a curve $`X^vY^w=\xi`$ for coprime integers $`v,w`$ and $`\xi^{p-1}=1`$. Indeed if the resultant vanishes, $`F`$ divides $`F(X^p,Y^p)`$ in the torus. Coordinatewise powering therefore induces a self-map of the smooth projective model of the curve in characteristic zero. It has degree $`p`$ because composing with the coordinate function $`X`$ gives $`X^p`$. The union $`S`$ of the zeros and poles of the two coordinate functions satisfies $`f^{-1}(S)=S`$. Ramification above this set contributes $`(p-1)|S|`$. Riemann–Hurwitz bounds it by $`(p-1)(2-2g)`$, so $`g=0`$ and $`|S|=2`$. Taking these points as zero and infinity of a parameter, both functions are constants times powers of that parameter. Eliminating it gives the binomial relation, and invariance gives $`\xi^p=\xi`$. This establishes characteristic-zero nonvanishing. Whether the resultant survives reduction to a useful depth is a separate, computable condition. [Frobenius-difference polynomials for torsion points near plane curves](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/torgm.pdf).

## Integer Pisot seeds that grow with the degree

There is a two-parameter consequence in which both the seed and the degree may tend to infinity. Let $`b\ge3`$ be an integer, $`m\ge4`$, $`\epsilon=\pm1`$, and take
```math
 A=X-b,\qquad B=\epsilon(1-bX),\qquad G_m=X^mA-B .
```
Write the exterior Salem root as $`\lambda=\beta^j`$ with $`\beta`$ the primitive positive relative unit, and put $`n=[\mathbb Q(\lambda):\mathbb Q]`$. For each odd prime dividing $`(b-1)b(b+1)`$, there is a unique $`\delta\in\{-1,0,1\}`$ with $`p\mid b-\delta`$. Define $`t_p=v_p(b-\delta)-1`$ there and put $`t_p=0`$ at the other odd primes. At two the rule is as follows.

* If $`b`$ is even and $`\epsilon=1`$, take $`t_2=v_2(b)-1`$.
* If $`b`$ is odd, choose $`\delta=\pm1`$ with $`b\equiv\delta\bmod4`$. For $`-\epsilon\delta=1`$, take $`t_2=v_2(b-\delta)-1`$.
* In the other sign choice in either case take $`t_2=0`$.

Along **every** sequence with $`n\to\infty`$ and $`\log b=o(n(\log\log n/\log n)^3)`$, both signs satisfy, eventually,
```math
                              j\mid\prod_p p^{t_p}.                    \tag{FR7}
```
In particular all the generators are primitive for the integers $`b\equiv2\bmod4`$ for which none of $`b-1,b,b+1`$ is divisible by an odd prime square, once the degree is large in the stated range. For example $`b\le\exp(\sqrt n)`$ is allowed uniformly. These integers have positive natural density $`\tfrac14\prod_{p>2}(1-3/p^2)`$. Indeed the finite local density is the partial product by the Chinese remainder theorem. For $`b\le Y`$ the omitted primes above $`P`$ exclude $`O(Y/P+\sqrt Y)`$ integers by summing the three progressions up to $`\sqrt{Y+1}`$.

To check the Salem presentation, on the unit circle $`|A|=|B|`$. Decreasing the multiplier of $`B`$ and taking the limit shows by Rouché's theorem that at most one root lies outside the circle. The signs of $`G_m`$ at $`b-1,b+1`$ place that root between them. Reciprocity up to sign gives the unique interior root. Every remaining irreducible factor outside the Salem factor is cyclotomic by the monic unit norm and Kronecker's theorem. At any torsion root $`z`$ the equation $`b(z^m-\epsilon z)=z^{m+1}-\epsilon`$ shows that all conjugates of the integer $`z^m-\epsilon z`$ have modulus at most $`2/b<1`$. It vanishes, and the two resulting identities give $`z^2=1`$. At $`z=\pm1`$ a repeated root would require $`m=z(B'/B-A'/A)(z)`$, of absolute value at most $`(b+1)/(b-1)\le2`$. Thus $`N=\deg G_m\le n+2`$ and the growing-degree factor is Salem.

The exponents in (FR7) are the exact valuations of the contents in (FR5). If $`p\nmid b(b^2-1)`$ then the rational function $`B/A`$ has a nonzero simple pole, so $`X\phi'/\phi`$ is nonconstant in the residue field. The differentiation argument for (PU2) gives $`t_p=0`$. When $`h=v_p(b)\ge1`$, reduce the numerator $`p C_p`$ modulo $`p^{h+1}`$. One has $`A(X)^p\equiv X^p`$ and $`B(X)^p\equiv\epsilon^p`$ there. For $`\epsilon^p=\epsilon`$ this leaves $`\epsilon b(X^{2p}-1)`$, giving valuation exactly $`h`$. For $`p=2,\epsilon=-1`$ the coefficient of $`X^2`$ is two modulo $`2^{h+1}`$, giving valuation one.

For $`\delta=\pm1`$ and $`h=v_p(b-\delta)\ge1`$, put $`c=-\epsilon\delta`$. Then $`B-cA=-\epsilon(b-\delta)(X+\delta)`$. Modulo $`p^{h+1}`$, the numerator of (FR5) is
```math
 A(X)^p\big((c^p-c)A(X^p)+\epsilon(b-\delta)(X^p+\delta)\big).
```
For $`c^p=c`$ the product after dividing by $`p^h`$ is nonzero modulo $`p`$. At $`p=2`$ we chose $`h\ge2`$, so when $`c=-1`$ the first term has valuation one and the second has strictly higher valuation. Division by $`p`$ gives exactly the stated contents.

Finally, suppose along an unbounded subsequence that $`p^a\Vert j`$ with $`a>t_p`$, allowing $`p`$ to vary. The element $`\gamma=\lambda^{1/p}`$ is a degree-$`n`$ Salem number in the same field. Indeed it is a power of the primitive relative unit, generates the field since its power does, and has modulus one at each complex place. Dobrowolski's degree bound applied to $`\gamma`$ gives $`p\ll\log(b+1)(\log n/\log\log n)^3=o(n)`$. By (FR5) its residue rank is at most $`2p`$. Use (FR1) with $`J_p=1`$ for $`\gamma`$ and drop $`-\log\rho`$. This gives
```math
             (n/2-p)\log p\ \le\ p\log n+2\log\lambda .
```
The right side is $`o(n\log p)`$. For $`p\le\sqrt n`$ this follows from $`\log p\ge\log2`$, and for larger $`p`$ use $`\log p\ge(\log n)/2`$ and $`p=o(n)`$. Also $`\log\lambda\le\log(b+1)=o(n)`$. The contradiction proves (FR7). [Dobrowolski's degree bound, Theorem 1](https://doi.org/10.4064/aa-34-4-391-401).

The [exact PARI/GP verifier](verify_salem_residue_ranks.gp) checks the residue ranks in an integral basis, the index divisibilities for a product of power fields and the defect contents for the integer seeds.

These estimates constrain reductions at every fixed prime along a proposed counterexample sequence. They leave open the possibility of large residue spectra at all those primes, so the uniform Mahler gap remains unresolved.
