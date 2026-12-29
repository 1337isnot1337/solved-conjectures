# Recovering a prescribed factor by choosing signs from the current state

Let $`F`$ be a monic integral unit polynomial and write $`s=\log M(F)>0`$. Denote by $`b(F)`$ the limiting natural logarithm per digit of the number of distinct residue classes of binary words modulo $`F`$. The limit exists by submultiplicativity. For every $`0<c<\pi/2`$, uniformly in degree and multiplicities,
```math
 0\le s-b(F)\le C_c e^{-c/s}\qquad(s\longrightarrow 0).
```
This counts distinct values with both signs available. The proof chooses their probabilities using the current point in a real vector space. Independent uniform signs give a separate Shannon entropy estimate. [Binary entropy and the stable companion construction](binary-entropy-at-small-mahler-measure.md).

Fix $`0<\eta<\pi/6`$. For every sufficiently large degree $`d`$, a prescribed monic irreducible $`P`$ with $`0<m(P)=\log M(P)`$ and
```math
        m(P)\log\log d\le\pi/6-\eta
```
is itself the entire noncyclotomic part of the gcd of two polynomials with coefficients in $`\{-1,0,1\}`$, with multiplicity one. Every reciprocal signature is allowed.

## Routing a compressed Gaussian into two translates

Put $`a=e^{-s}`$, $`h=\sqrt{\pi s}`$, and let $`\phi_a`$ denote the centered Gaussian density with standard deviation $`a`$, with $`\phi=\phi_1`$. Given a point with density $`\phi_a`$, one can move it either left or right by exactly $`h`$ so the resulting density is at most $`(1+\varepsilon_s)\phi`$ almost everywhere, where $`\varepsilon_s\le C_c e^{-c/s}`$ for all sufficiently small $`s`$.

Fix $`0\le z<2h`$, write $`x_j=z+2hj`$ for $`j\in\mathbb Z`$, and require that for every finite interval $`I=[l,n]`$ of indices,
```math
 \sum_{j=l}^n \phi_a(x_j)\le
 (1+\varepsilon_s)\sum_{j=l-1}^n \phi(x_j+h).
```
These capacity tests suffice constructively. Write $`u_j=\phi_a(x_j)`$, $`v_j=(1+\varepsilon_s)\phi(x_j+h)`$, and define
```math
 r_j=\max\left(0,\sup_{l\le j}\sum_{i=l}^j(u_i-v_{i-1})\right).
```
The interval bounds give $`r_j\le v_j`$, while $`r_j=\max(0,r_{j-1}+u_j-v_{j-1})\le u_j`$. Send $`r_j`$ right and $`u_j-r_j`$ left. Slot $`x_j+h`$ receives $`r_j+u_{j+1}-r_{j+1}\le v_j`$. The rightward probability $`r_j/u_j`$ is measurable by the countable supremum and the unique choice of $`z\in[0,2h)`$. Integrating over $`z`$ gives the continuous routing.

For an interval entirely to the right of $`2h`$, send each source inward to its own left slot. Indeed
```math
 \log\frac{\phi_a(x)}{\phi(x-h)}
    =s-\tfrac12(a^{-2}-1)x^2-hx+h^2/2<0\quad(x\ge2h)
```
since $`h^2=\pi s`$. Reflection handles the left intervals. Any remaining interval contains a source in $`[-2h,2h]`$, so its target sum is at least $`\phi(3h)`$.

For a remaining interval compare first the sums on both whole lattices. Poisson summation of the Gaussian gives an absolute difference at most
```math
 \frac{2}{h}\sum_{k\ge1}\exp\left(-\frac{\pi^2a^2 k^2}{2h^2}\right).
```
The right excluded sources start at $`x_{n+1}\ge0`$, paired with the right excluded targets at $`x_{n+1}+h`$ and beyond. Since
```math
 \log\frac{\phi_a(x)}{\phi(x+h)}
 =s-\tfrac12(a^{-2}-1)x^2+hx+h^2/2\ge0
 \qquad\left(0\le x\le R=\frac{2h}{a^{-2}-1}\right),
```
the excluded target excess is bounded by the sum of $`\phi(x+h)`$ for $`x>R`$. Monotonicity on the half-line and the Gaussian tail integral bound this sum by $`C(1+1/h)e^{-R^2/2}`$ for $`R\ge1`$, uniformly in the lattice translate. The left tail has the same bound by reflection. Thus the whole-lattice error plus both tail errors bounds source excess on every central interval. Divide by $`\phi(3h)`$ to obtain relative excess. The two exponents satisfy
```math
 s\frac{\pi^2a^2}{2h^2}\longrightarrow\frac\pi2,\qquad
 s\frac{R^2}{2}=\frac{2\pi s^2}{(e^{2s}-1)^2}\longrightarrow\frac\pi2 .
```
The polynomial prefactors are absorbed by fixing $`c<\pi/2`$. This proves the capacity tests.

## Volume of reachable word translates

Let $`A`$ be the normalized real companion on the contracting roots of $`F`$, counting multiplicity. It has $`|\det A|=a`$ and $`AA^\mathsf T=I-(1-a^2)vv^\mathsf T`$ for a unit cyclic $`v`$, by the stable Gramian identity. Choose orthonormal coordinates starting with $`v`$. The image under $`A`$ of standard Gaussian measure $`\gamma`$ has first coordinate of density $`\phi_a`$ independent of the other standard coordinates. Apply the scalar routing to this first coordinate. The resulting transition $`y\mapsto Ay\pm hv`$ sends $`\gamma`$ to a measure at most $`(1+\varepsilon_s)\gamma`$. Positivity of the transition on measures yields the corresponding $`N`$-step upper bound $`(1+\varepsilon_s)^N\gamma`$.

Start with $`\gamma`$ restricted to a fixed ball $`B`$ of mass at least one half, using its original unnormalized density. After $`N`$ steps the mass is unchanged, and its support lies in translates of $`A^N B`$ by the reachable length-$`N`$ word sums. The number of distinct translations is at most the binary residue count $`D_N(F)`$, since $`F(A)=0`$ and binary digits are affinely equivalent to signs. With $`r`$ the stable dimension,
```math
 \tfrac12\le (1+\varepsilon_s)^N(2\pi)^{-r/2}|B|a^N D_N(F).
```
Taking the growth rate gives $`b(F)\ge s-\log(1+\varepsilon_s)`$. The lattice count in the stable-companion reference gives $`b(F)\le s`$.

## Recovering the original irreducible polynomial

Put $`m=m(P)`$ and write $`G_1(P)`$ for the monic gcd of the nonzero signed multiples of height at most one. For $`m`$ small, this gcd divides a monic unit multiple $`U`$ of degree at most $`C d\log(2d)`$. The bounded-digit estimate gives $`m\le s=m(G_1(P))<5m/2`$. Equality of binary word residues modulo $`P`$ is exactly equality modulo the common gcd, since word differences have height at most one. Hence $`b(G_1(P))=b(P)\le m`$. [Gcd and degree bounds](recovering-small-mahler-factors-from-bounded-digit-relations.md).

The exponential estimate first implies $`s/m\to1`$. Indeed $`(s-m)/s\to0`$ uniformly as $`s\to0`$. Applying it with any slightly larger exponent $`c'<\pi/2`$ and using this ratio yields
```math
   0\le m(G_1(P))-m(P)\le C_c e^{-c/m(P)}
   \qquad(0\lt c<\pi/2)
```
for sufficiently small $`m(P)`$. If there is another noncyclotomic factor, counting an additional copy of $`P`$ as another, its degree $`D`$ is at most $`C d\log(2d)`$ and its logarithmic measure is at least $`c_0/\log^3(2D)`$ by Dobrowolski. Choose $`c`$ strictly between $`3(\pi/6-\eta)`$ and $`\pi/2`$. Under the stated degree hypothesis the exponential upper bound is $`O((\log d)^{-3-\delta})`$ for some $`\delta>0`$, while the lower bound is $`\gg(\log d)^{-3}`$. This excludes every extra factor for all large $`d`$. The finite block presentation of the gcd now gives two actual signed polynomials. Inserting them in the palindromic block construction also gives one height-one polynomial containing the prescribed $`P`$ and exactly one other noncyclotomic irreducible factor, which is nonreciprocal. The degree condition is needed for this conclusion about a prescribed input. A uniform lower bound for $`m(P)`$ is still open. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401). [Single signed polynomial](isolating-a-small-reciprocal-factor-in-an-almost-littlewood-polynomial.md).

## Extra factors over fields of small relative degree

Let $`\alpha`$ be a root of $`P`$, $`K=\mathbb Q(\alpha)`$, and fix $`A\ge0`$. Under the weaker degree condition
```math
         m(P)\log\log\log d\le\pi/6-\eta ,
```
for sufficiently large $`d`$, no extra nontorsion root $`\beta`$ of the signed gcd with $`[K(\beta):K]\le(\log d)^A`$ can be multiplicatively independent of $`\alpha`$. In particular, if every power of $`\alpha`$ generates $`K`$ and its class is primitive modulo roots of unity in the unit group of $`K`$, every extra positive-measure factor must generate an extension of $`K`$ of degree greater than $`(\log d)^A`$ when one of its roots is adjoined.

Indeed let $`e=[\mathbb Q(\beta):\mathbb Q]`$, $`r=[K(\beta):K]`$ and $`b=\log M(\beta)`$. For an extra factor, $`b\le C_c e^{-c/m(P)}`$ for every $`c<\pi/2`$ in the small-measure range above. For multiplicatively independent $`\alpha,\beta`$ the two-variable height theorem of Amoroso and David gives
```math
 \frac{m(P)}{d}\frac{b}{e}\gg\frac1{dr\,(\log(3dr))^{C_0}}
```
with absolute constants. [Amoroso and David's product bound, equation (12) in Smyth's survey](https://arxiv.org/pdf/math/0701397#page=5). Under the relative-degree hypothesis and $`m(P),b\le1`$, this forces $`e\ll_A(\log d)^{A+C_0}`$. Dobrowolski therefore gives $`b\gg_A(\log\log d)^{-3}`$. Choosing $`3(\pi/6-\eta)<c<\pi/2`$ contradicts the exponential upper bound as before. The degree condition guarantees that $`m(P)`$ tends to zero in this comparison.

For a dependent $`\beta`$, the additional primitivity assumptions instead give $`b\in m(P)\mathbb Z_{>0}`$ by taking the field norm of a power relation. The exponential bound is strictly smaller than $`m(P)`$ for sufficiently small positive $`m(P)`$. This also excludes a second copy of $`P`$. [Quantization on the rational unit line](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#simultaneous-power-substitutions-and-units-on-the-same-rational-line).
