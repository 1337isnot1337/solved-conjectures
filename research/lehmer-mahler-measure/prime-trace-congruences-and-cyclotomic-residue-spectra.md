# Prime trace congruences and cyclotomic residue spectra

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit, of degree $`D`$, logarithmic Mahler measure $`0<L\le1`$, logarithmic house $`H`$ and discriminant $`\Delta`$. Fix a prime $`\ell`$. Read the multiplicity of each root of $`P\bmod\ell`$ modulo $`\ell`$, retaining its remainder between zero and $`\ell-1`$. Suppose the roots with nonzero remainder have orders dividing a fixed integer $`m`$ prime to $`\ell`$. If their multiplicities vary among the primitive roots of any one order, then
```math
 L\exp\!\left(C_m H\sqrt{B\log(2D)}\right)\ge c_m,\qquad
 B=D\log D-\log|\Delta|+2(D-1)L+D .
```
The constants are positive and depend only on $`m`$, and $`D\le B\ll D\log(2D)`$. Thus this residue condition gives a uniform gap when $`H\sqrt D\log(2D)`$ is bounded, even with an arbitrary $`\ell`$th power in the reduction. Under $`|\Delta|^{1/D}\ge\kappa D`$ for fixed $`\kappa>0`$ the house condition improves to bounded $`H\sqrt{D\log(2D)}`$.

Along a sequence with $`L\to0`$ and $`H\sqrt D\log(2D)=o(\log(1/L))`$, every such bounded-order remainder must eventually have constant multiplicities on each primitive-root set. Its polynomial is a product of reductions of rational cyclotomic polynomials.

There is an explicit degree bound when the positive conjugate logarithms are spread out. Let $`r=L/H`$ be their sum divided by the largest. If $`r\ge\eta\sqrt D`$ for fixed $`\eta>0`$ under the stated residue condition, then in growing degree
```math
                 L\gg_{m,\eta}\frac{\log\log D}{\log D}.
```
Indeed the first display gives $`L\exp(C_{m,\eta}L\log(2D))\ge c_m`$. For $`L\le(\log\log D)/(2C_{m,\eta}\log(2D))`$ the left side tends to zero. With $`B=O(D)`$ the same argument gives $`L\gg (\log\log D)/\sqrt{\log D}`$. If $`r\ge\eta\sqrt D\log(2D)`$ the original bound gives a degree-independent gap without a separate bound on the house.

## Fourier energy and integer differences

Write $`T_n=\sum_i\alpha_i^n`$. Reflect exterior roots to $`1/\bar\alpha_i`$ in the disk, keep the other roots, and write $`S_n`$ for the resulting power sums. For $`K\ge D\ge2`$ one has
```math
 \sum_{n\le K}\frac{|S_n|^2}{n}
 \le 4\big(D\log K-\log|\Delta|+2(D-1)L+D\big),\qquad
 |T_n-S_n|\le 2nL e^{nH}.
```
Indeed the reflected points satisfy $`|\alpha_i-\alpha_j|\le\max(1,|\alpha_i|)\max(1,|\alpha_j|)|1-w_i\bar w_j|`$, by squaring inside the disk, inversion outside, and equality in the mixed case. Multiply over ordered distinct pairs. For $`\rho=1-1/K`$ expand $`-\log|1-\rho w_i\bar w_j|`$ and sum over all pairs. The diagonal costs at most $`D\log K`$, and $`|1-\rho z|\ge\sqrt\rho\,|1-z|`$ off the diagonal costs at most $`-D(D-1)\log(\rho)/2\le D`$. Finally $`\rho^K\ge1/4`$. The radial error sums $`2\sinh(n\log|\alpha_i|)`$ over exterior roots. The usual Vandermonde Hadamard bound $`|\Delta|\le D^D e^{2(D-1)L}`$ gives $`B\ge D`$. [Reflected Fourier energy for powers](the-integer-taylor-signs-of-all-salem-powers.md#recovering-small-measures-with-a-growing-number-of-real-pairs).

For every prime $`p`$, Frobenius gives $`p\mid T_{pj}-T_j`$. Fix $`J\ge1`$ and $`X>J`$ with $`2JX\le D`$. Suppose
```math
 2JL e^{2JXH}\le1/8,\qquad 2\sqrt{JB}+2JL e^{JH}\le X/4 .
```
Then **at most $`16JB/X`$ primes** in $`(X,2X]`$ have any discrepancy $`T_{pj}\ne T_j`$ for $`1\le j\le J`$. Indeed $`|T_j|\le X/4`$ by the energy estimate. A nonzero integer difference has absolute value at least $`p`$, while $`|T_{pj}-S_{pj}|\le p/8`$. Hence $`|S_{pj}|\ge p/2`$. Distinct primes have distinct witness indices since $`j<X`$. Each index consumes at least $`p/(4J)`$ of the energy $`4B`$. At every other prime the first $`J`$ coefficients of $`\prod_i(Z-\alpha_i^p)`$ agree with those of $`P`$ by Newton's identities. Multiplicities upon powering are allowed.

## A fixed residue characteristic

Let $`c_\zeta`$ be the remaining multiplicities on $`\mu_m`$, viewed in $`\mathbb F_\ell`$. Then $`T_j\bmod\ell=\sum_\zeta c_\zeta\zeta^j`$. These multiplicities are constant on each primitive-root set exactly when they are invariant under every power map indexed by $`a\in(\mathbb Z/m)^\times`$. The Fourier matrix on $`\mu_m`$ is invertible over $`\overline{\mathbb F}_\ell`$. Thus if invariance fails, some invertible $`a`$ and $`1\le j\le m`$ give $`T_{pj}\ne T_j\bmod\ell`$ for **every** prime $`p\equiv a\bmod m`$.

Choose $`J=m`$ and $`X=A_m\sqrt{B\log(2D)}`$. For sufficiently large fixed $`A_m`$ and then sufficiently large $`D`$ we have $`X>m`$, $`2mX\le D`$, and more than $`16mB/X`$ primes in each invertible class between $`X`$ and $`2X`$. This last claim follows by comparing $`X/(\varphi(m)\log X)`$ with $`16mB/X`$ by the prime number theorem in fixed arithmetic progressions. If $`L e^{2mXH}\le1/(16m)`$ both sieve conditions hold, as $`X/\sqrt{mB}\to\infty`$. The class just found contradicts the sieve. The remaining bounded degrees under the measure ceiling contribute a positive minimum by Northcott finiteness. [Prime number theorem in arithmetic progressions](https://kskedlaya.org/18.785/dirichlet.pdf#page=5).

Only a prefix is needed. Set $`P^*(Z)=Z^D P(1/Z)`$. If it agrees through degree $`\lfloor2mX\rfloor`$ modulo $`\ell`$ with $`F^*(Z)G(Z^\ell)`$, for a fixed monic polynomial $`F`$ with the nonconstant multiplicities above and a series $`G`$ with constant term one, the proof is identical. Logarithmic differentiation kills the second factor and preserves all needed traces.

For a reciprocal example, over $`\mathbb F_2`$ the seventeenth cyclotomic polynomial splits into
```math
 Z^8+Z^5+Z^4+Z^3+1,\qquad Z^8+Z^7+Z^6+Z^4+Z^2+Z+1 .
```
The order of two modulo seventeen is eight, and its powers give precisely the quadratic residues. Negation preserves each orbit. The sums of the roots of the two irreducibles are different in $`\mathbb F_2`$ because their joint sum is one. If the remaining factor is one of these, then for every prime quadratic nonresidue $`p\bmod17`$ the integer $`T_p-T_1`$ is odd and divisible by $`p`$. [Exact checks on six reciprocal examples](verify_prime_trace_residue_spectra.gp). Here the sieve needs only $`J=1`$.

## Growing residue orders

For any fixed $`A>0`$ and $`m\le(\log(2D))^A`$, the same argument gives, for sufficiently large $`D`$ depending on $`A`$,
```math
       mL\exp\!\left(2mXH\right)>1/16,\qquad
       X=10\sqrt{m\varphi(m) B\log(2D)}
```
whenever the residual multiplicities are not cyclotomic. Indeed $`2mX\le D`$ and $`\log X\asymp\log D`$ uniformly in this range. The Siegel–Walfisz theorem supplies at least $`X/(2\varphi(m)\log X)`$ primes in each eligible dyadic progression. The choice of $`X`$ makes this more than $`16mB/X`$. Also $`X/\sqrt{mB}\to\infty`$. The preceding sieve now gives the inequality. [Siegel–Walfisz theorem](https://kskedlaya.org/ant/chap-errorbounds2.html).

In particular, fix $`\epsilon>0`$. For any sequence with $`L\to0`$ and $`H\le D^{-1/2-\epsilon}`$, the multiplicities must eventually be cyclotomic **simultaneously for every eligible conductor $`m\le1/(32L)`$ and every residue characteristic coprime to it**. Dobrowolski gives $`1/L\ll\log^3(2D)`$. Thus $`mXH\ll m^2 D^{-\epsilon}\log(2D)=o(1)`$ uniformly, contradicting the last display if the multiplicities vary. The same conclusion applies if only the required trace prefix comes from such a noninvariant residue spectrum. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401).

Full power substitution explains a limitation of this bound. The house of $`P(Z^k)`$ has logarithm $`H/k`$ while its measure is unchanged. If $`\ell\mid k`$ its reduction is an $`\ell`$th power. If $`\ell\nmid k`$ and the original remainder is nonempty with least conductor $`m_0`$, the new remainder has least conductor exactly $`km_0`$. Each residual root of order $`d`$ has a primitive $`kd`$th root among its preimages: lift its exponent modulo $`d`$ to an integer coprime to $`kd`$. All lifts preserve multiplicity by separability. Moreover at any prime $`p\nmid k`$ the traces at indices $`pj,j`$ both vanish unless $`k\mid j`$, by summing over the full fibers. Thus making the house small by extraction can enlarge both the required residue orders and the first index detecting them.

## Integral Möbius coefficients on a dyadic interval

Let $`A_n=n^{-1}\sum_{d\mid n}\mu(n/d)T_d`$. These integers are the exponents of $`1-Z^n`$ in the formal Euler product of $`P^*`$. For $`X\ge2`$ and $`K=\max(D,\lceil2X\rceil)`$,
```math
 \sum_{X\lt n\le2X}|A_n|
 \ll \sqrt{\big(B+D\log(K/D)\big)\log(2X)}+XL e^{2XH}.
```
For $`d\le2X`$ the sum of $`1/n`$ over multiples of $`d`$ in this interval is at most $`2/d`$. Therefore Möbius inversion costs at most $`2\sum_{d\le2X}|S_d|/d`$ for the reflected terms, bounded by Cauchy–Schwarz and the energy estimate. The radial errors cost at most $`4L\sum_{d\le2X}e^{dH}`$. In particular the density of nonzero $`A_n`$ tends to zero whenever $`X/\sqrt{D\log(2DX)\log(2X)}\to\infty`$ and $`L e^{2XH}\to0`$. At larger strides every nontorsion unit forces exponentially large individual coefficients. [Excursions on every prime-power tower](large-integral-trace-differences-on-every-prime-power-tower.md).

The exponent $`1/2`$ of the degree in this energy test cannot decrease uniformly for integral polynomials allowing cyclotomic factors. For an integer $`X`$ take $`\prod_{X\lt n\le2X}\Phi_n`$. Its degree is $`\sum_{X\lt n\le2X}\varphi(n)\asymp X^2`$. Every index in that interval has Euler exponent one, since it divides no other order in the product. For unrestricted Lehmer the residual orders can grow and the logarithmic house can exceed the scale treated by the sieve.
