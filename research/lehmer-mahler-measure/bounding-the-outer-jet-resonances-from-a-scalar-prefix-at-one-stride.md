# Bounding the outer jet resonances from a scalar prefix at one stride

Let $`x`$ have order $`q`$ modulo an odd prime $`p`$. Two independent fair binary words of width $`j`$ have the same scalar endpoint at $`w`$ with probability $`u_j(w)`$. Write $`E_j(w)=-\ln u_j(w)`$. The walk whose spectrum we count is at the **original** multiplier $`y=x+\varepsilon`$ in $`\mathbb F_p[\varepsilon]/(\varepsilon^2)`$. Each step multiplies by $`y`$ and adds $`0,1,-1`$ with probabilities $`1/2,1/4,1/4`$. Multiply the row of the physical origin by $`\omega`$, with $`|\omega|\le1`$, to obtain $`D_\omega`$. At $`\omega=0`$ its nonzero spectrum is that of the matrix with the origin deleted. Count eigenvalues with algebraic multiplicity.

Put $`Q=\ln X`$ in a dyad $`X<p\le2X`$, $`D_*=\lfloor Q/(100\ln(2Q))\rfloor`$, $`n=\lceil\log_2 p\rceil`$ and $`F(d)=(\ln(10+d)/\ln\ln(10+d))^3`$. Outside $`O(X^{1/2})`$ rational primes in each sufficiently large dyad, the estimates below hold simultaneously at every specified width, stride, multiplier and feedback. For an integer $`k`$ put $`w=x^k`$ and $`a=\min_{j\in\mathbb Z}|k-jq|`$. Suppose that
```math
 1\le L\le D_*,\qquad \mathrm{ord}_p(w)>2L^2,\qquad E_L(w)\le L/2.
```
Then $`a\ge1`$ and the unsigned count of actual outer resonances satisfies
```math
 \#\{\lambda\in\mathrm{Spec}(D_\omega):|\lambda|\ge e^{-1/2048}\}
       \ll aQ F(L).                                                     \tag{1}
```
If $`aL\le D_*`$, the upper bound in (1) improves to $`O(QF(aL))`$. Under Lehmer's conjecture this last bound is $`O(Q)`$, uniformly even for growing strides. Another sufficient finite test uses the ordinary full width at $`w`$. If $`\mathrm{ord}_p(w)>2D_*^2`$ and $`E_n(w)\le cQ\ln\ln Q/\ln Q`$ for a sufficiently small absolute $`c>0`$, then (1) holds with $`F(D_*)`$ in place of $`F(L)`$. This test requires no supplied polynomial or prefix.

## A common contraction bound for every source in the degree budget

Take any monic irreducible nontorsion unit polynomial $`P`$ of degree $`d\le D_*`$ and $`0<H=\ln M(P)\le\ln2`$. For every marked reduction $`z`$ at primes outside the one exceptional set, the unpunctured first-jet transition at $`z`$ satisfies
```math
 T=\left\lceil\frac{9Q}{4H}\right\rceil,\qquad
 \|D_\perp(z)^T\|\le e^{-sT},\qquad s=1/512,                          \tag{2}
```
where the norm is on the orthogonal complement of the constants. No order cutoff occurs in (2).

For a native first-jet character let $`A_T=\pi^2\sum_{i\lt T}\|\chi(\alpha^i,i\alpha^{i-1})\|_{\mathbb R/\mathbb Z}^2`$ for a root $`\alpha`$ of $`P`$. Its Gaussian integral at tilt $`t=64H`$ is at most $`e^{-\gamma T}`$, where
```math
 b=\lceil1/(4H)\rceil,\qquad \sigma^2=tb/2,\qquad
 \gamma=b^{-1}\ln(D_\sigma/D_{\sigma e^{-2bH}}),\qquad
 D_v=\sum_{j\in\mathbb Z}e^{-j^2/(2v^2)}.
```
For the scalar integral the exponent $`\gamma_1`$ has $`bH`$ in place of $`2bH`$. Since $`1/4\le bH\le1/4+\ln2`$, the smaller squared variance $`32bH e^{-4bH}`$ exceeds $`.69`$. Poisson summation bounds the loss from the continuous Gaussian ratio by $`b^{-1}\ln(1+2/(\exp(2\pi^2\cdot.69)-1))<.01H`$. Thus $`\gamma>1.99H`$ and $`\gamma_1>.99H`$. [Native first-jet and scalar Gaussian integrals](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md#separating-the-two-coordinates-at-different-scales)

Use $`v=s/(100\pi^2)`$. For $`HT\ge2Q`$ the trace boxes of the same integral proof need no additional shrinkage. In each embedding use radii $`a_\tau=(v/(8d))\min(1,|\tau\alpha|^{-(T-1)})`$ for the value coordinate and $`a_\tau/(T+1)`$ for the derivative. Each box changes the energy by at most $`\pi^2 vT`$. Twice either coordinate box has norm product at most $`(v/(4d))^d e^{H-HT}`$. A nonzero difference of finite trace characters from primes in the dyad has norm at least $`(4X^2|\mathrm{disc}(P)|)^{-1}`$ by the trace-dual evaluation-ideal index, with $`|\mathrm{disc}(P)|\le d^d e^{(2d-2)H}`$. Thus overlapping derivative coordinates agree, and a nonzero derivative character determines its prime, mark and derivative coefficient by evaluation at $`1,\alpha`$. The value coordinate then separates the remaining characters. For zero derivative coefficient use the single scalar box. The same index argument applies at ramified primes. The Haar volume lower bound is $`(v/(8d))^{2d}(T+1)^{-d}e^{-2HT}`$, and in the scalar case $`(v/(8d))^d e^{-HT}`$. [Box separation and Haar volumes](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md#separating-the-two-coordinates-at-different-scales)

For each source the number of nonzero marked characters with $`A_T\le sT`$ is consequently at most
```math
 2(8d/v)^{2d}(T+1)^d\exp[(.01H+t(s+\pi^2v))T].
```
Dobrowolski gives $`H^{-1}\ll F(d)`$, so the logarithm of the prefactor is at most $`(.03+o(1))Q`$. The exponential costs at most $`((9/4)(.01+1.01/8)+o(1))Q`$ in logarithm. Dubickas and Konyagin count all the polynomials of degree at most $`D_*`$ and measure at most two by $`\exp(O(D_*+\ln(2D_*)))=e^{o(Q)}`$. Removing the primes of all bad characters costs $`O(X^{1/2})`$. The Fourier shift has product weights $`\prod_{i\lt T}\cos^2(\pi\chi(y^i))\le e^{-A_T}`$, proving (2). [Uniform number of bounded-measure polynomials](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md) · [Dobrowolski's bound](https://doi.org/10.4064/aa-34-4-391-401)

## Passing from the observed scalar law to the original first jet

Scalar returns are invariant under inversion of the multiplier by reversing the words. Use $`z=x^a`$, equal to $`w`$ or $`w^{-1}`$. The prefix test gives a nonzero signed difference vanishing at $`z`$, since without one $`E_L=L\ln2`$. Trim its initial monomial and select any irreducible marked factor $`P`$. It is monic with unit constant term and $`M(P)\le\sqrt L`$. For any other signed difference $`G`$ of width $`L`$ not divisible by $`P`$, its nonzero resultant has absolute value at most $`L^d M(P)^L\le L^{3L/2}<p`$. Hence the whole scalar partition at that width agrees with the native one. The order assumption excludes cyclotomic factors. The native scalar Gaussian at $`t=b=1`$ gives $`E_L/L\ge\ln(D_{1/\sqrt2}/D_{1/(2\sqrt2)})>1/2`$ if $`H\ge\ln2`$. Thus (2) applies. Alternatively the original-width inverse at the scalar observation gives a marked irreducible unit factor with $`d\ll E_n/\ln(2+n/E_n)\le D_*`$ (choosing the absolute threshold constant small enough) and $`H\ll E_n/n<\ln2`$ under the stated full-width test. Again the order assumption excludes torsion. [Scalar prefix lifting](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes) · [The original-width inverse, (1)](what-many-simultaneous-power-relations-cost-in-one-binary-word.md)

Split the original $`aT`$ Fourier product into its $`a`$ residue classes. Their generator is $`y^a=x^a+a x^{a-1}\varepsilon`$. Since $`1\le a\le q/2<p`$, its derivative coefficient is a unit. For the class starting at $`i`$ the character on the target jet is obtained from the original character by multiplication by $`y^i`$ and the invertible substitution $`\varepsilon\mapsto a x^{a-1}\varepsilon`$. Every nonprincipal character therefore stays nonprincipal in every class. By (2),
```math
                        \|D_\perp(x)^{aT}\|\le e^{-saT}.               \tag{3}
```
Thus the stepwise decay exponent is uniform in the stride.

Write $`B=aT`$ and $`V(z)=\sum_{j\ge0}(D^j(0,0)-p^{-2})z^j`$ for the original walk. In $`|z|\le e^{s/2}`$ the block bound gives $`|V(z)|\le B e^{sB/2}/(1-e^{-sB/2})`$. The physical relative determinant is
```math
 J_\omega(z)=(1-z)[\omega+(1-\omega)V(z)]+(1-\omega)p^{-2},
 \qquad J_\omega(0)=1.
```
The centered closed determinant has no zero in this disk. Its product with $`J_\omega`$ is the feedback determinant. Jensen's formula gives $`O(B)=O(aQ/H)`$ reciprocal eigenvalues through $`|z|=e^{s/4}`$, uniformly in the passive feedback. This proves (1). [Physical cofactor and Jensen count](how-many-jet-resonances-can-approach-the-unit-circle.md#counting-the-outer-eigenvalues)

There is also a degree-sensitive version. Choose any marked irreducible factor $`R`$ of $`P(T^a)`$, with root $`\xi`$. Write $`e=[\mathbb Q(\xi):\mathbb Q(\xi^a)]`$. Its degree is $`ed`$ and its log measure is $`eH/a`$ by the power formula for absolute height. It is a nontorsion unit. Whenever $`ed\le D_*`$, apply (2) directly at $`x`$ to get the stronger upper count
```math
                  O\!\left(\frac{aQ}{eH}\right)
                         \quad\text{and}\quad O(Q F(ed)).              \tag{4}
```
This applies to every such factor on the same prime set. In particular $`e\le a`$ yields the stated improvement when $`aL\le D_*`$.

For one purely finite equivalence, fix $`0<\eta<1-e^{-1/2048}`$ and any prescribed $`L(p)\to\infty`$ with $`2L(p)\le D_*`$. On a density-one set of primes, require $`O_\eta(\ln p)`$ nonreal hard-hole eigenvalues in $`|1-\lambda|<\eta`$ at every $`x`$ of order greater than $`\sqrt p`$ passing the scalar prefix test at $`x^2`$. Lehmer's conjecture implies this by (4). Conversely, if nontorsion units have arbitrarily small measures, take fixed units $`\alpha`$ of successively smaller $`H>0`$. At $`\alpha^2`$ the support has size at most $`(C_\alpha L)^{\deg\alpha}\exp(2HL)`$, so every sufficiently long prefix passes in all reductions. Each fixed source has high-order reductions in a positive proportion of every sufficiently large dyad. Choose the dyads successively large to include these sources in a growing degree budget $`o(Q/\ln Q)`$, also including one signed difference for each source, and to meet both density-one sets. The scaled hard-hole line at the original multiplier puts $`(1+o(1))Q/(\pi\sqrt H)`$ nonreal eigenvalues within radius $`\sqrt H`$, contradicting the bound. [The scaled first-jet line and its nonreal count](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md)

## Moderate collision rates beyond the original degree budget

There is an unconditional family where the stride test applies and the original multiplier has no monic algebraic host of Mahler measure at most two even up to degree $`U=\lfloor Q/\sqrt{\ln(2Q)}\rfloor`$. At a positive proportion of the primes in every sufficiently large dyad there are $`\gg U/\ln U`$ distinct such multipliers of order greater than $`\sqrt p`$. Their first $`U`$ powers are dissociated. Nevertheless their original-width scalar collision costs satisfy $`E_n(x)/n\to h_1`$ uniformly in this family, with $`0<h_1\le\ln(1.1763)<.163`$. For the first jet the corresponding limit is $`h_2`$, with $`h_1\le h_2\le2\ln(1.1763)`$. For every passive opening there are $`O(UQ)`$ resonances through the annulus in (1), and exactly one outside $`|\lambda|\le1-c_1/U`$ for an absolute $`c_1>0`$.

Let $`\tau`$ be Lehmer's Salem number, $`P`$ its degree-ten minimal polynomial, and $`H_0=\ln\tau`$. The constants $`h_l`$ above are the native return exponents for the remainders modulo $`P^l`$, $`l=1,2`$. They exist by concatenation. The native scalar Gaussian ensures $`h_1>0`$, and the two embedding-coordinate support boxes give $`h_l\le lH_0`$. There is a high-order reduction $`w`$ of $`\tau`$ at a positive proportion of each sufficiently large dyad. For all sufficiently large prime strides $`k`$, $`P(T^k)`$ is irreducible: the nonzero class of $`\tau`$ in the free unit group modulo torsion is divisible by only finitely many primes, so the prime-degree binomial criterion applies over $`\mathbb Q(\tau)`$. [Native jet exponents and support bounds](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md#a-common-sieve-and-the-native-coefficients) · [The Salem number, high orders, and the radical irreducibility argument](what-a-short-relation-at-a-power-proves-at-the-original-multiplier.md#a-numerical-obstruction-at-high-multiplicative-order)

There are $`M\asymp U/\ln U`$ prime strides in $`[U,2U]`$. Outside $`o(X/\ln X)`$ primes in the dyad at least half of them do not divide $`p-1`$. Indeed, prescribing half as divisors imposes one congruence modulo a product at least $`e^{cU}`$, and there are at most $`2^M=e^{o(U)}`$ such prescriptions. For every remaining stride coprime to $`p-1`$, take the unique $`x`$ with $`x^k=w`$. It has the same order as $`w`$ and the resulting $`x`$ are distinct: a common $`x`$ would have order dividing the nonzero difference of two strides. The fixed source $`P`$ in (2) now gives (3) at $`B=k\lceil9Q/(4H_0)\rceil=O(UQ)`$.

Put $`R=P(T^k)`$. Exclude primes dividing $`\mathrm{Res}(R,G)`$ for one of these strides and any nonzero signed word $`G`$ of width $`U`$, or any normalized monic polynomial of degree at most $`U`$ and measure at most two. All resultants are nonzero by irreducibility and degree. There are $`e^{O(U)}`$ tests by the bounded-measure count, and $`\ln|\mathrm{Res}(R,G)|=O(Q^2)`$ since $`\|G\|_1\le2^{U+1}`$. This excludes $`e^{o(Q)}`$ rational primes and proves both claims about the original powers and their possible hosts.

For the random signed difference $`W`$ of full width $`n`$, the native return modulo $`R^l`$ implies the modular return of order $`l`$ at every root $`x`$. If the converse fails, one of $`W,W'`$ does not vanish at a root of $`R`$ but vanishes at $`x`$ (use only $`W`$ for $`l=1`$). The corresponding nonzero integer resultant has log modulus at most $`O(k\ln(2n)+nH_0)`$. For each word the number of possible primes summed across all these strides is $`Q^{O(1)}`$. Average over the words at each of the at most two widths $`n`$ in the dyad. Outside $`O(X^{2/3}Q^{O(1)})`$ further primes, the probability of any such extra return is at most $`X^{-2/3}`$, simultaneously at all the roots, strides and both observations.

Native divisibility by $`P^l(T^k)`$ is exactly divisibility by $`P^l`$ on each lane polynomial: use the free basis $`1,T,\ldots,T^{k-1}`$ over $`\mathbb Z[T^k]`$. The independent lanes have widths $`\lfloor n/k\rfloor`$ and $`\lceil n/k\rceil`$, both tending to infinity uniformly. Their product of return probabilities is $`\exp[-(h_l+o(1))n]`$. Since $`2H_0<(2/3)\ln2`$, the extra modular probability is negligible relative to this product. This proves both assertions about the observed rates.

For the outermost pole let $`u_j`$ now denote the original modular jet returns and $`v_j=u_j-p^{-2}`$. The positive limiting entropy gives $`u_n\le e^{-c_2 n}`$. Concatenation and monotonicity imply $`u_j\le e^{-c_2 j/2}`$ for $`1\le j\le n`$. For $`n<j<B`$ use $`v_j\le u_n`$, and for the rest use $`v_{aB+i}\le e^{-saB}v_i`$ for $`0\le i<B`$. On $`|z|\le e^{c_3/U}`$ these estimates bound both $`V(z)`$ and $`V'(z)`$ by absolute constants if $`c_3`$ is small: the intermediate contribution to the derivative is at most $`B^2 e^{-c_2 n+c_3B/U}`$, and whole blocks afterwards decay geometrically. Set $`z'=e^{-2c_3/U}z`$. The ordinary return series $`U_0(z')=V(z')+p^{-2}/(1-z')`$ is bounded at $`|z'|`$, so its first-return series $`F_0`$ has $`|F_0(z')|\le F_0(|z'|)\le1-c_4`$. Consequently $`\omega+(1-\omega)V(z)`$ differs by $`O(U^{-1}+U/p^2)`$ from $`(1-\omega F_0(z'))/(1-F_0(z'))`$, whose modulus is at least $`c_4/2`$. On every circle of radius $`1+c_5/U`$ inside this disk for fixed $`0<c_5<c_3`$, Rouché's theorem in the cofactor counts exactly one zero. Taking the boundary radius $`(1-c_1/U)^{-1}`$ for a sufficiently small fixed $`c_1`$ gives the claimed eigenvalue count. [Radial renewal comparison for passive feedback](how-many-jet-resonances-can-approach-the-unit-circle.md#exactly-one-pole-in-the-outermost-band)
