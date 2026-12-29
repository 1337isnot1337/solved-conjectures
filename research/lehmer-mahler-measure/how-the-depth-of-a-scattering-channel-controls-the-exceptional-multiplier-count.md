# How the depth of a scattering channel controls the exceptional multiplier count

Let $`p`$ be an odd prime, $`Q=\ln p`$, and take $`x\in\mathbb F_p^\times`$ of order greater than $`\sqrt p`$. In the binary difference walk $`v\mapsto xv+B-B'`$, the digits are independent fair bits. Open the walk at zero with all its loss ports and let $`S_x`$ be the resulting scattering matrix. At the fixed real attenuation $`a=128/129`$, write $`N_B(x)`$ for the number of eigenvalues of $`S_x(a)^*S_x(a)`$ at most $`p^{-2B}`$, with multiplicity. For any $`B\ge1`$ put $`m=\lceil BQ\rceil`$. There are absolute positive constants $`c,C`$ such that at every sufficiently large prime
```math
 \#\{x:\ \mathrm{ord}_p(x)>\sqrt p,\ N_B(x)>p^{1-\epsilon}\}
       \le \exp\!\left[C\left(1+\frac{\epsilon^2 Q}{B}\right)\right],
 \qquad
 1/Q\le\epsilon\le c,\quad \epsilon\ln(\mathrm e B/\epsilon)\le c .       \tag{1}
```
The set in (1) is covered by reductions of a common list of monic irreducible nontorsion unit polynomials of degree $`O(\epsilon Q)`$ and logarithmic Mahler measure $`O(\epsilon/B)`$. The constants in (1) also cover moving values of both parameters. In particular at the original depth $`B=1`$ the exponent of the number of exceptional multipliers is $`O(\epsilon^2)`$. As the channel depth increases, the same bound on their number gains a further factor of $`B`$ in the exponent. The fixed-depth formulation of Lehmer asks for the absence of all exceptional multipliers at some fixed $`\epsilon>0`$. [Fixed-attenuation criterion](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md)

There is also an unconditional upper bound on the count at **each** high-order multiplier, uniform in $`B\ge1`$. Put $`F(Q)=(\ln(3+Q)/\ln\ln(5+Q))^3`$. Then
```math
 N_B(x)\le 2+p\exp\!\left[-c Q\min\left\{
                  B/F(Q),\,1/\ln(2+F(Q))\right\}\right].                 \tag{2}
```
At depths of order $`F(Q)/\ln(2+F(Q))`$ this gives a stronger saving than the $`1/F(Q)`$ in the exponent at depth one. Neither (1) nor (2) gives a fixed power saving at depth one for every multiplier.

## A finite Fourier estimate for the number of channels

Write $`b_m(x)`$ for the largest number of dissociated sites in $`1,x,\ldots,x^{m-1}`$, meaning that their binary subset sums are all different. With $`r=1/a`$ let $`F_m(h)=\prod_{i=1}^m\cos^2(\pi hx^{-i}/p)`$. The following bound has no prefactor depending on the width:
```math
                        N_B(x)\le2+p e^{-b_m(x)/32}.                     \tag{3}
```
For the matrix part, delete the outgoing Fourier edges at the starts $`h`$ with $`r^m F_m(h)>1/2`$ from the full transition $`D`$. The resulting weighted shift $`D'`$ satisfies $`\|(rD')^m\|\le1/2`$, hence $`\|(I-rD')^{-1}\|\le2mr^m`$. The actual transition with the zero vertex deleted and then zero-extended differs from $`D'`$ in rank at most the number of deleted starts plus two. Its resolvent exists since $`4/r`$ is a rational noninteger and four times the punctured matrix is integral. The rank bound carries over to the difference of resolvents. The singular-value formula for the external scattering matrix at $`r`$ shows that outside this many channels the singular values are at most $`[1+2(r^2-1)mr^m]/r<p^B`$ for every sufficiently large $`p`$, uniformly in $`B\ge1`$. Indeed $`m\le BQ+1`$ and $`\ln r<1`$. The singular values at $`a`$ are their reciprocals in reverse order. [Rank comparison and external singular-value formula](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md#the-passive-scattering-matrix-and-the-exterior-resolvent)

For the counting step let $`b=b_m(x)`$, $`c_i(h)=\cos(2\pi h x^{-i}/p)`$, and $`W=\sum_{i=1}^m c_i`$. A deleted start has $`W>m/2`$ for large $`m`$, since $`F_m\le e^{-(m-W)/2}`$. Take a dissociated set of $`b`$ indices in the reversed and rescaled list $`x^{-1},\ldots,x^{-m}`$. Intersect each of its $`M=2m-1`$ translates by $`1-m,\ldots,m-1`$ with the window. The resulting sets $`J_s`$ are all dissociated and cover every site exactly $`b`$ times. For $`W_s=\sum_{i\in J_s}c_i`$ and $`t=1/4`$, the Riesz product gives
```math
 \mathbb E_h e^{tW_s}\le e^{t^2|J_s|}.
```
In fact $`e^{ty}\le(1+ty)e^{t^2}`$ for $`|y|\le1`$, and the mean of $`\prod_{i\in J_s}(1+tc_i)`$ is one by dissociation. Hölder's inequality with all exponents $`M`$ now gives
```math
 \mathbb E_h e^{t bW/M}
  \le\prod_s(\mathbb E_h e^{tW_s})^{1/M}
  \le e^{t^2 bm/M}.
```
Markov's inequality at $`W>m/2`$ costs $`\exp[-(t/2-t^2)bm/M]\le e^{-b/32}`$, proving (3).

## A rank inverse uniform over longer windows

For integers $`m\ge Q`$ and $`b_m(x)\le s\le m`$ satisfying
```math
                         s\ln(\mathrm e m/s)\le cQ,                     \tag{4}
```
one may choose a marked nontorsion unit polynomial $`P`$ with $`d=\deg P\le4s`$ and $`H=\ln M(P)\le C s/m`$. There are at most $`\exp[C(1+s^2/m)]`$ eligible marks, and as many polynomials suffice to cover them. We give the parameter choices in the rank inverse since the ratio $`m/Q`$ can grow. [Fixed-width rank inverse and its lattice estimates](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#a-lattice-cutoff-from-the-measured-rank)

Set $`w=Q/(4s)`$, $`u=m/s`$, $`k=\lfloor Q/w\rfloor`$. In the relation lattice of each width, minimize log covolume minus $`w`$ times rank, choosing maximal rank in a tie. Its minimizing span $`V_t`$ has codimension at most $`k=4s`$. Both padding maps send these spans into the next. The criterion (4) gives $`w`$ large and $`4s+1\ll cm+1`$.

To exclude full dimension for $`m\le t\le m+k+1`$, give each coordinate the integer Gaussian digit with weights proportional to $`e^{-\pi j^2/\sigma^2}`$, where $`\sigma=K e^w\sqrt{\ln(2u)}`$ for a sufficiently large absolute $`K`$. Write $`h_t`$ for the Shannon entropy of the resulting endpoint. Full dimension would make every sublattice of the rescaled dual $`e^w L_t^*`$ have determinant at least one. Poisson summation and the stable-lattice Gaussian bound give $`h_t\ge Q-O(s)`$: the excess logarithm in the maximum coset probability bound is at most $`-t\ln(1-e^{-\sigma^2 e^{-2w}/(2\mathrm e)})=O(s)`$, since $`t\le 2m`$. [Stable-lattice Gaussian bound, Corollary 4.4 and (4.6)](https://arxiv.org/abs/2610.29238)

Conversely, take a centered alphabet of odd size $`L\asymp \sigma\sqrt{\ln(2u)}`$ with a sufficiently large absolute implied multiplier. The entropy of the quotient on writing each Gaussian digit in that alphabet with a carry is $`O(1/u)`$ by its Gaussian tail. If $`Y_m`$ is the original binary support size, the wider alphabet has at most $`Y_m(L-1)^{b_m(x)}`$ endpoints, while $`\ln Y_m\le s\ln(\mathrm e m/s)`$ here by binary compression and Sauer's bound. Hence
```math
 h_m\le s\ln(\mathrm e m/s)+s[w+\ln\ln(2u)+O(1)]+O(s)\le Q/2 .
```
The last inequality uses $`sw=Q/4`$ and (4) with small absolute $`c`$. The entropy increments are decreasing by data processing and geometric rescaling, so $`h_t\le(t/m)h_m\le3Q/4`$. This excludes the full-dimensional alternative. [Wider digit bound](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md)

The positive codimensions are nonincreasing on this width interval, since adding the shift of a nonzero polynomial space raises its dimension. At two successive equal codimensions the rank inverse gives a primitive common divisor $`D_0`$ of degree at most $`k`$, marked at $`x`$. On any mask of $`v`$ sites in the original window there are at most $`e^{v\eta}`$ distinct values modulo this polynomial in any modular binary fiber, with $`\eta=C_0(1+w)e^{-2w}`$. These bounds use the Euclidean projection of the masked cube and depend on the cutoff $`w`$ and the mask size; the plateau construction uses only $`k<m`$. The full window has a modular fiber of size at least $`2^m/Y_m>e^{m\eta}`$. Two distinct words therefore agree modulo $`D_0`$, giving a signed multiple and a marked monic unit factor $`P`$. A cyclotomic factor would have conductor at least $`q>\sqrt p`$, whose totient exceeds $`4s=O(Q)`$ at large primes.

Let $`R`$ be the maximum native dissociated size at a root of $`P`$ in width $`m`$. Its dissociated mask has at least $`2^R e^{-R\eta}`$ modular outputs. The Sauer bound on the same mask implies $`R\le 3s`$ for sufficiently small $`c`$: if $`s<R/3`$, the binomial lower tail through $`s`$ is at most $`2^R e^{-R/18}`$, whereas $`\eta<1/18`$. The native dissociation density estimate gives $`R/m\ge c_0\min(1,H)`$, so $`H\le C s/m`$. [Plateau and masked projections](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#a-lattice-cutoff-from-the-measured-rank) · [Native dissociation density](periodic-dissociated-powers-and-the-mahler-gap.md)

For each degree $`d\le4s`$ the uniform Dubickas–Konyagin estimate gives at most $`\exp[O(d Cs/m+\sqrt d)]`$ polynomials under this common measure cap. At any contributing degree Dobrowolski's bound gives $`d Cs/m\gg\sqrt d`$, with absolute constants after allowing bounded degrees. Sum only through the largest contributing degree, and count at most $`d`$ roots per polynomial. This proves the claimed census. [Dubickas and Konyagin, equation (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4) · [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

## Applying the two estimates

If $`N_B(x)>p e^{-\epsilon Q}\ge4`$, (3) forces $`b_m(x)\le32(\epsilon Q+\ln2)`$. Take $`s`$ to be the ceiling of this bound. Since $`\epsilon Q\ge1`$, one has $`s\ll\epsilon Q`$. The conditions in (1), with a sufficiently small absolute constant, imply (4), so the census gives (1).

Finally for $`Q\le m\le m_0=\lceil QF(Q)/\ln(2+F(Q))\rceil`$, suppose $`b_m<c_1m/F(Q)`$. Then $`b_m\ln(\mathrm e m/b_m)\le (c_1m/F(Q))\ln(\mathrm e F(Q)/c_1)\le cQ`$ with sufficiently small $`c_1`$. The inverse gives $`d\ll Q`$, $`H\le C c_1/F(Q)`$, contradicting Dobrowolski's lower bound $`H\gg 1/F(Q)`$. This gives $`b_m\gg m/F(Q)`$ through $`m_0`$. The rank is nondecreasing at larger widths, which gives (2) by (3). The argument uses no exceptional primes or assumptions on the discriminants of the marked polynomials.
