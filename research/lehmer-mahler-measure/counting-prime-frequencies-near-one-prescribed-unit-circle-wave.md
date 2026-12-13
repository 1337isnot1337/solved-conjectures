# Counting prime frequencies near one prescribed unit-circle wave

Let $`P`$ be a monic irreducible integral polynomial of degree $`d`$ and constant coefficient $`\pm1`$, with at least one nonreal root on the unit circle. At a prime $`p`$ choose a root $`y`$ of $`P`$ modulo $`p`$. Write $`n=\lfloor\log_2p\rfloor`$, $`m=n-4`$, $`Q(T)=1-T^2-T^3`$, and $`q`$ for the positive root of $`Q`$. Let $`\widehat\mu_{p,y}(\xi)`$ denote the Fourier transform of the distribution of $`F(y)`$ when $`F`$ is uniform among ordinary width-$`n`$ binary polynomials with $`F(q)=1`$.

Fix $`\delta>0`$, suppose $`M(P)\le2-\delta`$, and let $`d=o(n/\ln n)`$. Take any scale $`h\to0`$ with $`mh^2\to\infty`$. At every such reducing prime with $`Q(y)\ne0`$, at least
```math
                 p\,M(P)^{-(m-1)}(c h/d)^d                                  \tag{1}
```
distinct frequencies satisfy
```math
          \exp(-Cmh^2)\le|\widehat\mu_{p,y}(\xi)|\le\exp(-c'mh^2) .            \tag{2}
```
The constants $`c,c',C>0`$ are absolute, and the bounds hold eventually under the displayed asymptotic conditions even as $`P`$ varies. If also $`\ln M(P)\to0`$, the number of frequencies at this decaying scale is $`p^{1-o(1)}`$. Indeed $`h\ge n^{-1/2}`$ eventually, $`d\ln(d/h)=o(n)`$, and $`\ln p\sim n\ln2`$.

## Counting a box about a single wave

Choose a nonreal root $`\alpha=e^{i\theta}`$ of $`P`$ on the unit circle. Prescribe its amplitude $`he^{i\phi}`$, prescribe the conjugate amplitude accordingly, and set the other amplitudes to zero. Choose $`\phi`$ from $`0,\pi/2`$ so that $`\sum_{t=0}^{m-1}\cos^2(t\theta+\phi)\ge m/2`$. Such a choice exists since the two sums add to $`m`$. The resulting real wave $`w_t=2h\cos(t\theta+\phi)`$ satisfies $`\|w\|_2\ge h\sqrt{2m}`$ and $`\|w\|_\infty\le2h`$.

In the coordinates of the lattice below, use the expanding amplitudes evaluated at the last site and leave all other amplitudes at the first site. Perturb each of the $`d`$ real amplitude coordinates independently in a cube of half-width $`a=h/(16d)`$ about the prescribed point. A real root contributes at most $`a`$ to the change in any phase. A nonreal pair contributes at most $`2\sqrt2 a`$. Thus the pointwise perturbation is at most $`\sqrt2 da`$, because the remaining propagation factors have modulus at most one. Every perturbed wave $`x`$ has $`\|x\|_\infty\le3h`$ and $`mh^2\le\sum_t x_t^2\le9mh^2`$. Its normalized amplitudes have total absolute value at most $`2h+\sqrt2da`$, counting the two complex conjugates separately. This is below $`1/2`$ for large $`n`$, so lattice points in this box give distinct centered prime orbits.

With unscaled unit-circle coordinates the lattice in the appendix has determinant $`\Delta=M(P)^{m-1}/(2^{r_2}\sqrt{|\mathop{\mathrm{disc}}P|}\,p)`$. Its covering radius $`\rho`$ obeys $`\rho\le(\sqrt d/2)(M(P)^{m-1}/p)^{1/d}`$. Since $`\ln p-(m-1)\ln M(P)\gg_\delta n`$ and $`d\ln n=o(n)`$, one has $`d^2\rho/h=o(1)`$ uniformly under these conditions. Voronoi cells centered at points in the cube cover its concentric cube of half-width $`a-\rho`$ up to boundaries. Consequently its lattice count is at least $`(2a-2\rho)^d/\Delta`$, which is $`(1-o(1))(2a)^d/\Delta`$. This implies (1), for example with $`c=1/16`$.

Use $`\ell=\xi Q(y)y`$ to identify the $`m`$ bulk sites with the orbit of $`\ell`$. This is a permutation of the frequencies when $`Q(y)\ne0`$. The small-phase Fourier estimate for the plastic word measure bounds its negative log magnitude above and below by positive absolute multiples of $`\sum_t x_t^2+a_0^2/Z_n`$, where $`a_0`$ is the centered residue of $`\xi Q(y)/p`$ and $`Z_n`$ is the number of accepted words. It applies here since $`3h\to0`$. The extra contribution is at most $`1/(4Z_n)`$ even if $`a_0`$ is large, and $`mh^2\to\infty`$, proving (2). [Small-phase Fourier estimate, inequality (1)](how-small-phases-accumulate-along-positive-plastic-expansions.md)

If $`Q(y)=0`$, every forward accepted word has $`F(y)=1`$, since $`Q`$ divides $`F-1`$. The reversed word law always supplies (1) and (2) in this case. Indeed $`Q(T)+T^3Q(T^{-1})=-T(T+1)`$ and $`Q(-1)=1`$, so $`Q(y^{-1})\ne0`$ in every prime field. Apply the argument to $`y^{-1}`$ and the monic reciprocal of $`P`$, which has the same Mahler measure and a nonreal unit-circle root. Reversing each word on the original $`n`$ positions multiplies its reading at $`y^{-1}`$ by $`y^{n-1}`$, permuting frequencies.

## Fixed annuli and frequencies approaching unit modulus

The same orbit count gives frequencies of bounded Fourier magnitude and frequencies approaching unit magnitude. At $`h=n^{-1/2}`$, the selected bulk energies lie between $`m/n`$ and $`9m/n`$, and the rare site contributes at most $`1/(4Z_n)`$. The same proof gives (1) and places all the selected magnitudes in one absolute closed subinterval of $`(0,1)`$ for sufficiently large $`n`$.

For any fixed $`A>0`$, take $`h=n^{-(A+1)/2}`$. Then the mesh is still $`o(h/d^2)`$, and $`mh^2`$ is asymptotic to $`n^{-A}`$. The number $`Z_n`$ grows exponentially by the accepted-word count, so $`1/Z_n=o(n^{-A})`$. Applying the same Fourier estimate and using $`1-e^{-x}\sim x`$ yields
```math
            c_1 n^{-A}\le 1-|\widehat\mu_{p,y}(\xi)|\le C_1 n^{-A}
```
at at least the number of frequencies in (1) with this value of $`h`$. In both cases the count is $`p^{1-o(1)}`$ if $`\ln M(P)\to0`$ and $`d\ln n=o(n)`$. The same reversal covers $`Q(y)=0`$. [Exponential growth of the accepted-word count](how-many-prime-readings-of-positive-representations-of-one-detect-lehmer.md#the-fixed-graph-of-positive-binary-representations)

## The lattice of conjugate amplitudes

Let $`P`$ be monic, integral and irreducible, of degree $`d`$ and constant coefficient $`\pm1`$. Let $`p`$ be a prime and $`y`$ any root of $`P`$ modulo $`p`$. For $`m\ge d`$, consider the $`m`$ consecutive centered residues of $`\ell y^t/p`$ for $`0\le t<m`$, with $`\ell\in\mathbb F_p`$. The real solutions of the recurrence $`P`$ can be written as sums of conjugate modes. Read a contracting mode's coefficient at time zero and an expanding mode's coefficient at time $`m-1`$. Optionally divide the coefficients for a conjugation-stable set of $`r`$ roots on the unit circle by a parameter $`0<\epsilon\le1`$.

In these normalized coordinates the lifts of the prime orbits form a lattice $`L`$ with covolume $`\Delta`$ and Euclidean covering radius $`\rho`$ satisfying
```math
   \Delta=\frac{M(P)^{m-1}}{2^{r_2}\sqrt{|\mathop{\mathrm{disc}}P|}\,p\epsilon^r},
   \qquad
   \rho\le \frac{\sqrt d}{2}
       \left(\frac{M(P)^{m-1}}{p\epsilon^r}\right)^{1/d}.
```
Here $`r_2`$ counts conjugate pairs of nonreal roots. The covering estimate applies to each root $`y`$ separately, including at ramified primes.

### The initial lattice and its dual

Write $`P(T)=T^d+\sum_{j=0}^{d-1}a_jT^j`$. The initial phase vectors lie in the lattice $`\Gamma=\mathbb Z^d+\mathbb Z(1,y,\ldots,y^{d-1})/p`$ of covolume $`1/p`$. Every vector extends by the forward recurrence $`x_{t+d}=-\sum_{j=0}^{d-1}a_jx_{t+j}`$. Its residues modulo integers agree with the corresponding prime orbit since $`P(y)=0`$ modulo $`p`$.

For each real root use one real amplitude $`c_\alpha`$. For each nonreal conjugate pair use the real and imaginary parts of $`c_\alpha`$ and set $`c_{\bar\alpha}=\overline{c_\alpha}`$. Let $`V`$ send amplitudes to the first $`d`$ values of $`x_t=\sum_\alpha c_\alpha\alpha^t`$. Each nonreal pair contributes the two columns $`2\Re(\alpha^t),-2\Im(\alpha^t)`$ in place of the complex Vandermonde columns. Thus $`|\det V|=2^{r_2}\sqrt{|\mathop{\mathrm{disc}}P|}`$. Let $`D`$ multiply each expanding amplitude by $`\alpha^{m-1}`$, divide the chosen unit-modulus amplitudes by $`\epsilon`$, and leave the others unchanged. Then $`L=DV^{-1}\Gamma`$ has the displayed covolume.

An element of $`\Gamma^*`$ is an integral coefficient polynomial $`h`$ of degree below $`d`$ satisfying $`h(y)=0`$ modulo $`p`$. For nonzero $`h`$, its resultant with $`P`$ is nonzero by irreducibility, and is divisible by $`p`$ by the common modular root. The corresponding vector of $`L^*`$ is $`D^{-\mathsf T}V^{\mathsf T}h`$. Put $`b_\alpha=|h(\alpha)|/|D_\alpha|`$ with $`|D_\alpha|`$ the scale in the corresponding real or complex coordinate. Each real coordinate has magnitude $`b_\alpha`$, and each complex coordinate pair has Euclidean length $`2b_\alpha`$. Consequently the squared Euclidean norm is at least $`\sum_\alpha b_\alpha^2`$ counting all $`d`$ roots. The arithmetic-geometric mean inequality gives
```math
    \lambda_1(L^*)^2 \ge d
             \left(\frac{p\epsilon^r}{M(P)^{m-1}}\right)^{2/d}.
```
Banaszczyk's Euclidean transference bound $`\rho(L)\lambda_1(L^*)\le d/2`$ proves the covering estimate. [Banaszczyk's theorem](https://doi.org/10.1007/BF01445125) · [Euclidean formulation, Section 3.1, footnote 4](https://eprint.iacr.org/2018/188.pdf#page=8)

### Counting actual prime orbits

In an amplitude region where the sum of the absolute values of all normalized modes, counting each nonreal pair twice, is strictly below $`1/2`$, the entire real sequence has $`|x_t|<1/2`$. Every contracting factor $`\alpha^t`$, expanding factor $`\alpha^{t-(m-1)}`$, and unit-circle factor has modulus at most one. Thus every counted lift gives the actual centered phases. Distinct lifts in this region give distinct prime frequencies, since equality of residues makes their first $`d`$ centered values identical. Conversely, any orbit whose centered values all have magnitude strictly below $`1/\|P\|_1`$ satisfies the recurrence over the reals: the error in each step is an integer of magnitude less than one. Starting an orbit one site later replaces $`\ell`$ by $`y\ell`$, a permutation. A further multiplier $`Q(y)`$ permutes the frequencies precisely when $`Q(y)\ne0`$.

Fix $`P`$ with $`M(P)<2`$, let $`n=\lfloor\log_2p\rfloor`$, $`m=n-4`$, and $`\epsilon=n^{-1/4}`$. Then $`\rho`$ tends to zero exponentially with $`n`$. For any fixed bounded Jordan measurable region $`E`$ the number of points therein is $`(\mathop{\mathrm{vol}}E+o(1))/\Delta`$, uniformly in $`y`$. Indeed the union of Voronoi cells centered at these points is contained in the closed $`\rho`$-neighborhood of $`E`$ and contains its $`\rho`$-interior up to cell boundaries. This yields a relative asymptotic when $`E`$ has positive volume, including for a single small angular sector strictly inside the amplitude cap.

There is a version in growing degree. For $`M(P)\le2-\delta`$ with fixed $`\delta>0`$ and $`d=o(n/\ln n)`$, the covering estimate gives $`\rho=o(n^{-A})`$ for every fixed $`A`$. In the coordinate cube $`[-c/d,c/d]^d`$ with fixed $`0<c<1/(2\sqrt2)`$ the amplitude cap holds. The same Voronoi argument sandwiches the count times $`\Delta`$ between $`(2c/d-2\rho)^d`$ and $`(2c/d+2\rho)^d`$ when $`\rho<c/d`$. Their ratio to the cube volume is $`1+O(d^2\rho/c)`$ when $`d^2\rho/c=o(1)`$. Hence this specific cube count has relative error tending to zero uniformly in the polynomials and their modular roots throughout that degree range.
