# Long power-trace deficits with normalized discriminant above one

For primes $`d\ge7`$ take
```math
 P_d(X)=X^{2d}-X^{d+1}-X^d-X^{d-1}+1,\qquad n=2d.
```
These are irreducible reciprocal units. Their Mahler measures converge to a constant strictly between one and the plastic number. There is a positive proportion of nonreal conjugates off the unit circle. Write $`D=\log|\mathop{\mathrm{disc}}P_d|/(2n)`$. Their normalized discriminants satisfy $`n e^{-2D}\to2/\varphi>1`$, where $`\varphi=(1+\sqrt5)/2`$. [Irreducibility, signature and limiting measure](small-reciprocal-measures-with-unbounded-pure-crossing-denominator.md). [Normalized discriminant computation](the-limiting-discriminant-of-the-five-term-prime-trace-family.md).

Reflect the roots $`z_i`$ to $`w_i=z_i/\max(1,|z_i|)^2`$, and put
```math
 Y_\ell=\frac{\sum_i|w_i|^{2\ell}-|\sum_iw_i^\ell|^2}{2n},
 \qquad
 T_K(S)=\frac1K\sum_{m\le K}\sum_{\substack{1\le j\le16n\\mj\notin S}}
                       \frac{e^{-j/(4n)}}jY_{mj}.
```
Fix $`0<\beta<1/3`$. On a set of primes $`d`$ of relative density one,
```math
 T_K(S)=\bigl(1/2+o(1)\bigr)\log n
 \quad\text{for all }1\le K\le \exp((\log d)^\beta),
 \quad |S|\le KD^2/(8\pi^2).
```
Thus the $`O(D)`$ first-crossing bound for this averaged statistic fails even with the filter $`n e^{-2D}>1`$ and a fixed measure ceiling strictly below the plastic number. The same holds for any fixed filter below $`2/\varphi`$. Matveev forces the normalized discriminant to diverge along a gap-closing sequence. The theorem leaves a crossing estimate in that range open. [Averaged statistic and gap criterion](the-discriminant-forces-a-high-frequency-deficit-in-short-power-traces.md). [Comparison with the one-split-place Coxeter family](long-discriminant-deficits-below-the-plastic-number.md).

## Reducedness and the two roots in each angular cell

The positive real exterior root has strictly largest modulus. In fact for a root $`e^{x+i\theta}`$ with $`x>0`$, real and imaginary parts of its equation give
```math
 \cosh(dx)\cos(d\theta)=\tfrac12+\cosh x\cos\theta,\qquad
 \sin(d\theta)=v\sin\theta,\quad v=\frac{\sinh x}{\sinh(dx)}\le1/d.
```
Put $`A=\cosh x`$. For $`\cos\theta<1`$,
```math
 (\tfrac12+A)^2(1-v^2\sin^2\theta)-(\tfrac12+A\cos\theta)^2
 =(1-\cos\theta)
 \left[A+(1+\cos\theta)\{A^2-(\tfrac12+A)^2 v^2\}\right]>0 .
```
Consequently $`\cosh(dx)<1/2+\cosh x`$ unless the root is positive real. The function $`\cosh(dx)-\cosh x`$ increases strictly for $`x>0`$. This proves the assertion. A torsion ratio of two distinct conjugates is impossible: take an automorphism carrying the first to the unique largest root. Hence the polynomials are reduced as required by the crossing criterion.

For $`x\in[0,2\pi]`$ put
```math
 W_\pm(x)=\pm\mathop{\mathrm{arcosh}}(1/2+\cos x).
```
Choose the positive real branch on $`1/2+\cos x\ge1`$ and the branch with nonnegative imaginary part elsewhere before taking the signs. The continuous periodic profiles are bounded, have bounded variation, and satisfy $`|\mathop{\mathrm{Im}} W_\pm|\le2\pi/3`$. For $`x_j=2\pi j/d`$, $`0\le j<d`$, there is one root of $`P_d`$ of each form
```math
 z_{j,\pm}=\exp(ix_j+w_{j,\pm}/d),\qquad
                 w_{j,\pm}=W_\pm(x_j)+O(1/d) .
```
All constants are uniform. The proof locates all roots by Rouché’s theorem on these disks, including the cells next to the two branch points. [Proof of the uniform parametrization](the-limiting-discriminant-of-the-five-term-prime-trace-family.md#two-roots-per-angular-cell).

## Trace estimates near and away from multiples of the trace degree

Put $`Z_\ell=\sum_i w_i^\ell`$ for the reflected root sum; here $`w_i`$ denotes the reflected root, while $`w_{j,\pm}`$ above was a logarithmic displacement. Define, independently of $`d`$,
```math
 f_y(x)=\sum_{\pm}
   \exp\{y(-|\mathop{\mathrm{Re}}W_\pm(x)|+i\mathop{\mathrm{Im}}W_\pm(x))\}
       \quad(y\ge0).
```
Its supremum is at most two and its variation is $`O(y)`$, by the Lipschitz bound on the exponential along line segments in the closed left half-plane. For $`y=\ell/d`$, the uniform displacement estimate shows
```math
 Z_\ell=\sum_{j=0}^{d-1}e^{i\ell x_j} f_y(x_j)+O(y).
```
For $`\ell=kd+e`$ with $`|e|\le d/2`$ and $`e\ne0`$, finite summation by parts with the geometric sum bounds the right side by $`O(dy/|e|+y)`$. Thus $`|Z_\ell|\ll1`$ for $`1\le\ell<d/2`$. In a band $`k\ge1`$,
```math
             |Z_\ell|/d\ll (1+k)/(1+|e|).
```
For $`e=0`$ use $`|Z_\ell|\le n`$. Near the band center use the sharper approximation
```math
 Z_{kd+e}/d=c_{k,e}+O((1+k+|e|)/d),\qquad
 c_{k,e}=\frac1{2\pi}\int_0^{2\pi} e^{iex} f_k(x)\,dx .
```
Indeed replacing $`y`$ by $`k`$ costs $`O(|e|/d)`$ pointwise by the bounded profiles; the normalized grid sum differs from the integral by the variation of its integrand divided by $`d`$. Parseval gives $`\sum_e|c_{k,e}|^2\le4`$ for every $`k`$.

## Averaging on the prime indices

Restrict to primes in $`[X,2X]`$. Put $`U=2\exp((\log(2X))^\beta)`$, $`E=\lceil U^6\rceil`$. Constants below are uniform for $`1\le m\le U`$. Bound the negative squared-trace term by
```math
 A_m(d)=\sum_{j\le16n}\frac{|Z_{mj}|^2}{nj}.
```
The band $`k=0`$ contributes $`O(\log n/n)`$. In all other bands $`1\le k\le33m`$ since $`n=2d`$, and $`1/(nj)\ll m/(kd^2)`$. For $`|e|>E`$, summing the off-center bound over all such offsets costs $`O(m\sum_{k\le33m} k/E)=O(m^3/E)`$. For $`|e|\le E`$, replace $`|Z_{kd+e}/d|^2`$ by an upper bound of $`2|c_{k,e}|^2+O((U+E)^2/X^2)`$. The total contribution of these errors is $`o(1)`$ since $`U^A=X^{o(1)}`$ for every fixed $`A`$.

The remaining terms must satisfy $`m\mid kd+e`$. Put $`g=\gcd(k,m)`$. If $`g\mid e`$ the prime lies in at most one class modulo $`m/g`$; noncoprime classes cannot occur for $`d\ge X>m`$. By Brun–Titchmarsh and the prime number theorem on $`[X,2X]`$, the relative frequency of this condition is at most $`C/\varphi(m/g)\le Cg/\varphi(m)`$, also for modulus one. Parseval therefore gives
```math
 \mathbb E_d A_m(d)\ll
 1+\frac m{\varphi(m)}
          \sum_{k\le33m}\frac{\gcd(m,k)}k
 \ll 1+\frac m{\varphi(m)}\,\tau(m)\log(2m).
```
For the last bound use $`\gcd(k,m)=\sum_{a\mid k,\,a\mid m}\varphi(a)`$. [Montgomery–Vaughan bound on primes in an interval and a residue class, section 1.4.3](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf#page=44).

The mean of $`m\tau(m)/\varphi(m)`$ for $`m\le V`$ is $`O(\log(2V))`$. To see this insert $`m/\varphi(m)=\sum_{a\mid m}\mu(a)^2/\varphi(a)`$, use $`\tau(aj)\le\tau(a)\tau(j)`$ and the elementary divisor-sum estimate. The resulting series $`\sum_a\mu(a)^2\tau(a)/(a\varphi(a))`$ converges by its Euler product. Thus each prefix mean of $`A_m`$ has expectation $`O((\log(2V))^2)`$. Nonnegativity bounds the supremum of all prefix means with $`K\le U/2`$ by twice the sum of the prefix means at dyadic endpoints up to $`U`$. Its expectation is $`O((\log(2U))^3)=o(\log X)`$. Markov's inequality with a threshold $`o(\log X)`$ larger than this expectation by a diverging factor gives a relative density-one event in each dyadic prime interval. Summing the exceptional counts over dyadic intervals gives relative density one among primes.

Finally the positive diagonal part at each $`K`$ is at most $`\tfrac12 H_{16n}`$. Uniformly for $`m\le U`$ and $`j\le d/(U\log d)`$, every reflected radius to power $`2mj`$ is $`1-O(1/\log d)`$ and the Abel weight is $`1-O(1/\log d)`$. The harmonic sum on this range is $`(1-o(1))\log n`$. The full negative squared-trace contribution is $`o(\log n)`$ on the stated prime set. Erasing $`s`$ physical frequencies removes positive diagonal weight at most $`H_s/2`$ for each dilation. Since $`D=O(\log n)`$ and $`s\le U D^2/(8\pi^2)`$, this loss too is $`o(\log n)`$. This proves the claimed simultaneous asymptotic.

## Quantitative exclusion of these angular profiles near measure one

There is an additional distinction between this counterfamily and all possible sequences with $`h=\log M\to0`$, independent of the signature. Let $`P`$ be any reduced nontorsion unit minimal polynomial of degree $`n`$ on such a sequence. Write $`x_i=\arg z_i/(2\pi)\bmod1`$, take $`c n\le q\le Cn`$ integral with fixed $`0<c<C`$, and set $`H=\lfloor h^{-1/3}\rfloor`$. For any finite union of $`p`$ rectifiable curves of total length $`A`$ on the flat unit two-torus, let $`\eta`$ be the fraction of the $`n`$ points $`(x_i,qx_i)`$ within distance $`1/H`$ of that union. Then
```math
                 \eta^2\ \ll_{c,C}\ A/H+p/H^2 .
```
The curves may depend on the polynomial. Thus a fixed positive fraction described by a bounded number of angular profiles would require total length $`\gg h^{-1/3}`$. This is necessary for measures tending to one, regardless of how rare a long initial run is on the rotation torus.

For the proof let $`\widehat\mu(k)=n^{-1}\sum_i e^{2\pi i k x_i}`$. For nonzero $`k`$ with $`|k|h/n\le1`$, the reflected power discriminant gives
```math
             |\widehat\mu(k)|^2\ll\frac{\log(2n)+|k|h}{n}.
```
Indeed use $`w_i=z_i/\max(1,|z_i|)^2`$. In the discriminant kernel at power $`|k|`$ insert the common damping factor $`\rho=e^{-1/n}`$. Its normalized pair sum after smoothing is at least $`D-(1-1/n)|k|h-O(1)`$. In the expansion, the positive diagonal terms sum to at most $`\tfrac12\log(1/(1-\rho))`$. All squared-trace terms have the same negative sign. Keeping just the first gives $`|\sum_i w_i^{|k|}|^2/n\ll\log(2n)+|k|h`$. Removing the radial weights in the normalized sum changes it by at most $`n^{-1}\sum_i|k||\log|z_i||=2|k|h/n`$. Squaring and using the prescribed size range proves the estimate. [Reflected discriminant inequality](the-discriminant-forces-a-high-frequency-deficit-in-short-power-traces.md#the-power-order-discriminant-at-the-original-radii).

Convolve the empirical measure of the $`n`$ two-dimensional points with the product of two unit-integral Fejér kernels of order $`H`$. Its Fourier coefficients at $`(a,b)`$ are $`\widehat\mu(a+bq)`$ times weights of modulus at most one, supported on $`|a|,|b|<H`$. The zero linear combination occurs only at the origin once $`q>H`$. Parseval gives a squared density norm bounded by
```math
          1+O_C(H^2\log(2n)/n+H^3h)=O_C(1).
```
Here $`Hh=o(1)`$, and the degree-dependent Dobrowolski estimate ensures $`H^2\log(2n)/n=o(1)`$. Each Fejér kernel has at least an absolute positive mass within distance $`1/H`$ of zero, by its squared sine formula on $`[-1/(2H),1/(2H)]`$. Thus the smoothed measure gives mass $`\gg\eta`$ to the $`3/H`$ neighborhood of the curves. Dividing each curve by arclength into intervals of length at most $`1/H`$ covers this neighborhood by $`O(p+HA)`$ disks of radius $`4/H`$. Its area is $`O(p/H^2+A/H)`$. Cauchy–Schwarz proves the assertion. [Voutier's explicit degree-dependent bound](https://arxiv.org/abs/1211.3110).

In the five-term family take $`q=d`$. Each plotted point is within $`O(1/d)`$ of one of two curves of uniformly bounded length: use the curves parametrized by $`(x/(2\pi),\mathop{\mathrm{Im}} W_\pm(x)/(2\pi))`$ and the root estimate in the angular cells. Both profiles have bounded variation. The estimate above rules out this explanation for a long run along any sequence approaching measure one. A proof that all long runs must have comparably short profiles would be a further inverse theorem; none is assumed here.
