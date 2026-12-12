# Total-variation cutoff at degree-one primes of a fixed algebraic unit

Let $`K=\mathbb Q(\alpha)`$ for a fixed nontorsion algebraic unit of degree $`d`$. Set $`H=\log M(\alpha)`$ and let $`h`$ be the Shannon entropy rate, in nats per digit, of the ordinary sum $`S_n=\sum_{i=0}^{n-1}\epsilon_i\alpha^i`$ with independent fair binary digits. Reduce this sum at a degree-one prime ideal of $`K`$ over $`p`$. When the minimal polynomial is reciprocal, there is a second observable in $`E=\mathbb Q(\alpha+\alpha^{-1})`$,
```math
              T_n=\sum_{i=1}^{n}\epsilon_i(\alpha^i+\alpha^{-i}).
```
Reduce it at a degree-one prime ideal of $`E`$, including when its lifts to $`K`$ have degree two. Write $`\mu_{p,n}`$ for either law, $`u_p`$ for uniform measure on $`\mathbb F_p`$ and $`\|\nu-u_p\|_{\mathrm{TV}}=\frac12\sum_y|\nu(y)-1/p|`$.

**Fixed-source cutoff.** If $`2h>H`$, the total-variation cutoff for both laws is at $`(\log p)/h`$. More precisely, for each fixed $`0<\varepsilon<1`$,
```math
 \begin{aligned}
 \|\mu_{p,\lfloor(1-\varepsilon)\log p/h\rfloor}-u_p\|_{\mathrm{TV}}
     &\longrightarrow1 &&\text{at every degree-one reduction},
 \\ \|\mu_{p,\lceil(1+\varepsilon)\log p/h\rceil}-u_p\|_{\mathrm{TV}}
     &\longrightarrow0 &&\text{at every degree-one reduction outside the exceptional primes}.
 \end{aligned}                                                       \tag{1}
```
In each dyad $`X<p\le2X`$ there are $`O_{\alpha,\varepsilon}(X^{1-c})`$ exceptional rational primes, with some $`c=c(\alpha,\varepsilon)>0`$. The upper limit is uniform over all remaining reductions in the dyad. The pointwise estimate (3) gives full support close to this time when $`H`$ is small. Equations (5)–(7) sharpen the relative overhead to $`O(e^{-c/H})`$ and give disjoint groups of positions that each cover the prime cycle.

Eberhard and Varjú prove the Shannon-time cutoff for a fixed integer multiplier $`a\ge2`$ when twice the entropy rate exceeds $`\log a`$. We use their typical-set and large-sieve argument for primes, with the archimedean volume of the algebraic source and the trace-field projection. Breuillard and Varjú also study cutoff while varying the finite-field multiplier. Here all degree-one reductions of one fixed source are tested. [Eberhard and Varjú, Theorem 1.1 and §5](https://arxiv.org/pdf/2003.08117#page=3) · [Breuillard and Varjú](https://arxiv.org/abs/1909.09053)

## A rectangular additive large sieve

Use a fixed number field $`F`$ with ring of integers $`O`$, degree $`D=r_1+2r_2`$, discriminant $`\Delta_F`$ and different $`\mathfrak D`$. Embed $`O`$ as a lattice $`L`$ with real coordinates at the real places and real and imaginary coordinates at one place of each complex pair. Its Euclidean covolume is $`2^{-r_2}\sqrt{|\Delta_F|}`$. For characters use the trace pairing $`e(\mathop{\mathrm{Tr}}_{F/\mathbb Q}(uy))`$, where $`e(t)=\exp(2\pi i t)`$. The Euclidean frequency of $`y`$ has real entries $`\sigma y`$ and complex coordinate pairs $`(2\Re\sigma y,-2\Im\sigma y)`$. With this convention $`L^*`$ is precisely the frequency image of $`\mathfrak D^{-1}`$, the trace dual of $`O`$.

Let $`a(u)`$ be supported on $`O`$ in an archimedean rectangle with half-widths $`B_i\ge1`$, using equal half-widths on the two real coordinates of each complex place. Put $`V=\prod_i B_i`$. For each degree-one prime ideal $`\mathfrak p`$ over $`X<p\le2X`$ sum over all nontrivial additive characters $`\chi`$ of $`O/\mathfrak p`$. Then
```math
 \sum_{\mathfrak p}\ \sum_{\chi\ne 1}
       \left|\sum_{u\in O} a(u)\chi(u)\right|^2
       \ \ll_F\ (V+X^2)\sum_{u\in O}|a(u)|^2 .                        \tag{2}
```
This form permits arbitrarily different side lengths. [Huxley, *The large sieve inequality for algebraic number fields*](https://doi.org/10.1112/S0025579300002540)

Indeed the frequencies at $`\mathfrak p`$ come from $`\mathfrak D^{-1}\mathfrak p^{-1}/\mathfrak D^{-1}`$. Each nonzero class has annihilator ideal exactly $`\mathfrak p`$, so the nontrivial frequencies are distinct even over different primes of the same residue characteristic. For two different frequencies at $`\mathfrak p,\mathfrak q`$, every representative of their difference belongs to $`\mathfrak D^{-1}(\mathfrak p\mathfrak q)^{-1}`$ and is nonzero. Its absolute field norm is at least $`1/(4|\Delta_F|X^2)`$, since its principal fractional ideal is contained in that ideal. The same bound holds for a nonzero representative of the zero character.

Enlarge all $`B_i`$ by a common factor $`\ge1`$ to $`B_i'`$ with product $`\max(V,8|\Delta_F|X^2)`$. In Euclidean frequency coordinates the box $`|\xi_i|\le1/B_i'`$ contains no such nonzero representative. Indeed a complex embedding of its preimage has modulus at most $`1/(\sqrt2 B_i')`$, so the absolute norm is at most $`1/\prod B_i'`$.

For completeness choose a nonnegative Schwartz function $`\psi\ge1`$ on $`[-1,1]`$ with Fourier support in $`[-1,1]`$. The square of a real inverse Fourier transform of a smooth bump supported sufficiently close to zero, scaled by a constant, works. The product $`\Psi(v)=\prod_i\psi((v_i-v_{0,i})/B_i')`$ majorizes the indicator of the original rectangle centered at $`v_0`$. Its Fourier support is in the preceding dual box and its integral is $`(\int\psi)^D\prod B_i'`$. For any coefficients $`c_y`$ on the nontrivial frequencies, majorize the dual quadratic sum by
```math
                   \sum_{u\in L}\Psi(u)
                          \left|\sum_y c_y e(\langle u,y\rangle)\right|^2 .
```
Here $`y`$ denotes the Euclidean representative. After expansion, Poisson summation over $`L`$ kills every off-diagonal term by separation modulo $`L^*`$. Its diagonal sum is $`\widehat\Psi(0)\sum_y|c_y|^2/\mathop{\mathrm{covol}}(L)`$. Duality of the finite evaluation matrix proves (2).

## Typical values before and after the entropy time

Let $`\nu_n`$ be the ordinary native law. On the infinite fair bit sequence with left shift $`\tau`$, put $`Z_n=-\log\nu_n(S_n)`$. Independence of successive blocks and their scaled concatenation give $`Z_{n+m}\le Z_n+Z_m\circ\tau^n`$. Also $`0\le Z_n\le n\log2`$. Kingman's ergodic theorem gives $`Z_n/n\to h=\inf_n\mathbb E Z_n/n`$ almost surely. In particular, for any fixed $`\eta>0`$ there is mass $`1-o(1)`$ on at most $`\exp(n(h+\eta))`$ ordinary values, and deleting mass $`o(1)`$ leaves a subprobability with all atoms at most $`\exp(-n(h-\eta))`$. The trace law is the image of the same ordinary law under $`v\mapsto\mathop{\mathrm{Tr}}_{K/E}(\alpha v)`$. Its typical set therefore has no larger cardinality. For the truncated law each trace atom increases by a factor of at most $`(2n+1)^{d/2}`$ because each trace fiber on $`\alpha S_n`$ (the set of possible ordinary values multiplied by $`\alpha`$) contains at most that many distinct values. For the lower side of (1), choose $`\eta`$ small enough that the typical support is $`o(p)`$ at the indicated time. Its reduction carries mass $`1-o(1)`$ at every prime. [Kingman's subadditive theorem](https://doi.org/10.1111/j.2517-6161.1968.tb00749.x) · [Trace-fiber bound](triangular-binary-products-at-individual-salem-prime-reductions.md#the-fair-binary-entropy-at-every-width)

For the upper side take $`n=\lfloor(1+\delta)\log X/h\rfloor`$ with $`0<\delta<\varepsilon`$ small enough that $`(1+\delta)H<2h`$. The ordinary support has an archimedean rectangle of half-widths $`n\max(1,|\sigma\alpha|)^n`$ and hence $`V\le n^d e^{nH}`$. In the trace field choose, above each embedding, the extension with $`|\sigma\alpha|\ge1`$. The two extensions are reciprocal; the sum of the chosen log moduli, counting both members of every complex pair, is $`H`$. Thus $`V\le(2n)^{d/2}e^{nH}`$ for the traces. Both volumes are $`O_\alpha(X^2)`$.

Choose $`\eta`$ with $`(1+\delta)(h-\eta)>h`$. At this width the squared $`\ell^2`$ norm of the truncated law is at most $`\exp(-n(h-\eta)+O_\alpha(\log(2n)))`$, also for the trace. By (2), summing its nontrivial Fourier energy over all the indicated marks gives $`O_{\alpha,\varepsilon}(X^{1-3c})`$ for some $`c>0`$. Remove the rational primes where any mark has energy greater than $`X^{-c}`$. There are $`O_{\alpha,\varepsilon}(X^{1-2c})`$ of them. Plancherel and Cauchy–Schwarz bound the total variation between the truncated measure and the uniform measure of the same mass by one half the square root of the energy. Restoring the deleted mass costs $`o(1)`$. Finally, adding independent increments contracts total variation to uniform, which extends the estimate from this common dyadic width to all the times in (1).

## Full coverage from two independent parts of the same word

Write $`I(s)=v\mathop{\mathrm{arctanh}}(v)-s`$ with $`v=\sqrt{1-e^{-2s}}`$. At a unit of logarithmic Mahler measure $`s`$ the maximum point mass of a native length-$`m`$ fair word is at most $`\exp(-mI(s))`$. In particular $`h\ge I(H)`$ and $`I(s)=s-\tfrac23s^2+O(s^3)`$ at zero. The embedding box gives $`h\le H`$ by integral-norm separation in coordinate cells of side $`1/2`$. [Native maximum-atom estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Suppose $`I(2H)>H`$. For each fixed $`\varepsilon>0`$, with the same form of dyadic exceptional bound as in (1),
```math
 \max_{y\in\mathbb F_p}\big|p\mu_{p,n}(y)-1\big|\longrightarrow0
 \quad\text{at every remaining mark and every }\quad
 n\ge(1+\varepsilon)\frac{2\log p}{I(2H)}.                            \tag{3}
```
In particular every residue is represented by an actual binary word. This upper bound uses the original fair law without any discarded probability mass.

To partition the digits, start with $`\alpha`$ and square as long as the field degree halves. After finitely many steps $`\beta=\alpha^e`$ with $`e`$ a power of two, $`[K:\mathbb Q(\beta)]=e`$ and $`\mathbb Q(\beta^2)=\mathbb Q(\beta)`$. This includes $`e=1`$. The absolute logarithmic Weil height multiplies by the exponent, so the logarithmic Mahler measures of $`\beta,\beta^2`$ are $`H,2H`$ respectively. The $`e`$ powers $`1,\ldots,\alpha^{e-1}`$ are independent over $`\mathbb Q(\beta)`$.

Take a width $`N=2em`$. Of every $`2e`$ consecutive positions in $`[0,N)`$, give the first $`e`$ to one part and the remaining $`e`$ to the other. The first native sum has the unique expression
```math
             \sum_{r=0}^{e-1}\alpha^r
                     \sum_{j=0}^{m-1}\epsilon_{2ej+r}(\beta^2)^j .
```
The inner sums are independent; uniqueness is for their distinct values. Thus its maximum atom and its squared $`\ell^2`$ norm are at most $`\exp(-em I(2H))`$. The second sum has the same law up to multiplication by $`\alpha^e`$, and is independent of the first. In the trace case shift both masks by one to obtain positive radii in $`[1,N]`$ and apply the native trace. A fiber on either restricted mask has at most $`(2N+1)^{d/2}`$ values by restriction of the full trace-fiber estimate. Consequently both trace laws have squared $`\ell^2`$ norm at most $`(2N+1)^{d/2}\exp(-emI(2H))`$. Independence is preserved since the masks use disjoint fair inputs.

Take $`N`$ to be the largest multiple of $`2e`$ below $`(1+\delta)2\log X/I(2H)`$, with $`0<\delta<\varepsilon`$ and $`(1+\delta)H<I(2H)`$. The same ambient rectangles give $`V=O_\alpha(X^2)`$ for each masked law. Their squared norms are at most $`X^{-(1+\delta)+o_\alpha(1)}`$. Apply (2) separately to the two ordinary laws and, when applicable, to both scalar trace laws. Apart from $`O_{\alpha,\varepsilon}(X^{1-c})`$ rational primes, their nontrivial Fourier energies $`E_1,E_2`$ tend to zero uniformly. At such a mark Fourier inversion and Cauchy–Schwarz for the convolution of the two parts give
```math
           \max_y |p\mu_{p,N}(y)-1|\le \sqrt{E_1E_2}.
```
Further convolution cannot increase this bound, proving (3). A total-variation estimate alone would allow some residues to have zero mass; here the independent parts give a lower bound at each residue.

## Slowly growing prime-cycle times

If Lehmer fails, choose nontorsion units $`\alpha_j`$ with $`H_j\to0`$. For large $`j`$ these can be taken reciprocal by Smyth's bound. Both $`h_j/H_j`$ and $`I(2H_j)/(2H_j)`$ tend to one. Choose for each source a sufficiently large dyad $`(X_j,2X_j]`$ with $`X_j\to\infty`$. There are sets $`\mathcal P_j`$ of $`X_j^{1-o(1)}`$ completely split primes on which **both** ordinary and trace laws have the following behavior uniformly. Write $`T_p=(\log p)/H_j`$. There are $`\eta_j\downarrow0`$ such that
```math
 \begin{aligned}
 |\mathop{\mathrm{supp}}\mu_{p,\lfloor(1-\eta_j)T_p\rfloor}|/p&\longrightarrow0,
 \\ \max_y\big|p\mu_{p,\lceil(1+\eta_j)T_p\rceil}(y)-1\big|&\longrightarrow0 .
 \end{aligned}                                                        \tag{4}
```
The lower side gives total variation tending to one, and the upper side gives full coverage and total variation tending to zero. The time $`T_p/\log p=1/H_j`$ diverges.

Indeed choose $`\eta_j`$ tending to zero sufficiently slowly that the upper time in (4) exceeds the threshold of (3) at some positive fixed slack for each source, for example after selecting $`H_j`$ decreasing take $`\eta_j=\sqrt{H_j}`$ for all large $`j`$. Keep $`j`$ fixed while taking $`X_j`$ large. On the lower side the embedding box gives at most $`\exp(nH_j+O_{\alpha_j}(\log(2n)))=o(p)`$ ordinary or trace states on the entire dyad. On the upper side the exceptions in (3) have power-saving size. Chebotarev supplies a positive proportion of completely split primes for the fixed source. The norm products of $`\alpha_j^i-1`$ through $`i\le(\log_2(2X_j))^2`$ exclude only $`O_{\alpha_j}((\log X_j)^4)`$ more primes, ensuring that all chosen reduced multipliers have order at least $`(\log_2p)^2`$. Make $`X_j`$ large enough for at least $`X_j^{1-1/j}`$ remaining primes and for the two errors in (4) to be at most $`1/j`$.

One can impose (4) in addition to the all-width normalized Rényi entropy profile on the same dyads: also choose $`[\mathbb Q(\alpha_j):\mathbb Q]\log\log(2X_j)=o(\log X_j)`$. The resulting joint condition on ordinary prime-cycle walks is equivalent to failure of Lehmer. For the converse only order-zero entropy at width $`\lceil\log_2p\rceil+1`$ is needed, by Breuillard–Varjú's count of bad primes. This criterion concerns a family of dyads with many marked primes; (3) permits exceptional reductions of each fixed source. [Dense-dyad entropy criterion and norm test](triangular-binary-products-at-individual-salem-prime-reductions.md#what-a-counterexample-would-look-like-in-prime-cycles) · [Breuillard and Varjú, Theorem 4(c)](https://doi.org/10.19086/da.8306) · [Smyth's nonreciprocal gap](https://doi.org/10.1112/blms/3.2.169)

## High Fourier moments and disjoint complete binary sums

For every nontorsion unit of sufficiently small logarithmic Mahler measure $`H`$, every width $`n`$ satisfies
```math
  \max_y\Pr(S_n=y)\le \exp\{-nH(1-Ce^{-c/H})\}.                    \tag{5}
```
In (5) one may take $`c=\pi^2\log(2)/8`$. Elsewhere $`c,C>0`$ denote absolute constants. In particular the native min-entropy and Shannon entropy rates lie between $`H(1-Ce^{-c/H})`$ and $`H`$. The same estimates give many disjoint sets of positions that each represent every residue after reduction. The earlier Gaussian routing estimate counts reachable values by assigning the digits according to the current state. Estimate (5) concerns the largest atom for independent fair digits. [Support growth from Gaussian routing](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#several-consecutive-digits) · [Finite fair-difference collision estimate](biased-binary-differences-and-the-largest-polynomial-residue-class.md#fair-binary-differences-and-the-full-cube)

First fix a unit $`\beta`$ with $`s=\log M(\beta)>0`$, put $`a=e^{-s}`$, take an integer $`m\ge1`$ and set $`v=m/2`$. Write $`\nu_j`$ for its ordinary fair word law at width $`j`$, and $`\Theta(v)=\sum_{h\in\mathbb Z}\exp(-2\pi^2v h^2)`$. The $`m`$-fold convolution satisfies
```math
  \sum_y \nu_j^{*m}(y)^2
    \le \left[a\,\frac{\Theta(va^2)}{\Theta(v)}\right]^j .           \tag{6}
```
To see this, let $`Z`$ have mass proportional to $`\exp(-z^2/(2v))`$ on the integers. Poisson summation and pairing the terms at $`h,-h`$ give $`\widehat Z(t)\ge\exp(-2\pi^2v\|t\|^2)`$, where $`\|t\|`$ is distance to the nearest integer. Indeed the paired terms in the shifted sum contribute the factor $`\cosh(4\pi^2vh\|t\|)\ge1`$. Since $`|\cos(\pi t)|^{2m}\le\exp(-m\pi^2\|t\|^2)`$, integration of the digitwise comparison on the torus dual to the additive group $`\mathbb Z[\beta]`$ bounds the left side of (6) by $`\Pr(\sum_{i<j}Z_i\beta^i=0)`$ for independent copies $`Z_i`$.

Let $`A`$ be the companion of the strictly contracting factor of the minimal polynomial, conjugated by the inverse square root of the Gramian of a cyclic vector. Then $`|\det A|=a`$ and $`AA^{\mathsf T}=I-(1-a^2)uu^{\mathsf T}`$ for a unit vector $`u`$. The determinant equality uses that $`\beta`$ is a unit. The rank-one identity follows by subtracting from the Gramian its image under the companion and taking determinants. [Stable companion construction](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy)

For an independent standard Gaussian vector $`G`$, the density of $`AG+\sqrt{(1-a^2)/v}\,Zu`$ divided by the standard Gaussian density at $`y`$ equals
```math
 \frac{\sum_{z\in\mathbb Z}\exp(-(z-\sqrt{v(1-a^2)}\langle y,u\rangle)^2/(2va^2))}
      {a\sum_{z\in\mathbb Z}\exp(-z^2/(2v))}
 \le \frac{\Theta(va^2)}{\Theta(v)} .
```
The identity is completion of the square, and the inequality is Poisson summation, maximizing the shifted numerator at integral shift. Iterating the density comparison costs this ratio to the power $`j`$. A fixed innovation sum contributes a Gaussian with peak $`a^{-j}`$ times the standard peak at its own center. Equal native sums give equal centers since the minimal polynomial annihilates $`A`$. This proves (6). In the interval $`(\log2)/2\le s\le\log2`$ it yields a collision exponent per digit at least $`s-Ce^{-cm}`$ by summing the defining series for $`\Theta(va^2)`$.

To prove (5), take a dyadic integer $`r`$ with $`(\log2)/2\le rH\le\log2`$. There is a power of two $`k`$ for which $`r=k/e`$, where $`e=[K:\mathbb Q(\alpha^k)]`$. Indeed the quotient starts at one, stays fixed or doubles at each squaring, and tends to infinity since $`e\le d`$. Put $`\beta=\alpha^k`$. Its logarithmic Mahler measure is $`s=rH`$. For $`N=kj`$, divide each period of $`k`$ consecutive exponents into $`r`$ intervals of length $`e`$. Collect intervals in the same position in all periods to make $`r`$ disjoint sets of exponents. Each set has a law $`\lambda_i`$ which, up to multiplication by a fixed power of $`\alpha`$, is the sum of $`e`$ independent $`\beta`$-words on the separate coordinates $`1,\alpha,\ldots,\alpha^{e-1}`$ over $`\mathbb Q(\beta)`$. This factorization also holds for every convolution power.

On the native torus take $`m=r/2`$, which is an integer for sufficiently small $`H`$. Fourier inversion at any point and Hölder's inequality give
```math
 \max_y\Pr(S_N=y)
 \le\prod_{i=1}^r\left(\int |\widehat\lambda_i|^{2m}\right)^{1/(2m)}
 \le \exp\{-ej(s-Ce^{-cm})\}.
```
Here $`ej s=NH`$. At $`m=r/2`$ the theta error is $`O(\exp[-\pi^2s e^{-2s}/(2H)])`$. On the chosen interval $`s e^{-2s}\ge(\log2)/4`$, with equality at both endpoints. Since $`s\ge(\log2)/2`$, this gives (5) for multiples of $`k`$ with the stated constant. Concatenating $`k`$ copies of an arbitrary width-$`n`$ most probable value gives $`\max_y\Pr(S_{kn}=y)\ge(\max_y\Pr(S_n=y))^k`$. This proves (5) at every width.

**Disjoint complete sums at prime reductions.** Fix $`0<\varepsilon\le1/4`$ and assume $`H\log(2/\varepsilon)`$ is sufficiently small absolutely. Within the first $`N\le(1+\varepsilon)(\log p)/H`$ positions there are at least $`c/[H\log(2/\varepsilon)]`$ disjoint sets, each with at most $`C\log(2/\varepsilon)\log p`$ positions. At all degree-one marks outside $`O(X^{1-c\varepsilon})`$ rational primes of a dyad, the fair binary sum on *each* set has relative pointwise error at most $`X^{-c\varepsilon}`$ from uniform. In particular each set alone represents the whole prime field. The same sets, shifted forward by one position, work for the scalar reciprocal trace. The assertion holds simultaneously for all source units of degrees at most $`D=D(X)`$ and also for varying $`\varepsilon`$ if $`(D+1)\log\log X=o(\varepsilon\log X)`$.

Use the same $`r,k,e,\beta`$, now taking $`N`$ to be the largest multiple of $`k`$ below $`(1+\varepsilon/2)(\log X)/H`$. Rounding costs at most $`kH=es\le D\log2`$ in $`NH`$. Choose $`m=\lceil C_1\log(2/\varepsilon)\rceil`$ with $`C_1`$ large enough for $`Ce^{-cm}\le s\varepsilon/16`$. The hypothesis on $`H`$ ensures $`r\ge2m`$. Each set of exponent intervals has $`ej`$ positions, and (6) bounds the native collision probability of its $`m`$-fold convolution by $`\exp[-NH(1-\varepsilon/16)]`$. The ordinary embedding radii for the convolution are at most $`m`$ times those at width $`N`$. For the scalar trace a difference in one trace fiber is integral, is negated by the reciprocal involution, and has absolute value at most $`mN`$ at the contracting member of each embedding pair and hence at both members. Integral norm separation in cells of side $`1/2`$ bounds a fiber by $`(CmN)^d`$. Cauchy–Schwarz on fibers gives this same multiplicative cost for the collision probability. The trace box volume is at most $`(2mN)^{d/2}e^{NH}`$.

Apply (2) to each convolution, with the degree-uniform constant $`C^d`$ and discriminant factor in the companion estimate. The embedding and discriminant costs, and the count of all source polynomials and all strips, have logarithms $`o(\varepsilon\log X)`$. Indeed $`1/H\ll(\log(3d))^3`$ by Dobrowolski, $`\log(mN)=O(\log\log X)`$, the discriminants are at most $`d^d\exp(O(d))`$, and the number of polynomials of degree at most $`D`$ and measure at most two is $`\exp(O(D))`$. Thus outside the asserted exceptional set, at every mark and for each individual reduced strip,
```math
                       \sum_{h\ne0}|\widehat\lambda_i(h)|^{2m}
                             \le X^{-c\varepsilon}.                  \tag{7}
```
Partition the strips into $`\lfloor r/(2m)\rfloor`$ groups of $`2m`$ and drop the remainder. Fourier inversion and Hölder's inequality show that the relative pointwise error of each group's fair sum is at most the geometric mean of the $`2m`$ bounds in (7). Each group uses $`2mN/r`$ actual positions, and all groups are disjoint. [Uniform rectangular sieve, discriminants and source count](simultaneous-pointwise-mixing-at-prime-reductions-of-small-measure-units.md#a-rectangular-large-sieve-with-the-discriminant-visible)

Taking $`m=r/2`$ instead gives one complete binary sum with relative pointwise error $`X^{-c\eta}`$ as soon as $`nH\ge(1+Ce^{-c/H}+\eta)\log p`$, outside $`O(X^{1-c\eta})`$ rational primes. Here $`H`$ is sufficiently small absolutely, $`0<\eta\le1/4`$, and $`(D+1)\log\log X=o(\eta\log X)`$. For this choice round $`(1+C_2e^{-c/H}+\eta/2)(\log X)/H`$ down to a multiple of $`k`$, choosing $`C_2`$ large enough for (6) to leave a collision exponent above $`(1+\eta/3)\log X`$. All additional digits preserve the pointwise bound. The elementary support estimate below $`(1-\eta)(\log p)/H`$ continues to hold at every prime. [Uniform lower side of the cutoff](simultaneous-pointwise-mixing-at-prime-reductions-of-small-measure-units.md#common-exceptional-primes-and-both-time-bounds)
