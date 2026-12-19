# The typical Fourier product at the original binary width

Write $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, and let $`S_j(x)`$ be the set of binary sums of $`1,x,\ldots,x^{j-1}`$ in $`\mathbb F_p`$. The squared Fourier coefficient of the uniform binary word at frequency $`h`$ is
```math
 F_j(h)=\prod_{i=0}^{j-1}\cos^2(\pi hx^i/p),\qquad F_0(h)=1.
```
Suppose $`x\in\mathbb F_p^\times`$ passes the prefix test $`|S_L(x)|\le e^{L/2}`$ for some $`1\le L\le Q/(100\ln(2Q))`$, and its multiplicative order exceeds $`2L^2`$. In particular this covers the order cutoff $`\sqrt p`$ for all sufficiently large primes. The family includes high-order reductions of the golden ratio, since its native binary support is at most a polynomial in $`L`$ times the golden ratio to the power $`L`$. [High-order reductions and the prefix test](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#a-finite-field-equivalence-at-a-prescribed-radius)

Choose $`h`$ uniformly on $`\mathbb F_p^\times`$ or on any prescribed multiplicative segment $`\{h_0 y^j:0\le j<J\}`$ of at least $`p^\epsilon`$ distinct elements, for fixed $`\epsilon>0`$. More generally one may use any proper multiplicative coset progression of bounded rank and size at least $`p^\epsilon`$. At every sequence of passing marks as $`p\to\infty`$, the linearly interpolated processes satisfy
```math
 Z_n(j/n;h)=\frac{\ln F_j(h)+j\ln4}{\sqrt n},
 \qquad Z_n(\,\cdot\,;h)\ \Longrightarrow\ \frac{\pi}{\sqrt3}\,B
 \quad\text{in }C[0,1],                                            \tag{1}
```
where $`B`$ is standard Brownian motion. The same random start determines the joint limit for any fixed list of dyadic dilates $`2^a h`$, $`a\ge0`$. It is a vector Brownian motion with covariance $`\min(s,t)C_{ab}`$, where
```math
 C_{aa}=\pi^2/3,\qquad C_{ab}=-\frac{\pi^2}{6\cdot2^{|a-b|}}\quad(a\ne b).       \tag{2}
```
For each fixed $`0<\delta<\ln4`$, the probability that $`\ln F_n(h)\ge-(\ln4-\delta)n`$ is at most $`C_\delta e^{-c nH}`$. Here $`H`$ is the log Mahler measure of any marked irreducible factor of a trimmed nontrivial prefix collision, and $`c>0`$ depends only on $`\delta,\epsilon`$ and the fixed rank bound. Dobrowolski’s inequality gives an exponent of at least a constant times $`n(\ln\ln n/\ln n)^3`$ uniformly in the passing mark. This estimate matters because the binary collision probability is the **mean of the product**, whereas (1) describes its logarithm. [Dobrowolski’s degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## Transferring the Fourier tests

Trim initial zeros from any nonzero signed difference of two equal prefix words and choose a monic irreducible factor $`P`$ vanishing at $`x`$ modulo $`p`$. Its endpoints are units, its degree $`d`$ is below $`L`$, and its Mahler measure is at most $`\sqrt L`$ by the circle mean square. Write $`\alpha`$ for a complex root. Any other nonzero prefix difference $`G`$ coprime to $`P`$ has resultant of absolute value at most $`L^{3L/2}<p`$, so it cannot vanish at $`x`$. Hence every prefix equality agrees in the two models. A cyclotomic of degree $`d`$ has order at most $`2d^2`$, excluding torsion. For independent native fair words let $`u_j(\alpha)`$ be their collision probability. Concatenating collisions gives $`h_*=\inf_j(-\ln u_j(\alpha))/j\le(\ln|S_L(\alpha)|)/L\le1/2`$. [Growing-prefix lifting](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes)

The native reflected Gaussian bound gives $`h_*\ge\ln(D_{1/\sqrt2}/D_{e^{-H}/\sqrt2})`$, where $`H=\ln M(P)>0`$ and $`D_v=\sum_{j\in\mathbb Z}\exp[-j^2/(2v^2)]`$. The right side is increasing and exceeds $`1/2`$ at $`H=.63`$. Indeed the numerator is at least $`1+2/e+2/e^4`$ and the denominator there is at most $`1+2e^{-3.5}/(1-e^{-10.5})`$. This leaves room for polynomial Fourier frequencies throughout the original width. For each fixed $`A,r`$ and $`0<|k_a|\le A n^2`$, $`0\le i_a<n`$, we have
```math
 \sum_{a=1}^r k_a x^{i_a}=0\pmod p
 \quad\Longleftrightarrow\quad \sum_{a=1}^r k_a\alpha^{i_a}=0.       \tag{3}
```
A nonzero native value has absolute norm at most $`(rAn^2)^d e^{(n-1)H}<p`$, since the logarithm divided by $`Q`$ is at most $`.02+.63/\ln2+o(1)<1`$. A nontrivial rational power relation $`\alpha^v\in\mathbb Q`$, $`v\ne0`$, would make that power a rational unit, hence $`\pm1`$, which is impossible. [Native Gaussian bound, equation (3)](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#a-separated-family-of-prime-characters)

For each permitted sampling set the absolute mean of $`e(ch/p)`$ is at most $`p^{-\kappa}`$ for every $`c\not\equiv0\pmod p`$; here $`e(y)=\exp(2\pi i y)`$ and $`\kappa>0`$ depends only on $`\epsilon`$ and the rank bound. This is immediate for the full group. The progression estimate follows by averaging over short multiplicative shifts inside its own sides and applying Bourgain's multilinear sum bound. In particular multiplication of the sampling set by any nonzero scalar preserves the estimate. [Multiplicative progression estimate, equation (1)](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

## The logarithmic singularity and Gaussian moments

Set $`g(y)=2\ln|1+e(y)|`$. For $`a=1-n^{-3/2}`$ the smooth majorant $`g_a(y)=2\ln|1+a e(y)|-\ln a`$ exceeds $`g(y)`$ by
```math
 \ln\!\left(1+\frac{(1-a)^2}{4a\cos^2(\pi y)}\right).
```
The squared difference has circle integral $`O(1-a)`$ by comparison with $`\int_0^{1/2}\ln^2(1+C(1-a)^2/t^2)\,dt`$. Cap it at $`C\ln^2 p`$, above every sampled value since the odd-prime grid stays at distance at least $`1/(2p)`$ from the singularity. Its total variation is $`O(\ln^2p)`$ by monotonicity on either side. The exponential sum estimate and Erdős–Turán give interval discrepancy $`O(p^{-\kappa'})`$ for some $`\kappa'>0`$, uniformly at each site. Integration against the capped function therefore costs at most $`O(p^{-\kappa'}\ln^2p)`$ beyond its circle integral.

Let $`g_M`$ be the mean-zero trigonometric polynomial with coefficients $`a^{|k|}(-1)^{|k|+1}/|k|`$ for $`0<|k|\le M=n^2`$. Removing the constant $`-\ln a`$ and the uniform Fourier tail $`O(e^{-c\sqrt n})`$ from $`g_a`$ gives $`g_M`$. Minkowski's inequality bounds the $`L^2`$ norm of the largest partial-sum approximation error divided by $`\sqrt n`$ by $`\sqrt n`$ times the largest single-site $`L^2`$ error. This tends to zero. Also $`\|\widehat g_M\|_1=O(\ln n)`$ and $`\int g_M^2\to2\sum_{k\ge1}k^{-2}=\pi^2/3`$.

For a fixed moment order $`r`$, expand products of the polynomial at the sites. Using exact orthogonality in place of the sampling law changes an unnormalized moment on $`m`$ sites by $`O_r(p^{-\kappa}(C m\ln n)^r)`$, also for bounded deterministic site weights. In a zero term, partition the labeled summands into minimal vanishing sublists. For a sublist of size $`s\ge2`$ and fixed nonzero Fourier indices, (3) transfers the equality and the minimality to $`\alpha`$. Divide through by one summand. The ratios of powers solve a nondegenerate unit equation in $`s-1`$ variables with group rank at most $`s-1`$. The number of solutions is bounded in terms of $`s`$ alone, independently of the coefficients and the unit. Each solution fixes the exponent differences and leaves at most $`m`$ choices for the translating site. When $`s=2`$ the two original sites must coincide and the Fourier indices must be opposite, by the rational-unit observation. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

For an even moment the pairings give the Gaussian moment with variance $`(\int g_M^2)\sum_i c_i^2`$ for site weights $`c_i`$. Counting one tuple under two different pairings requires a repeated pair site and costs $`O_r(m^{r/2-1}(C\ln n)^r)`$. Every partition with a larger block has at most $`\lfloor(r-1)/2\rfloor`$ free translations, and the sum over Fourier indices costs at most $`(C\ln n)^r`$. These errors tend to zero after division by $`n^{r/2}`$, including for odd moments where there is no pure pairing. Taking the $`c_i`$ constant on each of a fixed list of disjoint intervals gives the Brownian finite-dimensional distributions by moments.

For tightness the fourth moment on $`m`$ consecutive sites is $`O(m^2+m\ln^4 n)`$, since a partition with a larger block then has only one free translation. The sampling error is $`o(1)`$. Use a grid of blocks of lengths between $`J=\lceil\ln^4 n\rceil`$ and $`2J`$. Between grid points the normalized fourth moment bound is $`O(|t-s|^2)`$; linear interpolation preserves this bound within a block by fourth-power scaling and across blocks by the triangle inequality in $`L^4`$. These interpolations are tight by the fourth-moment criterion. The full interpolation differs by $`O(J\ln n/\sqrt n)=o(1)`$ deterministically for $`g_M`$. The uniform approximation in probability above finishes (1).

For fixed dyadic dilates use the same argument for finite linear combinations of $`g_M(2^a y)`$, allowing the site weights to vary by time interval. Only equal-site pairings contribute in the limit. For $`j\ge1`$, if $`b_k=(-1)^{|k|+1}/|k|`$, the circle covariance is $`\sum_{k\ne0} b_k b_{2^j k}=-\pi^2/(6\cdot 2^j)`$. This proves (2). In particular the limiting variance of $`\sum_{a=0}^{v-1}Z_n(1;2^a h)`$ equals $`(2\pi^2/3)(1-2^{-v})`$ for each fixed $`v`$. The finite product itself telescopes. The sum of its centered logarithms over these dilates is $`2\sum_{i<n}\ln|\sin(\pi 2^v hx^i/p)/\sin(\pi hx^i/p)|`$. At $`x=2`$ the same identity telescopes in the **time** coordinate, giving a tight unnormalized centered log product on uniform nonzero starts. Thus an order condition alone would require controlling arithmetic resonances between different sites.

## The exceptional starts carrying the binary collision probability

Let $`b`$ be the largest number of sites on which all binary sums are distinct. For any fixed $`0<\delta<\ln4`$,
```math
 \Pr\{\ln F_n(h)\ge-(\ln4-\delta)n\}
       \le C_\delta \exp(-c_{\delta,\kappa}b)
       \le C_\delta \exp(-c'_{\delta,\kappa}nH).                      \tag{4}
```
For the first inequality choose $`a<1`$ fixed sufficiently close to one that $`-\ln a<\delta/4`$. Truncate the Fourier series for $`g_a`$ at a fixed degree with uniform error below $`\delta/8`$ and add that error to obtain a majorant of mean below $`\delta/2`$. The event in (4) now forces the absolute value of at least one among finitely many cosine averages, at nonzero harmonics determined by $`\delta`$, to exceed a fixed $`\gamma_\delta>0`$.

Choose a set of $`b`$ dissociated sites and intersect its $`2n-1`$ translates by shifts from $`1-n`$ through $`n-1`$ with the original positions. Each resulting piece $`I`$ is dissociated and each site is covered $`b`$ times. At any of the test harmonics, write $`C_i=\cos(2\pi k hx^i/p)`$. The chord bound $`e^{vC_i}\le\cosh(v)(1+C_i\tanh v)`$ and Fourier expansion give
```math
 \mathbb E e^{v\sum_{i\in I}C_i}
 \le(\cosh v)^{|I|}\big[1+p^{-\kappa}(1+|\tanh v|)^{|I|}\big].
```
Indeed the constant coefficient of the product of the chord factors after division by the coshes is one by dissociation, and its Fourier coefficient absolute sum is at most $`(1+|\tanh v|)^{|I|}`$. Take $`|v|`$ a sufficiently small fixed number in terms of $`\kappa,\gamma_\delta`$ so the bracket is $`1+o(1)`$ and $`\ln\cosh v\le |v|\gamma_\delta/2`$. Hölder across all translates bounds the moment at parameter $`vb/(2n-1)`$ by $`(1+o(1))(\cosh v)^{nb/(2n-1)}`$. Chernoff for both signs yields (4)'s first inequality. For the second, (3)'s same norm calculation with at most $`n`$ coefficients of size one transfers every width-$`n`$ binary equality. The native dissociation density is bounded below by an absolute constant times $`\min(H,1)`$, already at every finite width by subadditivity. [Native dissociation density](periodic-dissociated-powers-and-the-mahler-gap.md)

For uniform starts, $`u_n(x)=p^{-1}\sum_h F_n(h)\ge2^{-n}`$, since two identical words collide. If $`\delta<\ln2`$, the complement of the event in (4) contributes at most $`e^{-(\ln4-\delta)n}=o(u_n(x))`$. The principal frequency contributes only $`1/p=o(u_n(x))`$. Indeed integral-norm separation of native endpoints in the conjugate coordinates gives $`|S_n(x)|\le (Cn)^d e^{nH}\le p^{.94}`$ for sufficiently large $`p`$, and $`u_n(x)\ge1/|S_n(x)|`$. Thus a fraction bounded in (4) carries $`1-o(1)`$ of the collision mass at the actual logarithmic time. Establishing a uniform positive linear exponent for that mass remains the short-time problem. [Native support box](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#fourier-contraction-just-after-the-native-saturation-time)
