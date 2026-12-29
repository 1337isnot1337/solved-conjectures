# Which binary differences carry the native covariance determinant?

Let $`\mu`$ be any probability law of finite affinely spanning support in $`\mathbb{R}^d`$. Write $`C=\mathrm{Cov}(\mu)`$, $`v(z)=\Pr(U-U'=z)`$ for independent samples, and $`\epsilon_z=\mathrm{TV}(\mu,\mu(\cdot-z))`$. All chains below use native vectors in characteristic zero. For the uniform law on $`S`$ this defect equals $`1-|S\cap(S+z)|/|S|`$.

## Directional bounds from maximal chains

For every nonzero $`z`$,
```math
 C\succeq\frac{\epsilon_z^{-2}-1}{12}\,zz^\top . \tag{1}
```
For a finite nonempty uniform set $`S`$, partition it into maximal consecutive $`z`$-chains. Work separately in each coset of $`\mathbb{Z}z`$, starting a new chain after every gap. There are precisely $`|S|\epsilon_z`$ chains. A chain of length $`\ell`$ has covariance $`(\ell^2-1)zz^\top/12`$. Averaging these conditional covariances gives the factor $`(\sum\ell^3/|S|-1)/12`$. Jensen over chains gives $`\sum\ell^3/|S|\ge\epsilon_z^{-2}`$. For general $`\mu`$, let $`S_t=\{y:\mu(y)>t\}`$. It is a mixture of the uniform laws on the nonempty $`S_t`$ with probability weights $`|S_t|\,dt`$. Moreover $`\epsilon_z`$ is exactly the same mixture of their defects: integrate the pointwise identity for the difference of the two superlevel indicators in absolute value. Total covariance dominates the mean conditional covariance. Jensen for $`e\mapsto e^{-2}-1`$ proves (1).

For binary $`S=A\{0,1\}^m`$, $`G=AA^\top`$ and columns $`a_i`$, the two translates of the subword omitting $`a_i`$ give $`\epsilon_{a_i}\le1/2`$. In particular
```math
 \mathrm{tr}(C^{-1}G)\le\sum_i \frac{12\epsilon_{a_i}^2}{1-\epsilon_{a_i}^2}.
```
More generally, if $`d`$ actual independent shifts form the columns of $`V`$ and their defects are $`e_i<1`$, Hadamard applied to $`C^{-1/2}V`$ gives
$`|\det V|^2\prod_i(e_i^{-2}-1)\le12^d\det C`$.

## Discarding near-periods

Define $`C_{\mathrm{keep}}=\tfrac12\sum_{\epsilon_z>\delta} v(z)zz^\top`$, with $`0<\delta<1`$. From $`C=\tfrac12\sum v(z)zz^\top`$ and (1),
```math
 \mathrm{tr}\!\left(C^{-1}(C-C_{\mathrm{keep}})\right)
 \le q=\frac{6\delta^2}{1-\delta^2}
                \Pr(0\lt |U-U'|,\ \epsilon_{U-U'}\le\delta).
 \tag{2}
```
The squared norm $`z^\top C^{-1}z`$ is at most $`12\epsilon_z^2/(1-\epsilon_z^2)`$ whenever its coefficient is positive in (1). For $`q<1`$, the retained determinant is at least $`(1-q)\det C`$. Indeed the eigenvalues of the conjugated deleted matrix are nonnegative and their sum is at most $`q`$; the product of one minus each eigenvalue is at least one minus the sum. Even the universal choice $`\delta=1/4`$ retains at least $`3/5`$ of the determinant in every dimension.

This is a bound on the actual squared minors. Give every unordered $`d`$-subset of the finite difference labels probability proportional to the squared determinant of its columns $`\sqrt{v(z)/2}\,z`$. Cauchy–Binet gives normalizer $`\det C`$. The probability that the selected basis uses any discarded channel is exactly $`1-\det C_{\mathrm{keep}}/\det C`$, and hence is at most $`q`$. Labels can equally well be split into several columns carrying their pairwise conditional weights.

For the original support $`S_m(x)`$ in $`\mathbb{F}_p`$, suppose the native support differences lift faithfully. At logarithmic width in the high-order, slow-support regime of the [tensor overlap bound, (7)](tensor-overlap-moments-for-the-original-binary-support.md), put $`Y=|S_m(x)|`$ and $`\kappa=\ln Y/(m\ln2)`$. For $`\kappa`$ sufficiently small, (7) gives $`|B(1/4)|\le\kappa^{1/24}|B(1/2)|\le2Y\kappa^{1/24}`$, where $`B(t)=\{z:\epsilon_z\le t\}`$. Each difference of two uniform endpoints has mass at most $`1/Y`$. Thus (2) at $`\delta=1/4`$ gives $`q\le(4/5)\kappa^{1/24}`$. This branch uses the uncapped native chains. At $`m=2d`$, a faithful native power word already has $`Y\ge2^d`$ and $`\kappa\ge1/2`$.

## Fair modular overlaps with native pair labels

Let $`X`$ have the law of the difference of two independent fair width-$`m`$ bit vectors. Its independent coordinates have probabilities $`1/4,1/2,1/4`$ at $`-1,0,1`$. Let $`A`$ be any real rank-$`d`$ matrix, $`G=AA^\top`$, and $`Q=A^\top G^{-1}A`$. For any event $`E`$ of the actual pair of words, of probability $`\pi>0`$, form $`G_{\mathrm{keep}}=2\mathbb{E}[(AX)(AX)^\top\mathbf 1_{E^c}]`$. The complete matrix equals $`2\mathbb{E}[(AX)(AX)^\top]=G`$, and
```math
 \mathrm{tr}(G^{-1}(G-G_{\mathrm{keep}}))
     \le 2\pi\big[d\ln2+2\ln(1/\pi)\big].                      \tag{3}
```
The left side is $`2\mathbb{E}[\|QX\|^2\mathbf 1_E]`$. For a standard Gaussian $`Z`$ on the row space, $`\exp(\|QX\|^2/2)=\mathbb{E}_Z\exp\langle Z,X\rangle`$. Each signed bit has moment generating function $`\cosh^2(t/2)\le e^{t^2/4}`$, so averaging yields $`\mathbb{E}\exp(\|QX\|^2/2)\le\mathbb{E}_Z e^{\|Z\|^2/4}=2^{d/2}`$. Conditional Jensen proves (3). For an event of zero probability there is no loss.

Apply this to the actual modular difference $`Z_x=\sum_{i<m}X_i x^i`$. Write $`\nu_x`$ for its law, $`u=\nu_x(0)`$, and $`h_{\mathrm{f}}(z)=\nu_x(z)/u`$. At $`m=\lceil\log_2p\rceil`$ choose the full native polynomial $`D`$ at the double-width plateau in the [free-dilation theorem, (8)–(9)](scattering-through-a-free-dilation-between-two-binary-words.md#an-upper-bound-from-the-original-word), and $`A`$ its width-$`m`$ remainder matrix in the integral power basis. In that theorem's slow-collision regime $`-\ln u=o(m)`$, $`d=\deg D`$. With $`c=\ln(\sqrt{3/2}/1.003)>0`$ and $`\xi=o(1)`$ the cited estimates at $`L=1`$ state precisely
```math
 \mathbb{E} h_{\mathrm{f}}(Z_x)=\frac{\sum_z\nu_x(z)^2}{u}\le e^{-(c-\xi)d}.
```
For the event $`E=\{h_{\mathrm{f}}(Z_x)\ge e^{-cd/2}\}`$, Markov gives $`\pi\le e^{-cd/4}`$ once $`\xi\le c/4`$. Writing $`\pi=e^{-cd/4}y`$, $`y\ln(1/y)\le1/e`$, (3) bounds the deleted relative trace by
```math
 q_d=2e^{-cd/4}\big[d\ln2+cd/2+2/e\big].                       \tag{4}
```
In particular, for large $`d`$ all modular channels of fair relative overlap at least $`e^{-cd/2}`$ together carry at most $`q_d`$ of the Cauchy–Binet basis probability. The matrix for each retained residue is $`2\nu_x(z)\mathbb{E}[(AX)(AX)^\top\mid Z_x=z]`$. It accounts for every native pair in that residue, even when different native differences have the same reduction. The archived native estimate (8) without (9) also gives the same assertion at any native power word of rank $`d`$, using its native difference law. The fair relative overlap in (4) and the total-variation defect in (1)–(2) use different laws and enter separately.

For $`k=m-d\ge1`$, $`H=\ln M(D)`$ and the original cancelled scattering quantity $`I_{\rho,k}`$, the [radial identity (11)–(13)](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#retaining-the-spectral-cancellation) consequently gives, if $`q_d<1`$,
```math
 \ln\det G_{\mathrm{keep}}-2kH+kd\ln\rho
 \ \le\ I_{\rho,k}\ \le
 \ln\det G_{\mathrm{keep}}-2kH-\ln(1-q_d).
```
At the radial limit the absolute logarithmic error from deleting all these large-overlap channels is $`O(d e^{-cd/4})`$ as $`d\to\infty`$. Controlling the determinant of the retained small-overlap differences still requires their native directions.

## Independent modular labels on fair determinant bases

Let $`p`$ be prime, $`x\in\mathbb{F}_p^\times`$ and $`X`$ the difference of two independent fair width-$`m`$ binary words. Its coordinates independently have mass $`1/2`$ at zero and $`1/4`$ at either sign. Write $`Z=\sum_{j<m}X_j x^j`$ and $`\nu(z)=\Pr(Z=z)`$. The autocorrelation inequality gives $`\nu(z)\le u=\nu(0)`$; put $`E=-\ln u`$ and assume $`E\ge1`$. Let $`A`$ be any real rank-$`d`$ matrix on the original sites, $`G=AA^\top`$, and $`y(X)=G^{-1/2}AX`$. Then $`\mathbb{E}[yy^\top]=I_d/2`$.

An ordered determinant basis consists of $`d`$ actual word pairs, with density
```math
 \frac{2^d}{d!}\det[y(X_1),\ldots,y(X_d)]^2
 \tag{5}
```
relative to the independent fair law. Equivalently, at a step with $`r`$ dimensions remaining, let $`P_r`$ be the orthogonal projection onto the complement of the earlier columns and draw the next original pair with density $`2\|P_ry(X)\|^2/r`$. Isotropy gives conditional mean one, and multiplying these densities verifies (5) by Gram–Schmidt. Zero residuals have zero selection probability. Cauchy–Binet therefore identifies the probability of any order-independent restriction with its fraction of the full Gram determinant. Coincident modular differences keep their separate word-pair columns.

For any past history and any prescribed residue $`z`$ of positive mass, the probability that the next label equals $`z`$ is at most
```math
 2\nu(z)\left[\ln 2+\frac{2}{r}\ln\frac1{\nu(z)}\right].          \tag{6}
```
Indeed $`Q_r=A^\top G^{-1/2}P_r G^{-1/2}A`$ is an orthogonal projection of rank $`r`$. Gaussian linearization and $`\mathbb{E} e^{tX_j}=\cosh^2(t/2)\le e^{t^2/4}`$ give $`\mathbb{E} e^{\|Q_rX\|^2/2}\le2^{r/2}`$. Conditional Jensen on $`Z=z`$ proves (6); zero-mass residues never occur.

For each integer $`1\le B<p`$, the probability of a nonzero relation $`\sum_{i=1}^d b_iZ_i=0`$ with $`|b_i|\le B`$ is at most
```math
 6E(2B+1)^d e^{-E}.                                             \tag{7}
```
For a fixed nonzero coefficient list, condition on the history up to but excluding its last nonzero coefficient. The required residue at that step is uniquely determined since the coefficient is invertible modulo $`p`$. On $`0<t\le e^{-E}`$, both $`t`$ and $`t\ln(1/t)`$ are increasing as $`E\ge1`$. Thus (6) is at most $`6E e^{-E}`$ for every history. Sum over the coefficient lists.

For the double-width native polynomial chosen by the [free-dilation estimate (8)–(9)](scattering-through-a-free-dilation-between-two-binary-words.md#an-upper-bound-from-the-original-word), let $`A`$ be its original-width remainder matrix at $`m=\lceil\log_2p\rceil`$. In the slow regime $`E=o(m)`$ put $`c=\ln(\sqrt{3/2}/1.003)`$ and $`q_d=2e^{-cd/4}[d\ln2+cd/2+2/e]`$. The [relative trace estimate (4)](#fair-modular-overlaps-with-native-pair-labels) shows, for $`E/m`$ sufficiently small, that the basis contains a label with $`\nu(z)/u\ge e^{-cd/2}`$ with probability at most $`q_d`$. For any fixed relation, condition on the history before its last nonzero coefficient. If the required residue fails the strict cutoff, the relation and the all-low event cannot both occur. Otherwise, apply (6) to that residue with $`\nu(z)<e^{-E-cd/2}`$ and drop the remaining cutoff constraints. This bounds the joint event without conditioning the sampling law on future labels. The union bound shows that the determinant fraction of bases simultaneously passing the cutoff and having no nonzero $`B`$-bounded modular relation is at least
```math
 1-q_d-6(E+cd/2)(2B+1)^d e^{-E-cd/2}.                         \tag{8}
```
In particular suppose $`d\to\infty`$ and $`E/d\to\infty`$. The latter follows in the slow regime from $`d\ll E/\ln(2+m/E)`$ in the cited estimate. Set $`T=\exp[(E-2\ln(1+E+d))/d]`$, $`B=\lfloor(T-1)/2\rfloor`$. Eventually $`T\to\infty`$, $`1\le B<p`$ by $`E\le\ln p`$, and (8) tends to one. At each passing basis the $`(B+1)^d`$ modular sums of its labels with digits $`0,\ldots,B`$ are distinct. Their logarithmic number is at least $`E-2\ln(1+E+d)-d\ln4=(1-o(1))E`$ since $`B+1\ge T/4`$ for $`T\ge2`$. Each label is an actual difference of original words. The box uses repeated copies of those differences; realizing it by a single original binary word would require further information.

## Higher stack returns and the side length of a determinant basis

Let $`x\in\mathbb{F}_p^\times`$. At width $`m`$ let $`X`$ be the difference of two independent fair binary words and $`Z=\sum_{j<m} X_jx^j`$. Write $`W_s`$ for the probability that $`s`$ independent copies of $`Z`$ sum to zero, and $`u=W_1=e^{-E}`$. For any real $`d`$-by-$`m`$ rank-$`d`$ matrix $`A`$, put $`G=AA^\top`$, $`y=G^{-1/2}AX`$. An ordered basis is sampled from $`d`$ original pairs with density $`(2^d/d!)\det[y_1,\ldots,y_d]^2`$ relative to their independent fair law. An order-independent event has this probability as its fraction of the Cauchy–Binet sum for $`\det G`$. Its residues $`Z_i`$ are actual word differences even if several native labels share a residue. [The determinant law, (5)](#independent-modular-labels-on-fair-determinant-bases)

Suppose $`2\le L\le d`$, $`E/d\ge12`$, and $`W_r/u\le(3/\sqrt r)^d`$ for $`1\le r\le L`$. Set
```math
 B=\left\lfloor e^{E/d-12}\sqrt L\right\rfloor .
```
Then $`1\le B<p`$. With determinant probability at least
```math
 1-2(8d+2)e^{-(4-(\ln2)/2)d}
       -d\sqrt L\,(192e)^d e^{-12d},                              \tag{9}
```
the modular labels obey no nonzero integer relation with coefficients bounded by $`B`$ in absolute value. At each such basis the modular box $`\{\sum_i b_iZ_i:0\le b_i\le B\}`$ has logarithmic cardinality at least $`E+(d/2)\ln L-12d`$.

**Density relative to independent word pairs.** The basis law is exchangeable, and its first word pair is sampled with density $`2\|y\|^2/d`$ by isotropy. The squared norm $`T=\|y\|^2`$ of an independent pair satisfies $`\mathbb{E} e^{T/2}\le2^{d/2}`$: write the exponential as the Gaussian average of $`\exp\langle g,y\rangle`$ on the whitened row space and apply $`\cosh^2(t/2)\le e^{t^2/4}`$ independently at each site. Thus $`\Pr(T>t)\le2^{d/2}e^{-t/2}`$. By exchangeability the determinant probability of drawing any pair with $`T>8d`$ is at most $`2\mathbb{E}[T\mathbf1_{\{T>8d\}}]\le 2(8d+2)2^{d/2}e^{-4d}`$. On the other outcomes Hadamard gives the pointwise joint density bound $`(16d)^d/d!\le(16e)^d`$.

**Relations on independent pairs.** On the additive dual let $`F(t)=\mathbb{E} e^{2\pi i tZ/p}=\prod_{j<m}\cos^2(\pi t x^j/p)`$. Thus $`0\le F\le1`$ and $`W_r=p^{-1}\sum_t F(t)^r`$ is decreasing in $`r`$, with $`W_r\ge1/p`$. In particular $`W_L\ge1/p`$ and the hypothesis imply $`e^{E/d}\sqrt L\le3p^{1/d}`$, giving $`B<p`$. Fix a vector of coefficients in $`[-B,B]^d`$ with $`s`$ nonzero coordinates. On independent word pairs the zero-relation probability equals $`p^{-1}\sum_t\prod_{b_i\ne0}F(b_it)`$. Each nonzero $`b_i`$ permutes the dual, so Hölder with $`s`$ equal exponents bounds the probability by $`W_s`$ for arbitrary coefficients and signs. In particular it is at most $`u(3/\sqrt{\min(s,L)})^d`$, including when $`s>L`$.

For $`1\le s\le d`$, concavity of $`s\mapsto\ln\min(s,L)`$ and its endpoint values give
```math
  (s/d)\ln L-\ln\min(s,L)\le (\ln L)/d.
```
Hence $`B^s e^{-E}\min(s,L)^{-d/2}\le\sqrt L\exp[-(1-s/d)E-12s]\le\sqrt L\,e^{-12d}`$. Sum over at most $`\binom ds(2B)^s`$ coefficient vectors for each $`s`$. Paying the joint density $`(16e)^d`$ only on the bounded-norm event, and using $`\binom ds 2^s\le4^d`$, bounds its bad probability by the last term of (9). A collision between two points of the box would give one of these relations. Finally $`B+1\ge e^{E/d-12}\sqrt L`$ gives the cardinality bound including the rounding.

**Application to the original prime-field walk.** Take $`m=\lceil\log_2p\rceil`$, $`h=E/m`$, and $`D`$ the full double-width plateau polynomial in the [free-dilation estimate, (8)–(9)](scattering-through-a-free-dilation-between-two-binary-words.md#an-upper-bound-from-the-original-word). Use its original-width remainder map for $`A`$, and $`d=\deg D`$. There is an absolute $`c_0>0`$ from that estimate such that at sufficiently small $`h`$ the hypotheses on $`W_r`$ hold throughout $`1\le r\le L=\min(d,\lfloor e^{c_0/h}\rfloor)`$. Indeed for $`r\ge2`$ the native bound there is $`(1.003\sqrt{2/(r+1)})^d`$ relative to $`u`$, after multiplying by the displayed transfer factor. The logarithm of the transfer factor is $`o(d)`$ uniformly for $`r-1\le e^{c_0/h}`$ as $`h\to0`$. The constant 3 therefore suffices. For $`r=1`$ the claim follows from $`W_1=u`$.

Along any such sequence with $`h\to0`$ and $`d\to\infty`$, the plateau degree estimate $`d\ll E/\ln(2+1/h)`$ supplies $`E/d\ge12`$ eventually. Then $`L\to\infty`$, and the positive additive term $`(d/2)\ln L-O(d)`$ in the logarithm of the modular box is larger than a constant times $`d`$. One may simultaneously restrict to labels of small fair relative overlap: deleting the additional $`q_d=O(d e^{-c d/4})`$ of determinant probability in [the relative trace bound (4)](#fair-modular-overlaps-with-native-pair-labels) enforces $`\nu(Z_i)/u<e^{-cd/2}`$ at every site, where $`\nu`$ is the law of $`Z`$ and $`c=\ln(\sqrt{3/2}/1.003)`$. Realizing the same coefficient box inside one binary window would require control of shared input positions and repeated labels.

Varying the bit probabilities within the original geometric word gives a separate estimate for its actual endpoint count $`Y`$. When $`hE/d\to0`$, the excess $`\ln Y-E`$ grows faster than $`d`$. [Packing biased binary words in the native coordinates](biased-packets-inside-the-support-of-one-original-binary-word.md).
