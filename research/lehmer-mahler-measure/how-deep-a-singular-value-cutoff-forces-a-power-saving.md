# How deep a singular-value cutoff forces a power saving

Let $`D`$ be the affine difference walk $`z\mapsto xz+\xi-\xi'`$ on $`\mathbb F_p`$ for independent fair bits. Fix $`r=3/4`$ and write $`N_x(s)`$ for the number of singular values of $`rI-D`$ at most $`s`$, counted with multiplicity. Put $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, $`g=\ln(4/3)`$ and
```math
                 f(Q)=\left(\frac{\ln(2+Q)}{\ln\ln(3+Q)}\right)^3 .
```
At each fixed $`B\ge1`$, a uniform power saving in $`N_x(p^{-B})`$ at all multipliers of order greater than $`\sqrt p`$ is equivalent to Lehmer's conjecture. Allowing the cutoff to move gives an unconditional bound. For every $`0<\epsilon<1`$ and every fixed $`a>0`$ there is a $`c=c(\epsilon,a)>0`$ such that, outside $`O_{\epsilon,a}(X^\epsilon)`$ primes on each dyad $`X<p\le2X`$, **every** such multiplier satisfies
```math
                     N_x(p^{-a f(Q)})\le p^{1-c}.                         \tag{1}
```
The exceptional primes are common to all the multipliers. The depth needed for a specific marked algebraic unit is measured by the reciprocal of its logarithmic Mahler measure. This also gives a converse when the degree lies within the norm bound below. [The fixed-cutoff criterion](the-positive-abel-trace-at-roots-of-doubling-of-growing-degree.md#the-mass-in-every-singular-value-annulus)

## A witness tested beyond the original binary width

Write $`b_m(x)`$ for the maximum number of sites among $`0,\ldots,m-1`$ whose binary sums are all distinct. At every sufficiently large $`m`$,
```math
     BQ\ge gm+\ln12
       \quad\Longrightarrow\quad N_x(p^{-B})\le 2mp\,e^{-b_m(x)/144}.    \tag{2}
```
Indeed, the truncated inverse $`P_m=\sum_{i<m}r^{-i-1}D^i`$ has norm at most $`4r^{-m}`$. Outside the Fourier inputs $`l`$ for which $`F_m(l)=\prod_{i<m}\cos^2(\pi lx^i/p)>r^m/2`$, the error $`I-(rI-D)P_m`$ has norm at most $`1/2`$. The left singular subspace at threshold $`1/(3\|P_m\|)`$ can have dimension at most the number of these inputs. The translated dissociated-set argument for the original width applies at this $`m`$: the sum of the cosines of the doubled phases exceeds $`m/3`$, one of fewer than $`2m`$ translates of a dissociated witness captures more than $`b_m/6`$, and the Riesz product with tilt $`1/12`$ gives the indicated count. [Truncated inverse and translated witnesses](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

Put $`Q_0=\ln X`$ and choose a sufficiently small fixed $`\delta>0`$. Marks with $`b_n(x)\ge\delta Q_0`$ already have a fixed saving by (2) at $`B=1`$. For all other marks the original-width inverse supplies a marked monic irreducible nontorsion unit polynomial of degree $`d\ll\delta Q_0`$ and logarithmic Mahler measure $`0<H\ll\delta`$. Before seeing the prime one can form a list of at most $`\exp(C(1+\delta^2Q_0))`$ such polynomials covering all these marks. The dyad entails only boundedly many possible original widths. Dobrowolski's theorem gives $`H\ge c_0/f(Q_0)`$ with an absolute $`c_0>0`$, using the positive gap in bounded degree. At its complex root $`\alpha`$ the finite native rank satisfies $`b_m(\alpha)\ge c_1 mH`$ for all $`m`$, with absolute $`c_1>0`$ after our choice of $`\delta`$. [Source and catalogue bounds (1)–(2)](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md) · [Finite native rank](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

For each polynomial take the widths $`m=2^j\lceil Q_0\rceil`$ from $`j=0`$ up to and including the first width at least $`Q_0/H`$. At each width choose one native dissociated set of $`b=\lfloor\theta Hm\rfloor`$ sites with $`0<\theta<c_1`$. It suffices to discard the prime divisors of the nonzero norms of the nonempty signed words on these sites. For each word the log absolute norm is at most $`d\ln(2m)+mH=O(Q_0\ln(2Q_0))`$, so it costs $`O(\ln(2Q_0))`$ dyadic primes and protects every marked root there. The total across all widths and polynomials is bounded by
```math
       \exp\big[(C\delta^2+3\theta\ln 3)Q_0+O(\ln(2Q_0))\big].
```
Choose $`\delta,\theta`$ small enough that this is $`O(X^\epsilon)`$. At every remaining small-rank mark there is consequently one source for which, simultaneously for all real $`B\ge1`$,
```math
 N_x(p^{-B})\le C Q f(Q)\,p\,
       \exp[-c_\epsilon Q\min(BH,1)].                                   \tag{3}
```
To apply (2), choose the largest tested width at most $`\min(BQ,Q_0/H)`$, taking the initial width if rounding differs by one. It is comparable to $`Q\min(B,1/H)`$ and has $`gm+\ln12<BQ`$ for large $`p`$. The surviving witness gives $`b_m(x)\ge\lfloor\theta Hm\rfloor`$. Equation (1) follows by taking $`B=a f(Q)`$, using the lower bound for $`H`$ and absorbing the polynomial prefactor.

## The threshold at each reduction of a given unit

Suppose now that a high-order mark is a reduction of a nontorsion unit of degree $`d`$ and log measure $`H\to0`$, with $`d\ln(2Q)=o(Q)`$. There is no exceptional prime in this statement. Along any such sequence and for any real $`B\ge1`$,
```math
                  N_x(p^{-B})=p^{1-o(1)}
                        \quad\Longleftrightarrow\quad BH\longrightarrow0.
                                                                         \tag{4}
```
For the upper bound in (3), work with the dyadic widths up to $`Q/(4H)`$ and use a width comparable to $`\min(BQ,Q/(4H))`$. Now every signed word of that width lifts exactly because $`d\ln(2m)+mH<Q`$ at these selected widths. Dobrowolski gives $`m\ll Q f(Q)`$, so the degree hypothesis pays the first term. Thus the native rank lower bound proves (3) with absolute constants and avoids all sieving.

For the lower bound, whenever $`\limsup BH<g`$ we have the quantitative estimate
```math
                    \frac{\ln N_x(p^{-B})}{Q}
                          \ge 1-\frac{BH}{g}-o(1).                       \tag{5}
```
Choose $`\eta\downarrow0`$ slowly enough that $`d\ln(Cd/\eta)=o(Q)`$ and $`g_\eta=g+\ln\cos^2(\pi\eta)>0`$. Put $`j=\lceil(BQ+\ln4)/g_\eta\rceil`$. The native trace-box count gives at least $`p(c\eta/d)^d e^{-jH}`$ starts with all their first $`j`$ phases within $`\eta`$ of an integer. Here $`j\ge d`$ and this count is exponentially large in $`Q`$. At each of these starts $`r^{-j}F_j(l)\ge 4p^B`$. [Trace boxes at each reduction](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-starts-with-uniformly-small-phases)

Uniformly for order greater than $`\sqrt p`$, one can choose $`T=p^{o(1)}`$ greater than $`j`$ and below the order such that every nonzero start satisfies $`F_T(l)\le r^T`$. Indeed one can take the short-progression contraction length, a subpower of $`p`$, and round $`j+1`$ up to a multiple of it. Take disjoint time windows $`0,\ldots,T`$ on the frequency cycles of the retained nonzero starts, losing a factor at most $`2T+1`$. The test vectors $`P_T e_l`$ have disjoint supports as do their images under $`rI-D`$. Their norms are at least $`r^{-j-1}F_j(l)`$, and the images have norm at most two. Min–max now gives (5), since $`jH=(BH/g+o(1))Q`$ and $`\ln T=o(Q)`$. This proves the forward population estimate in (4), and (3) excludes near-full counts on every subsequence with $`BH`$ bounded below. It also shows that the smallest singular value at these reductions is at most $`p^{-(g-o(1))/H}`$ by taking a diagonal sequence of fixed margins in (5). [Uniform contraction in subpower length](how-completed-excursions-count-small-singular-values-of-the-affine-walk.md#the-count-at-logarithmic-height)


The actual collision probability gives a degree-free lower bound. Write $`u_m=p^{-1}\sum_l F_m(l)`$ and $`h=-\ln u_n/n`$. At any sequence of high-order marks with $`h\to0`$, for $`B\ge1`$ and $`\limsup Bh<g`$,
```math
                 \frac{\ln N_x(p^{-B})}{Q}\ge1-\frac{Bh}{g-h}-o(1).      \tag{6}
```
Take $`j=n\lceil(BQ+\ln8)/(n(g-h))\rceil`$. Independent block collisions give $`u_j\ge u_n^{j/n}=e^{-jh}`$. At least $`p e^{-jh}/2`$ starts then have $`F_j\ge e^{-jh}/2`$, giving $`r^{-j}F_j\ge4p^B`$. Here $`jh/Q\le Bh/(g-h)+O(h)`$, and $`j\ll Q f(Q)`$ since the unconditional original-width rank bound gives $`nh\ge b_n(x)\ln2\gg Q/f(Q)`$. The disjoint trials used for (5) prove (6). In particular the least singular value is at most $`p^{-(g-o(1))/h}`$ along these sequences, irrespective of any choice of algebraic lift. [Original-width rank bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## An exact distribution of depths

For a nontorsion algebraic unit put $`\rho=\lim_{m\to\infty}b_m(\alpha)/m`$, which exists by subadditivity. Since $`2^{b_m}\le |S_m(\alpha)|\le (Cm)^d e^{mH}`$, we have $`\rho\ln2\le H`$. Suppose a sequence of marked units satisfies
```math
           0\lt H\le1,\qquad d\ln(2Q)=o(Q),\qquad
                       \frac{\rho\ln2}{H}\longrightarrow1 .
```
There is one set of relative density one among primes, common to all these sequences, such that for high-order reductions on that set,
```math
 \frac{H}{Q}\ln\frac1{s_{\min}(rI-D)}\longrightarrow g,\qquad
 \frac{\ln(1+N_x(p^{-b/H}))}{Q}
              \longrightarrow (1-b/g)_+\quad \text{for every fixed }b>0. \tag{7}
```
For every $`b>g`$ the count is eventually zero. **At every prime** the count limit in (7) holds for $`0<b\le g\ln(2r)/\ln2`$. The native trace-box argument of (5) gives the lower bound $`1-b/g-o(1)`$ for each fixed $`0<b<g`$ on every sequence here: the same proof with $`B=b/H`$ uses only $`d\ln(2Q)=o(Q)`$, $`0<H\le1`$ and the fixed positive margin $`g-b`$.

Write $`w(t)=\cos^2(\pi t)`$. Haar measure on the compact character group of $`\mathbb Z[\alpha]`$ obeys the fractional moment bound, for every $`j`$ and $`v\ge0`$,
```math
 \int\prod_{i\lt j}[w(\chi(\alpha^i))+v]^\rho\,d\chi
                         \le (1/2+v)^{\rho j}.                            \tag{8}
```
Take a largest dissociated set in a width $`m`$, shift it by each integer from $`1-m`$ to $`j-1`$ and restrict each translate to the $`j`$ sites. Each site occurs $`b_m`$ times. On each translated set the Haar integral of the product of $`w`$ is $`2^{-\#\text{sites}}`$ by binary dissociation, also after any deletions. Expanding the product of $`w+v`$ therefore gives exactly $`(1/2+v)^{\#\text{sites}}`$. Hölder over the $`m+j-1`$ translates and then $`m\to\infty`$ gives (8). The very same averaging argument on the finite field gives (8) there at $`v=0`$ whenever every signed relation through width $`j`$ lifts to the given unit.

Here and below a singular value at most $`e^{-u}`$ requires an exceptional Fourier input of one of the following types:
```math
   r^{-T}F_T(l)>1/2,\qquad
   r^{-j}F_j(l)>e^u/(8T)\quad \text{at some }0\le j\lt T.               \tag{9}
```
More precisely the count is at most the number of inputs in the union. On vectors supported off the union, $`\|P_T v\|\le r^{-1}e^u\|v\|/8`$, by summing the norms of weighted permutations, and $`\|(I-(rI-D)P_T)v\|\le\|v\|/2`$. Intersecting with the left singular subspace proves the assertion as in (2). The stationary Fourier coordinate is a separate scalar of singular value $`1-r`$ and can be omitted at all thresholds below $`1-r`$.

First take $`T=\lfloor (1-\delta)Q/H\rfloor`$ for fixed $`0<\delta<1`$. Every signed relation through $`T`$ lifts by $`d\ln(2T)+TH<Q`$. Set $`I=\rho\ln(2r)`$. By the finite-field form of (8), the proportion of terminal exceptions in (9) is at most $`2^\rho e^{-IT}`$. For a prefix with $`r^{-j}F_j>e^{u'}`$ that proportion is at most $`e^{-Ij-\rho u'}`$ and the event requires $`j\ge u'/g`$. For $`u=bQ/H`$ and $`u'=u-\ln(8T)`$, summation over $`j<T`$ costs at most
```math
                T\exp[-(\rho\ln2/g)u']=\exp[-(b/g+o(1))Q].
```
Letting $`\delta\downarrow0`$, the exponent of the terminal proportion is at most $`-\ln(2r)/\ln2`$ in units of $`Q`$. This proves the all-prime assertion, including its endpoint.

For (7), put $`Q_0=\ln X`$ and $`T=\lfloor1.85 Q_0/H\rfloor`$ on $`X<p\le2X`$. For each fixed host and each width $`1\le j\le T`$, the native character torus contains disjoint translates of one box at the distinct triples $`(p,x,l)`$ with $`l\ne0`$. Its normalized volume is at least $`(\eta/d)^d e^{-\max(2Q_0,jH)}`$, and each of the first $`j`$ phases changes by at most $`\eta`$ on a translate. This estimate applies equally through primes dividing the index of the power order; it uses the intersection of the two evaluation ideals. Take $`\eta=1/Q_0`$. If a triple has $`r^{-j}F_j(l)>e^{u'}`$, then throughout its box the product of $`w+\pi\eta`$ is at least $`r^j e^{u'}`$, by the Lipschitz bound for $`w`$. Equation (8) bounds the total number of such triples for this host by
```math
 \exp[\,2Q_0+d\ln(d/\eta)-\rho j\ln(r/(1/2+\pi\eta))-\rho u'\,].
                                                                         \tag{10}
```
The same formula for the terminal exceptions uses $`u'=-\ln2`$. [Prime-character boxes and their volumes](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#fourier-contraction-just-after-the-native-saturation-time)

The overhead $`d\ln(d/\eta)`$ is $`o(Q_0)`$ and smoothing costs $`O(\rho T\eta)=o(Q_0)`$. Summing over $`T\ll Q_0 f(Q_0)`$ tests and the hosts in the bounded-measure catalogue costs $`e^{o(Q_0)}`$. Since $`1.85\ln(2r)/\ln2>1`$, all terminal exceptions occur on $`O(X^{1-c})`$ primes for some absolute $`c>0`$. For the prefix exceptions take $`u'=bQ_0/H-\ln(8T)`$. Again $`j\ge u'/g`$, so their total over all triples and widths is at most $`X^{2-b/g+o(1)}`$. Markov's inequality bounds the number of primes having more than $`X^{1-b/g+\epsilon}`$ exceptional inputs by $`X^{1-\epsilon+o(1)}`$ when $`b\le g`$. For $`b>g`$ even one exceptional input occurs on at most $`X^{2-b/g+o(1)}`$ primes. With (9) and the trace-box lower bound this proves (7), including the least singular value by taking fixed $`b`$ on either side of $`g`$.

To see the common-set quantifier, fix rational $`b,\epsilon>0`$ and use a sufficiently small fixed tolerance $`\delta`$ in $`d\ln(2Q)\le\delta Q`$ and $`\rho\ln2/H\ge1-\delta`$. The displayed costs denoted $`o(Q_0)`$ are then at most $`O_b(\delta Q_0)+o(Q_0)`$, including summing the Dubickas–Konyagin catalogue over the allowed degrees. Taking $`\delta`$ small leaves a fixed power saving in the exceptional-prime count. Include successively more rational tests as the dyads grow, slowly enough that the total excluded on each dyad is $`o(X/\ln X)`$. Every sequence satisfying the hypotheses eventually meets each fixed tolerance, and monotonicity extends the limit from rational to real $`b`$. [Bounded-measure catalogue](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#a-lattice-cutoff-from-the-measured-rank)

The hypothesis on $`\rho`$ includes any hypothetical sequence of Salem numbers tending to one from above: taking every $`k`$th power with $`k=\lceil\ln2/H\rceil`$ gives a dissociated list by domination at the expanding real conjugate. If $`\alpha^a=\beta`$ and $`[\mathbb Q(\alpha):\mathbb Q(\beta)]=a`$, dissociated lists in each of the $`a`$ residue lanes of a native $`\beta`$ list combine, by independence of $`1,\ldots,\alpha^{a-1}`$ over $`\mathbb Q(\beta)`$. Thus $`\rho(\alpha)\ge\rho(\beta)`$ and $`H(\alpha)=H(\beta)`$, giving the same conclusion for full-degree radicals.

There are unconditional examples with $`H\to\ln2`$. For $`d\ge2`$ the polynomial $`T^d-2T^{d-1}-1`$ has one real root $`\alpha_d>2`$ and all remaining roots strictly inside the unit circle. Indeed for a constant term $`-c`$ with $`0<c<1`$, Rouché applied to $`T^{d-1}(T-2)`$ on that circle gives $`d-1`$ roots inside. At $`c=1`$ the only boundary candidate is $`1`$, which is not a root. The polynomial is irreducible since each monic integral factor of positive degree with nonzero constant needs a root of modulus at least one. Thus $`\alpha_d`$ is a unit, $`H=\ln\alpha_d\to\ln2`$ and its full binary list is dissociated. Each fixed source has high-order reductions on a positive proportion of dyadic primes, so a diagonal sequence in the common prime set realizes (7). [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
