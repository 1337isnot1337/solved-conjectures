# One balanced Cayley graph tests first-block binary growth

At an odd prime $`p`$ take $`x\ne0`$ and an even width $`n\ge2`$. Let $`u`$ be the probability that two independent fair binary subset sums on $`1,x,\ldots,x^{n-1}`$ agree. Put $`E=-\ln u`$, and let $`Y`$ be the number of distinct sums. Choose signs in pairs, $`\varepsilon_{2i}=\eta_i`$ and $`\varepsilon_{2i+1}=-\eta_i`$. Form the undirected Cayley multigraph on $`\mathbb F_p\times\mathbb Z/2`$ using the $`2n`$ steps

```math
       (\pm x^j,(1-\varepsilon_j)/2),\qquad 0\le j\lt n.
```

Normalize adjacency by its degree. On functions changing sign between the two copies, its operator norm is the single number

```math
      L=\max_{h\in\mathbb F_p}\left|\frac1n
                   \sum_{j=0}^{n-1}\varepsilon_j\cos(2\pi h x^j/p)\right|.
```

Indeed these are the absolute eigenvalues on the characters $`(y,s)\mapsto(-1)^s e^{2\pi i h y/p}`$. At $`h=0`$ the eigenvalue vanishes by the paired signs. Equivalently the numerator is the difference between one signed cosine sum on the even powers, evaluated at $`h`$ and at $`xh`$.

There is **one computable infinite choice** of $`(\eta_i)`$ such that at every odd prime, every multiplier and every even width,

```math
              \ln Y\ \ge\ E\ \ge\ c n L^2-C\ln(2n).                      \tag{1}
```

Thus one observed eigenvalue supplies a lower bound for the number of sums at that same mark. In the other direction, for **every** choice of signs, if the powers are distinct up to sign and $`e=E/n`$, then

```math
                    L\ge c\,\frac{e}{(\ln(2/e))^2}.                       \tag{2}
```

The constants are absolute. At a single specified prime and even width, independent fair choices of the pair signs satisfy (1) simultaneously for all nonzero multipliers with probability at least $`1-O(n^{-4})`$.

In particular take $`n=2\lfloor\lceil\log_2p\rceil/2\rfloor`$, omitting at most one bit from the original block. Its collision probability changes by at most a factor of two, since the extra bits can match. At orders greater than $`\sqrt p`$, Lehmer's conjecture is equivalent to $`L`$ having a fixed positive lower bound for this one family of graphs. All primes and multipliers use the same labels at the same positions. The lower bound on $`L`$ at this scale remains open. [Original-width collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md)

## A sign estimate on the actual set of Fourier rows

More generally take $`n`$ elements $`a_j`$ of a finitely generated discrete abelian group, and let $`G`$ be its compact character group with probability Haar measure. Write $`z_j(h)=h(a_j)`$ and $`d(h,k)^2=\sum_j|z_j(h)-z_j(k)|^2`$. The mean of $`F(h)=\prod_j|(1+z_j(h))/2|^2`$ is the collision probability $`u`$ by character orthogonality. Pointwise,

```math
           F(h)\le \exp[-d(h,1)^2/4].
```

The ball at the identity of radius $`R=2\sqrt{E+\ln2}`$ therefore has measure at least $`u/2`$. A maximal family at pairwise distances greater than $`2R`$ gives a cover by at most $`2/u`$ balls of radius $`2R`$, since the radius-$`R`$ balls at its centers are disjoint. For any signs the cosine sum changes by at most $`2R\sqrt n`$ between a point and its chosen center.

At a center the paired random sum is $`\sum_i\eta_i(\mathop{\mathrm{Re}}z_{2i}-\mathop{\mathrm{Re}}z_{2i+1})`$, a sum of independent centered variables with sum of squared coefficient magnitudes at most $`2n`$. Hoeffding's inequality and the cover show that, for every $`s\ge1`$ and an absolute $`B`$,

```math
  \Pr_\eta\left\{\sup_{h\in G}\left|\sum_j\varepsilon_j
                     \mathop{\mathrm{Re}}z_j(h)\right|
                        > B\sqrt{n(E+s)}\right\}\le e^{-s}.                \tag{3}
```

For one prime at a specified even width, at most $`O(nZ)`$ marks can have $`u\ge1/Z`$ when $`2^{-n}\le1/(2Z)`$. Draw the difference of two fair binary polynomials. It is identically zero with probability $`2^{-n}`$ and otherwise has at most $`n-1`$ roots. Sum the nonidentical return probability over the marks. For the other bands $`E\ge n\ln2-O(1)`$ and the deterministic bound $`L\le1`$ suffices. Grouping marks by dyadic $`Z`$ and applying (3) with $`s=C(\ln Z+\ln(2n))`$ proves the stated single-prime probability.

## One labeling in all characteristics

Take a dyadic band $`1/Z\le u\le2/Z`$, with $`Z`$ a power of two. We need only treat $`2^{-n}\le1/(4Z)`$ by the same elementary bound in the remaining bands. At most $`4nZ`$ complex numbers have native collision probability at least $`1/(2Z)`$ at width $`n`$. The preceding nonidentical root count applies over the complex numbers, with cost at least $`1/(4Z)`$ per root. Such a root satisfies a nonzero signed polynomial equation. After removing initial zeros and normalizing the sign, its nonzero roots are algebraic units.

Except for $`O(n^3\ln(2n)Z^2)`$ prime–multiplier pairs across **all primes**, a mark in this band is the reduction of one of those units. To see this, again draw a nonzero returning difference $`F`$ (the unconditioned probability at a given mark is at least $`3/(4Z)`$). For realized $`F`$, every nonzero returning mark is a root of one of its at most $`n`$ monic irreducible unit factors $`P`$. Each such factor has degree at most $`n`$ and $`M(P)\le\sqrt n`$. If $`P`$ has native collision probability below $`1/(2Z)`$, a second independent signed difference $`J`$ at a returning mark in the band vanishes there but fails to vanish at a root $`\alpha`$ of $`P`$ with probability at least $`1/(2Z)`$. Here the second word is an independent difference of fair words.

Every such disagreement forces the prime to divide the nonzero integer $`\mathop{\mathrm{Res}}(P,J)`$ of absolute value at most $`n^{\deg P}M(P)^{n-1}`$. For fixed $`P,J`$ this gives at most $`O(n^2\ln(2n))`$ prime–root pairs, allowing up to $`\deg P`$ roots per prime. Averaging first over $`J`$, summing over the factors of $`F`$, then averaging over $`F`$ proves the exceptional count. For marks having a native source of sufficient collision probability there is no union cost over reducing primes. Every finite Fourier row at every such reduction belongs to the compact character group of $`\mathbb Z[\alpha]`$ by precomposition with evaluation modulo $`p`$. Thus the supremum in (3) at that one unit controls every one of its reductions.

Apply (3) to the at most $`4nZ`$ native sources and the exceptional prime–root pairs, with $`s=B_1(\ln Z+\ln(2n))`$. The resulting probabilities, summed over all bands and widths, have an effective summable tail for a sufficiently large absolute $`B_1`$. The random infinite sequence of pair signs therefore works almost surely with an adjustment for finitely many widths. Cauchy–Schwarz gives $`u\ge1/Y`$, proving the first inequality of (1).

For computability one may instead impose these sufficient sign tests beyond an effective starting width where their total failure probability is below $`1/4`$. The finite list at each width is computable. Enumerate the irreducible factors of the signed word differences and take as possible exceptional primes the divisors of the nonzero resultants of pairs of distinct factors. If a returning nonzero mark belongs to just one factor across this entire list, all its binary collisions agree with the native ones for that factor, so it is already covered. For the primes enumerated test only the exceptional pairs in their respective bands. For a native source use the torus of its power basis, on which the Fourier rows are integer Laurent monomials. Suprema of the real cosine polynomial on this torus can be tested by real algebraic quantifier elimination. All finite tests may use the larger integer-squared threshold $`B_2 n(1+\log_2 Z+\lceil\log_2(2n)\rceil)`$ for the unnormalized sum squared.

In each prefix cylinder the absolute probability of infinite extensions avoiding every imposed failure is computable by finite enumeration and the effective tail bound. Starting with the empty prefix, search both children until one is certified to have positive good measure, and select that child. The resulting sequence avoids all imposed finite failures. One can additionally require the pair signs $`\eta_i`$ to form a normal binary sequence by adding the usual summable finite block-frequency tests. This construction has no running-time bound of practical size. [Effective prefix selection and block-frequency tests](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md#choosing-one-computable-word)

## Why large first-block entropy forces an odd eigenvalue for any labeling

Let $`b`$ be the largest number of positions on which all binary subset sums are distinct and put $`\beta=b/n`$. Conditioning on the other bits yields $`E\ge b\ln2`$. Taking lexicographically minimal representatives of the endpoints and applying Sauer–Shelah gives $`Y\le\sum_{j\le b}\binom nj`$. Hence $`E/n\le\beta\ln(\mathrm e/\beta)`$, in particular $`\beta\gg e/\ln(2/e)`$. [Binary rank and support](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

We record a real Sidon inequality, which permits arbitrary real coefficients $`a_j`$. For $`\chi_j(h)=e^{2\pi i h x^j/p}`$, when the powers are distinct up to sign,

```math
 \max_h\left|\sum_j a_j\,\mathop{\mathrm{Re}}\chi_j(h)\right|
         \gg \frac{\beta}{\ln(2/\beta)}\sum_j|a_j|.                       \tag{4}
```

A maximal-size dissociated set of indices has $`2n-1`$ translates with offsets from $`1-n`$ to $`n-1`$, truncated to the observation window. Each translate stays dissociated by multiplication by a power of $`x`$, and these translates cover each index exactly $`b`$ times. Choose one translate $`I`$ accounting for at least $`\beta/2`$ of the total absolute coefficient mass. Put $`s_j=\mathrm{sign}(a_j)`$ on $`I`$, with either sign at zero. For real $`|t|\le1`$ the nonnegative Riesz product and a real polynomial are

```math
 R_t(h)=\prod_{j\in I}(1+t s_j\mathop{\mathrm{Re}}\chi_j(h)),\qquad
 g(t)=p^{-1}\sum_h R_t(h)\sum_j a_j\mathop{\mathrm{Re}}\chi_j(h).
```

The mean of $`R_t`$ is one by dissociation. The sum of absolute monomial coefficients in $`g`$ is at most $`\sum_j|a_j|`$. Indeed, for each target frequency the absolute terms in its Riesz coefficient are dominated termwise by those with all signs positive and $`t=1`$. That Fourier coefficient has absolute value at most the mean of the nonnegative product, which is one. By orthogonality and the absence of sign aliases, $`g'(0)=\tfrac12\sum_{j\in I}|a_j|`$.

Truncate $`g`$ at degree $`D\ge1`$. Its error on $`[-1/2,1/2]`$ is at most $`2^{-D}\sum|a_j|`$, while its derivative at zero is unchanged. Bernstein's inequality for an algebraic polynomial on this interval bounds that derivative by $`2D`$ times the sup norm. The full $`|g(t)|`$ is at most the left side of (4) because $`R_t`$ is a probability density. Choosing $`D\asymp\ln(2/\beta)`$ with $`2D2^{-D}\le\beta/8`$ proves (4). This is a quantitative interpolation argument of the kind used for proportionally dissociated sets. [Bernstein's inequality](https://arxiv.org/abs/2104.02348) · [Sanders, approximate interpolation on dissociated sets, Proposition 3.3](https://arxiv.org/pdf/math/0605522#page=3)

Taking $`a_j=\varepsilon_j`$ proves (2). For example the unconditional original-width rank estimate $`\beta\gg(\ln\ln n/\ln n)^3`$ gives $`L\gg(\ln\ln n)^2/(\ln n)^3`$ for every labeling at every sufficiently large eligible prime. The passage to even width loses at most one independent index. A lower bound independent of $`n`$ would give the first-block power saving in (1). [Uniform finite-field rank estimate](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## An explicit graph for the uniform lower-bound question

For the equivalence with Lehmer one may explicitly form the pair labels by concatenating the positive integers in binary, $`1,10,11,100,101,\ldots`$, mapping the two digits to the two signs. For this particular graph, too, a positive lower bound for $`L`$ at all sufficiently large high-order marks is equivalent to Lehmer's conjecture. The quantitative every-mark estimate (1) uses the choice constructed above.

In fact take any normal sequence of pair labels and fix a nontorsion algebraic unit $`\alpha`$ of log measure $`H`$. At every reduction of $`\alpha`$ the graph norm is bounded by the corresponding native supremum. Fix $`k`$, decompose a prefix of the pair labels into complete blocks of $`k`$ pairs, and use the triangle inequality for the supremum. A shift of the powers composes every native character with multiplication by a power of $`\alpha`$, so a complete block is bounded by its own length-$`2k`$ supremum at the original origin. Average over the $`k`$ offsets. The partial end blocks cost $`O(k/n)`$ after normalization, and the complete sliding blocks have uniform limiting sign-pattern frequencies by normality. Integrating (3) in its tail parameter bounds the limiting upper norm by

```math
                C\sqrt{\frac{1+E_{2k}(\alpha)}{2k}},
```

where $`E_{2k}(\alpha)`$ is the native collision entropy. Conjugate-coordinate packing at the fixed unit gives $`E_{2k}(\alpha)\le 2kH+O_\alpha(\ln(2k))`$. Sending $`k`$ to infinity shows the upper limit along its reductions at growing widths is at most $`C\sqrt H`$. Each fixed nontorsion unit has reductions of order greater than $`\sqrt p`$ at a positive proportion of the primes in every sufficiently large dyadic interval. Hence arbitrarily small positive $`H`$ precludes a single positive lower bound for these explicit graphs. Under Lehmer the first-block entropy and (2) give that lower bound for every labeling. [Native packing and high-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Normality of concatenated integers in any base](https://users.renyi.hu/~p_erdos/1946-01.pdf)
