# A doubling test for slow modes on the exponent cycle

Fix a prime $`p`$, a multiplier $`x\in\mathbb F_p^\times`$ of order $`q`$ and a width $`n`$. Write $`Y`$ for the number of binary sums on $`1,x,\ldots,x^{n-1}`$. The additive Cayley graph chooses uniformly among the signed jumps $`\pm x^i`$. Its normalized Laplacian at frequency $`h`$ has eigenvalue $`\lambda(h)=n^{-1}\sum_{i<n}(1-\cos(2\pi hx^i/p))`$. In the frequency coset with representative $`h\ne0`$ consider the subset of the exponent cycle

```math
 A_h=\{j\in\mathbb Z/q:\lambda(hx^j)\le 1/32\}.
```

Start with $`B=\{0\}`$ and make $`m`$ successive choices $`B\leftarrow B\cup(B+t)`$. The resulting set comprises the subset sums of the chosen offsets, also called a Hilbert cube. Its size is at most $`2^m`$. Write $`d_h`$ for the least $`m`$ for which $`A_h`$ contains no translate of the resulting cube, with value infinity if this never occurs. This number depends only on the coset of $`h`$.

For fixed $`\gamma>0`$, at every sufficiently large prime with $`q\ge p^\gamma`$, a cube of dimension $`m`$ missing from just one coset implies

```math
 \ln Y\ \ge\ 2^{-m}\bigl(\min(\sigma_\gamma\ln p,n/64)-\ln2\bigr),
 \qquad \sigma_\gamma>0.                                                \qquad (1)
```

For $`n\asymp\ln p`$, uniform positive exponential growth of the ordinary binary sums in a family of such marks is equivalent to the existence of a uniformly bounded-dimensional missing cube in at least one coset per mark. Under positive growth one cube works in all cosets simultaneously. At every eligible prime, one cube has gap at least $`1/64`$ across all cosets and has dimension at most $`\log_2 F(n)+O_\gamma(1)`$, where $`F(n)=(\ln n/\ln\ln n)^3`$ for large $`n`$. Constants here and below can also depend on the fixed comparison constants between $`n`$ and $`\ln p`$. One common list of offsets per prime supplies these graphs simultaneously at every eligible multiplier, using $`O_\gamma(F(n))`$ disjoint windows on its original orbit. Equation (6) gives the sharper bound in terms of the dissociation rank at this individual multiplier.

## A missing pattern in one coset

Let $`W`$ be the uniform binary word evaluated at $`x`$, let $`\mathcal C=\Pr(W=W')`$ for an independent copy, and put $`f(h)=|\mathbb E e^{2\pi i hW/p}|^2`$. The additive Fourier coefficients of $`f`$ are nonnegative, sum to one and have constant coefficient $`\mathcal C\ge1/Y`$. Also

```math
 f(h)=\prod_{i\lt n}\frac{1+\cos(2\pi h x^i/p)}2
       \le e^{-n\lambda(h)/2}.
```

For any nonempty pattern $`B\subseteq\mathbb Z/q`$ the product $`\prod_{b\in B} f(hx^b)`$ has nonnegative Fourier coefficients of total mass one and constant coefficient at least $`\mathcal C^{|B|}`$. Every coset of $`\langle x\rangle`$ has absolute nonconstant additive Fourier bias at most $`p^{-\sigma_\gamma}`$ for $`q\ge p^\gamma`$, after decreasing the positive exponent and taking $`p`$ large. Hence in every individual coset,

```math
 \frac1q\#\{j:j+B\subseteq A_h\}
     \ge \mathcal C^{|B|}-p^{-\sigma_\gamma}-e^{-n/64}.                 \qquad (2)
```

Indeed on a translate failing the test the product is at most $`e^{-n/64}`$, and everywhere it is at most one. Equation (1) follows. Without any order hypothesis, a pattern missing from all cosets satisfies the same implication with $`p^{-1}`$ in place of $`p^{-\sigma_\gamma}`$, by taking the full additive average and removing $`h=0`$. [Exponential-sum bound for cosets and its heat consequence](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

## Doubling a common pattern

Suppose $`M`$ subsets $`A_i\subseteq\mathbb Z/q_i`$ each have density at most $`e^{-L}`$, $`L>0`$. Let $`q_{\max}=\max q_i\ge2`$. The offsets may be chosen as ordinary integers, shared by all the cycles. One common cube misses every mask after at most

```math
 \left\lceil\frac{\ln M}{L}\right\rceil+
 \left\lfloor\log_2^+\!\left(\frac{\ln q_{\max}}{L}\right)\right\rfloor+1
 \quad\text{choices},\qquad \log_2^+ u=\max(0,\log_2 u).               \qquad (3)
```

Given $`B`$ let $`R_i=\{j:j+B\subseteq A_i\}`$, write $`\rho_i=|R_i|/q_i`$ and set $`S=\sum_i\rho_i`$. After a doubling, $`R_i`$ becomes $`R_i\cap(R_i-t)`$. For $`t`$ uniform modulo a common multiple of the orders the expected new density is $`\rho_i^2`$. Some choice therefore reduces $`S`$ to at most $`\min(e^{-L}S,S^2)`$. The first term gets $`S`$ from at most $`Me^{-L}`$ down to $`e^{-L}`$ in the first number of steps in (3). Subsequent squarings give $`S<1/q_{\max}`$, when every residual set is empty.

For $`L\ge8`$ and $`\ln M\le L/8`$ one can require a strict majority of the cube windows to be fast at every starting site in every cycle. Count the $`2^m`$ subset sums with multiplicity here. On cycle $`i`$ put $`g_i(j)=\exp[-(L/2)\mathbf{1}_{j\notin A_i}]`$, of mean at most $`2e^{-L/2}`$. Doubling the multiset squares the sum of the mean products as an upper bound, by the same averaging with the product $`\prod_{b\in B}g_i(j+b)`$ in place of the indicator of $`R_i`$. The sum of means after $`m`$ choices is at most $`(2Me^{-L/2})^{2^m}`$. Any start with at most half fast sites contributes at least $`q_{\max}^{-1}e^{-L2^m/4}`$. Consequently a strict majority holds as soon as

```math
        2^m(L/4-\ln(2M))>\ln q_{\max}.                                 \qquad (4)
```

The coefficient is positive under the stated hypotheses and bounded below by an absolute multiple of $`L`$. For the power graph this gives Laplacian eigenvalues at least $`1/64`$ throughout those cosets for the walk uniformly sampling the whole multiset of windows.

## Size of the slow set

Let $`b`$ be the maximum number of dissociated sites among the first $`m_0=\lfloor n/2\rfloor`$ powers; all binary sums on these sites are distinct. Take a dissociated subset $`D`$ of size $`b'=\min(b,\lfloor\sigma_\gamma\ln p/(2\ln(3/2))\rfloor)`$. Uniformly over cosets,

```math
 |A_h|/q\le 4e^{-c_0 b'},\qquad c_0=\ln(3/2)-(\ln3)/16.               \qquad (5)
```

For a slow frequency, average the sum of the $`b'`$ defects $`1-\cos`$ on $`D+j`$ over $`0\le j\le n-m_0`$, identifying sites with their indices. Each initial index occurs at most $`b'`$ times, so the average is at most $`b'/16`$. At least half the shifts have sum at most $`b'/8`$. At such a shift the product of $`1+\cos/2`$ is at least $`e^{c_0b'}`$ by the chord bound on $`\ln(1+u/2)`$ for $`-1\le u\le1`$. Its constant Fourier coefficient is one by dissociation, and its absolute coefficient sum is at most $`(3/2)^{b'}`$. The mean over the frequency coset is therefore at most two. Averaging over shifts proves (5). [Dissociated shifts and the coset Riesz bound](how-many-dilations-make-the-power-cayley-graph-expand.md)

If $`\ln Y\gg n`$ then the half-width support is exponential by splitting the word into two halves and at most one extra bit. The dissociation-size inequality gives $`b\gg n`$. Thus $`L=c_0 b'-\ln4\gg n`$; taking all $`M=(p-1)/q`$ cosets in (3) proves the positive-growth implication stated above. In fact all marks with a fixed positive rate and $`q\ge p^\gamma`$ at the same prime may share the offsets, since there are at most $`p^2`$ masks. Unconditionally $`b\gg n/F(n)`$ at this width and order. Equations (3) and (4) give the stated dimension for each coset, and the same absolute gap across all characters when $`\ln((p-1)/q)\le L/8`$, in particular for primitive roots. [Dissociation rank and ordinary support](growth-between-consecutive-layers-of-prime-cycle-subset-sums.md) · [Every-prime half-width rank bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## A single cube with a gap at every frequency

Assume $`n\asymp\ln p`$ and $`q\ge p^\gamma`$ with fixed $`\gamma>0`$. Let $`s_*`$ be the least dimension of a cube of exponent offsets whose length-$`n`$ windows are pairwise disjoint modulo $`q`$ and whose uniform signed-jump graph has normalized gap at least $`1/64`$. Each cube vertex carries one entire window; the averaging is over every vertex and every position. For every sufficiently large prime and every such multiplier,
```math
 \log_2\!\left(\frac{\ln p}{\ln Y}\right)-O(1)\ \le\ s_*
 \ \le\ \log_2\!\left(\frac{\ln p}{b}\right)+O_\gamma(1)
 \ \le\ \log_2 F(n)+O_\gamma(1).                                      \qquad (6)
```
Here $`b`$ is the half-width dissociation rank from (5). The offsets can depend on $`x`$, and one cube works on every frequency coset at that mark. The upper bound in terms of support alone exceeds the lower bound by at most $`\log_2\ln(\mathrm e+n/\ln Y)+O_\gamma(1)`$. Indeed splitting the word gives $`Y\le2|S_{m_0}|^2`$, and the binomial bound $`|S_{m_0}|\le\sum_{i\le b}\binom{m_0}i`$ gives $`b\gg\ln Y/\ln(\mathrm e+n/\ln Y)`$. For the lower bound choose an absolute integer $`l`$ such that $`2(1-\cos(\pi/(2^l+1)))<1/64`$. The wider-digit converse gives $`Y^{l2^{s_*}}>p/2`$. [Finite converse for arbitrary dilations](how-many-dilations-make-the-power-cayley-graph-expand.md#a-finite-converse-using-wider-digits)

Put $`K=\lfloor\min(\ln q/(4\ln3),\sigma_\gamma\ln p/(2\ln(3/2)))\rfloor`$, $`b_0=\min(b,K)`$, and let $`M`$ be the largest power of two at most $`K/b_0`$. Thus $`K/2<b_0M\le K`$ and $`K\gg_\gamma\ln p`$. Choose $`b_0`$ dissociated sites $`D`$ from the first half. For a uniform $`t\in\mathbb Z/q`$ consider the $`M`$ windows starting at $`jt`$, $`0\le j<M`$. Any nonempty signed relation on the $`M`$ copies of $`D`$ gives a nonzero polynomial in $`r=x^t`$ of degree at most $`M-1`$: each coefficient is a signed sum in its own copy, and vanishes only for an empty choice there. The union bound on roots gives failure probability at most $`M3^{b_0M}/q=o(1)`$. Overlap of the full length-$`n`$ windows would put $`at`$ within cyclic distance $`n-1`$ of zero for some $`1\le a<M`$. Each congruence has at most $`a`$ solutions, so overlaps cost $`O(nM^2/q)=o(1)`$. Fix a surviving $`t`$. The offsets are the subset sums of $`t,2t,\ldots,(M/2)t`$, using no generators when $`M=1`$.

Let $`A`$ be the nonzero frequencies where the mean defect over these $`M`$ windows is at most $`1/32`$. Sliding the same set $`D`$ by the same $`0\le i\le n-m_0`$ inside each window gives a mean total defect at most $`b_0M/16`$. For any fixed slide the resulting $`b_0M`$ sites remain dissociated, as they are all multiplied by $`x^i`$. The chord and coset-average estimates proving (5) apply since $`(3/2)^{b_0 M}p^{-\sigma_\gamma}\le1`$. Consequently, for every $`h\ne0`$ and all sufficiently large $`p`$,
```math
 q^{-1}\#\{v:hx^v\in A\}\le 4e^{-c_0 b_0M}\le p^{-c_\gamma}
 \quad\text{for some fixed }c_\gamma>0.                               \qquad (7)
```

Choose an integer $`J\ge2`$ with $`c_\gamma(J-1)>2`$ and independent uniform outer offsets $`v_1,\ldots,v_J\in\mathbb Z/q`$. For any nonzero $`h`$, if at least half the $`2^J`$ outer vertices send $`h`$ into $`A`$, their zero-one vectors span a rational vector space of dimension at least $`J-1`$: the projection to some set of coordinate pivots is injective on any such space, giving at most $`2^d`$ binary vectors in dimension $`d`$. For each possible choice of $`J-1`$ linearly independent rows the tuple of subset sums is uniform on an image of index $`O_J(1)`$ in $`(\mathbb Z/q)^{J-1}`$. Indeed an invertible square minor has nonzero integer determinant $`\Delta`$ bounded in terms of $`J`$; the adjugate shows the image contains every tuple multiplied by $`\Delta`$. Equation (7) bounds the probability that the selected rows are all bad by $`O_J(p^{-c_\gamma(J-1)})`$. The choices of rows cost only a constant depending on $`J`$, so summing over all $`h\ne0`$ costs $`o(1)`$.

For two distinct outer vertices their offset difference has a coefficient $`1`$ or $`-1`$ on some uniform $`v_i`$. Intersections between the corresponding full inner windows therefore cost $`O(4^J M^2 n/q)=o(1)`$ in total. A surviving cube has $`M2^J`$ disjoint windows, a strict majority of outer vertices fast at every nonzero frequency, and gap at least $`1/64`$. Its dimension is $`\log_2M+J`$, which proves (6).

The bounds in (6) agree up to an additive constant whenever $`x`$ is the reduction of an algebraic unit $`\alpha`$ of degree $`d`$ and log Mahler measure $`0<H\le1`$ with $`d\ln(2n)\le\min(\ln p,nH)/8`$. This includes every fixed such unit for sufficiently large eligible primes. Indeed put $`m=\lfloor\min(n/2,(\ln p)/(3H))\rfloor`$. A nonzero signed value on the first $`m`$ sites has absolute integral norm at most $`m^d e^{mH}<p`$, so a native dissociated subset of size $`\gg mH\gg\min(nH,\ln p)`$ remains dissociated on reduction. The native embedding-box bound gives $`\ln Y\le\min(\ln p,nH+d\ln(C_0n))`$ with absolute $`C_0`$. Thus $`b\gg\ln Y`$ uniformly in this degree range. [Native rank at each width](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports) · [Degree-uniform support bound](triangular-binary-products-at-individual-salem-prime-reductions.md#the-fair-binary-entropy-at-every-width)

## One list of offsets works for every high-order multiplier

At each sufficiently large prime a single list of offsets works for every $`x`$ of order at least $`p^\gamma`$. Each mark may use a prefix of length at most $`\log_2((\ln p)/b(x))+O_\gamma(1)`$ whose entire cube has gap at least $`1/64`$. The longest required prefix therefore gives all these graphs gap at least $`1/64`$ simultaneously, using $`O_\gamma(F(n))`$ pairwise disjoint windows at each mark. Extending a cube averages its graph with a dilation, which preserves any lower bound valid at every nonzero frequency.

Take $`K=\lfloor\min(\gamma\ln p/(4\ln3),\sigma_\gamma\ln p/(2\ln(3/2)))\rfloor`$, now independent of $`x`$. For each mark use $`b_0=\min(b(x),K)`$ sites from its first half and let $`l_x=\lfloor\log_2(K/b_0)\rfloor`$. Draw independent exponents uniformly modulo $`p-1`$; offer the same exponents to every mark in order. At each mark maintain a dissociated list $`P`$ obtained from its accepted doublings, starting with its $`b_0`$ sites. Accept an exponent $`v`$ when the concatenation of $`P`$ and $`x^vP`$ is dissociated. Otherwise skip that trial at this mark. Until $`l_x`$ doublings have been accepted, the conditional probability of a rejection is at most
```math
               3^{2|P|}/q\le 3^K/q\le p^{-3\gamma/4}.                 \qquad (8)
```
In a nonempty relation $`A+x^v B=0`$ between the two copies the signed sum $`B`$ must be nonzero by dissociation, and each pair of signed choices determines at most one value of $`x^v`$. Uniform exponents sample its subgroup uniformly even after conditioning on the earlier trials. Choose a fixed $`J_0>4/\gamma`$. The probability that this mark fails to accept $`l_x`$ times in its first $`l_x+J_0`$ trials is at most $`\binom{l_x+J_0}{J_0}p^{-3\gamma J_0/4}`$, by specifying $`J_0`$ unsuccessful trials before stopping. Since $`l_x=O(\ln\ln p)`$, the probability of failure at any mark tends to zero.

The accepted coordinates at a mark give a cube of $`2^{l_x}`$ windows with more than $`K/2`$ jointly dissociated sites. Sliding its full pattern by the same amount in each window proves (7) for that cube. The complete prefix of $`l_x+J_0`$ trial offsets partitions into $`2^{J_0}`$ translates of the accepted cube, counting vertices with multiplicity. If its average defect is at most $`1/32`$, at least one translated cube has defect at most $`1/32`$. Translation preserves every multiplicative coset of frequencies, so the slow fraction for this entire prefix is at most $`2^{J_0}p^{-c_\gamma}`$ in each coset.

After fixing successful trials choose one common set of independent outer offsets, also uniform modulo $`p-1`$. Apply the half-cube rank and minor argument following (7) and sum over the fewer than $`p^2`$ pairs of mark and frequency. A fixed number of outer offsets with $`c_\gamma(J-1)>3`$ suffices. Put these outer offsets first in the final list, followed by the trial offsets in their original order. To impose disjointness as well, test all pairs of vertices of the longest candidate prefix in the original unconditioned sampling. Their offset difference is uniform modulo any given order $`q\mid p-1`$ because a coordinate occurs with sign $`1`$ or $`-1`$. Each order costs $`O_\gamma(n(\ln p)^2/q)`$ in failure probability. There are $`p^{o(1)}`$ divisors of $`p-1`$, so summing over all $`q\ge p^\gamma`$ still costs $`o(1)`$. This ensures distinct sites for every mark sharing each order. The three failure probabilities together tend to zero, proving the simultaneous assertion.

## Exceptional primes and Lehmer's conjecture

Fix $`0<\gamma<1/2`$ and $`n=\lceil\log_2 p\rceil+1`$. Lehmer's conjecture holds if and only if, for every $`\epsilon>0`$, there is a finite $`m=m(\epsilon,\gamma)`$ such that, apart from $`O_{\epsilon,\gamma}(X^\epsilon)`$ primes $`p\le X`$, every $`x`$ of order at least $`p^\gamma`$ has a coset with $`d_h\le m`$. The forward implication even supplies a single cube at each good prime simultaneously for all eligible marks and cosets. The dimension and implied constants are independent of $`X`$.

Indeed Breuillard and Varjú's Theorem 4(c) under Lehmer gives a fixed positive binary support exponent after just this exceptional-prime deletion. Its order threshold $`(\log_2 p)\log_2\log_2\log_2p`$ is eventually smaller than $`p^\gamma`$. Its eligible polynomial degrees $`d\le\log_2 p`$ are covered by the chosen width. Apply (3) and (5). [Breuillard and Varjú, *On the Lehmer conjecture and counting in finite fields*](https://doi.org/10.19086/da.8306)

If Lehmer fails, take nontorsion units $`\alpha_j`$ of log Mahler measure $`H_j\to0`$. For each fixed source, completely split primes form a positive fraction of every sufficiently large dyad. Remove primes dividing a norm of $`\alpha_j^l-1`$ for $`l\le(2X)^\gamma`$. The product of these nonzero norms has logarithmic absolute value $`O_{\alpha_j}(X^{2\gamma})`$, so a vanishing fraction of the split primes is removed. Native lattice-point counting in embedding boxes gives $`|S_n(\alpha_j)|\le O_{\alpha_j}(n^{\deg\alpha_j})e^{nH_j}`$ and bounds the reduced support from above as well. Choose successive dyads $`(X_j,2X_j]`$ sufficiently large for at least $`X_j^{1-1/j}`$ such primes to remain and for the prefactor to contribute $`o(\ln X_j)`$. Each prime then has a mark of order at least $`p^\gamma`$ and support $`p^{o(1)}`$ uniformly in its dyad. By (2) every fixed-dimensional cube occurs by translation in every coset, regardless of its offsets. This contradicts even a single proposed exceptional exponent $`\epsilon<1`$ with a fixed dimension bound. [Native counting and the split-prime argument](triangular-binary-products-at-individual-salem-prime-reductions.md#what-a-counterexample-would-look-like-in-prime-cycles)
