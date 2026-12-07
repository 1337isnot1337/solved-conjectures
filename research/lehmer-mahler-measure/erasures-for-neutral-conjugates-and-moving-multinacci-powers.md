# Erasures for neutral conjugates and moving multinacci powers

Prescribe independent fair signs $`\sigma_0,\ldots,\sigma_{n-1}`$ on the powers of an algebraic unit $`\alpha`$. Let $`R`$ be the minimum number of sites to erase so that the remaining signed sum is zero. We give a lower bound from all conjugates of modulus one, without assuming that their arguments are separated. For the real multinacci units we obtain an asymptotic formula for the number of sites that can be retained. Both estimates pass to finite prime cycles at the original width under explicit norm bounds. [Erasure and binary endpoint fibers](how-many-prescribed-signs-can-belong-to-one-zero-sum.md)

## Selecting neutral conjugates at the actual width

Write $`d=[\mathbb Q(\alpha):\mathbb Q]`$, $`H=\ln M(\alpha)`$, and let $`u`$ count the conjugates on the unit circle. If $`n\le d`$ then $`R=n`$ for every signing, by the degree of the minimal polynomial. Suppose $`n\ge d`$ and $`u>0`$. With absolute constants there are $`r`$ neutral conjugates whose arguments divided by $`2\pi`$ are pairwise separated on the circle by at least $`10/n`$, where

```math
 r\gg \frac{u^2}{u+d(\ln(2d)+H)/\ln(2n/d)}.                            \tag{1}
```

Divide the circle into $`100n`$ equal arcs and denote their occupancies among the neutral conjugates by $`s_j`$. In the Vandermonde determinant on all $`d`$ conjugates, take the rows from each arc in any order. Replace them by the divided differences at the first one, the first two, and so on. Recovering the original determinant multiplies by all differences of pairs in the arc. Each such difference has modulus at most $`2\pi/(100n)`$. The divided difference of order $`l`$ of the monomial $`T^k`$ on $`l+1`$ unit nodes is zero for $`k<l`$ and otherwise is the sum of their monomials of degree $`k-l`$, with repetitions allowed. Its modulus is at most $`\binom{k}{l}`$. This identity follows by taking the divided difference of $`(1-Tz)^{-1}`$ and comparing powers of $`z`$. Hence its row has Euclidean norm at most $`\sqrt d\,d^l`$. Each untreated row at $`z`$ has norm at most $`\sqrt d\max(1,|z|)^{d-1}`$. The squared absolute determinant is the absolute value of a nonzero integral discriminant. Hadamard's inequality gives

```math
  1\le d^{d/2}e^{(d-1)H}
             \left(\frac{d}{2n}\right)^{\sum_j\binom{s_j}{2}}.           \tag{2}
```

By Cauchy–Schwarz at least $`u^2/\sum_j s_j^2`$ arcs are occupied. Select one point per occupied arc and greedily discard points within $`10/n`$ of each selected point. At most an absolute number of arcs are discarded per choice. This proves (1).

## A lower bound for the number erased

For any such separated sublist the following estimate holds with an absolute implied constant:

```math
       \mathbb E R\gg\max\left\{d,\sqrt n,
                    \sqrt{\frac{nr}{\ln(2+n/r)}}\right\}.                \tag{3}
```

To see the degree term, the real span of the words $`c\in\mathbb R^n`$ coming from rational polynomial multiples of the minimal polynomial has codimension $`d`$ at width $`n`$. Let $`P`$ project orthogonally onto its complement. For any successful erasure set $`J`$, put $`z_i=\sigma_i`$ there and zero elsewhere. Then $`P\sigma=Pz`$, so $`R\ge\|P\sigma\|^2`$ when $`J`$ is minimal, and $`\mathbb E\|P\sigma\|^2=d`$.

For the remaining terms let $`P`$ be the Hermitian orthogonal projection onto the span of the columns of the matrix $`A_{ij}=\overline{\alpha_j}^{\,i}`$, using the selected neutral conjugates $`\alpha_j`$. Again $`P\sigma=Pz`$. Each diagonal entry $`P_{ii}`$ is at most $`C r/n`$ for an absolute constant. Indeed $`A^* A`$ has smallest eigenvalue at least $`c n`$. Weight its rows in the Gram matrix by the law of $`X-X'+L-1`$, where $`X,X'`$ are independent uniform on $`\{0,\ldots,L-1\}`$ and $`L=\lfloor(n+1)/2\rfloor`$. The weights sum to one and are at most $`1/L`$. An off-diagonal entry at angular difference $`t`$ in turns has modulus at most $`(2L\|t\|_{\mathbb R/\mathbb Z})^{-2}`$. The spacing and the sum of the inverse squares bound the off-diagonal absolute row sums by less than $`1/2`$. The weighted Gram has diagonal one. Thus $`P=A(A^*A)^{-1}A^*`$ gives the diagonal estimate.

The triangle inequality gives $`R\max_i\sqrt{P_{ii}}\ge\|P\sigma\|`$. The random variable $`V=\|P\sigma\|^2`$ has mean $`r`$ and variance at most $`2r`$ by expanding the independent signs and using $`\sum_{ij}|P_{ij}|^2=r`$. Consequently $`\Pr(V\ge r/2)`$ has an absolute positive lower bound by the second-moment inequality. This yields the square-root term. For the last term use the stronger identity $`V=\mathop{\mathrm{Re}}\langle P\sigma,z\rangle`$. With any $`a>0`$ it implies

```math
 V\le aR+\sum_i (|(P\sigma)_i|-a)_+.                                    \tag{4}
```

Each coordinate has real and imaginary parts with subgaussian tails of variance parameter at most $`P_{ii}`$, by the independent sign moment bound. At $`a=C_1\sqrt{(r/n)\ln(2+n/r)}`$, the expectation of the excess sum is at most $`C\sqrt{nr}\exp(-c a^2n/r)\le r/4`$ for a sufficiently large absolute $`C_1`$. This proves (3). More precisely, for fixed $`B>0`$ increase $`C_1`$ so that the expected excess is at most $`r(2+n/r)^{-B}/4`$. Markov's inequality and $`\Pr(V<r/2)\le8/r`$ give the last lower bound in (3), with a constant depending on $`B`$, except with probability $`8/r+(2+n/r)^{-B}`$.

For $`H`$ bounded and $`u\ge c_0d`$ this gives, uniformly in all the roots and all widths $`n\ge d`$,

```math
     \mathbb E R\gg_{c_0,H}\max\left\{d,\sqrt n,
                                 \sqrt{\frac{nd}{\ln(2n)}}\right\}.       \tag{5}
```

When $`n/d\le\ln(2n)`$ the degree term absorbs the last term. Otherwise (1) gives $`r\gg d\min(1,\ln(2n/d)/\ln(2d))`$ and $`\ln(2+n/r)\ll\ln(2+n/d)`$, proving (5). When $`n\ge d^{1+\epsilon}`$ formula (1) gives $`r\gg_{\epsilon,c_0,H}d`$, so (3) has the stronger denominator $`\ln(2+n/d)`$. In particular (5) covers every growing-degree Salem family with bounded measure. Its right-hand side, up to a fixed constant, also holds with probability tending to one as $`d\to\infty`$. The degree projection has variance at most $`2d`$, and the neutral projection has $`r\to\infty`$. If $`n/d\le\ln(2n)`$ use the degree bound for the last term. Otherwise $`n/r\ge n/d>\ln(2n)`$, so (4) gives it with probability tending to one.

For a marked reduction $`\alpha\mapsto x\in\mathbb F_p`$ all these estimates apply to the actual modular erasures whenever $`n^d e^{(n-1)H}<p`$. Every ternary return polynomial of degree less than $`n`$ has norm at most this bound, by multiplying the maximum norm in each conjugate. A nonzero norm of a modular return would be divisible by $`p`$. Thus the native and modular masks coincide for every signing. At $`n=\lceil\log_2p\rceil`$, for instance, any fixed margin below $`\ln2`$ for $`H+(d/n)\ln n`$ suffices for large $`n`$.

## Every unit on a shorter effective window

For any algebraic unit, including one with no conjugate exactly on the unit circle, define

```math
 m=\min\!\left(n,\max\!\left\{d,\left\lfloor\frac{d}{1000H}\right\rfloor
                         \right\}\right).
 \qquad
 \mathbb E R\gg\max\!\left\{d,\sqrt{\frac{dm}{\ln(2m)}}\right\}
                    \quad(n\ge d).                                      \tag{5a}
```

Use $`m=n`$ when $`H=0`$. The erased sites in (5a) belong to the full word of length $`n`$. If $`m=d`$ the degree bound suffices. When $`H=0`$ all conjugates are neutral and (5) applies. In every other case with $`m>d`$, the unit identity $`\sum_j|\ln|\alpha_j||=2H`$ places at least $`d/2`$ conjugates in the annulus $`|\ln|z||\le4H/d\le0.004/m`$. Two such roots in the same one of $`100m`$ angular bins have Euclidean distance at most $`1/(2m)`$. Their divided-difference row of order $`l`$ now costs at most $`\sqrt d\,d^l e^{0.004d/m}`$. The additional log cost over all rows is at most $`0.004d^2/m\le d`$. Using the same determinant and selection argument as in (2), we obtain $`r\gg d\min(1,\ln(2m/d)/\ln(2d))`$ annular roots whose arguments are $`10/m`$-separated.

Let $`Q`$ project onto the evaluation columns of these roots at the original $`n`$ sites. Fix any site and any length-$`m`$ interval containing it, including intervals at either end. Multiplying each column by the inverse of its initial value resets its powers on this interval to start at zero, without changing the full column space. The triangular weights used above are the law of the sum of two independent uniform integers in $`[0,L-1]`$, now with $`L=\lfloor(m+1)/2\rfloor`$. For a pair of normalized columns the weighted Gram entry equals $`[(1-z^L)/(L(1-z))]^2`$ with $`z`$ their conjugate product, using the continuous value at $`z=1`$. Diagonal entries are at least $`e^{-0.008}`$. Off the diagonal, $`|\ln|z||\le0.008/m`$ gives $`|1-z^L|\le2.01`$, and $`|1-z|^2\ge16|z|\,\|t\|_{\mathbb R/\mathbb Z}^2`$ for the angular difference $`t`$ in turns. As before the separated off-diagonal absolute row sums are less than $`1/2`$. On this interval the unweighted squared norm of any linear combination is therefore at least $`c m`$ times the squared norm of its normalized coefficient vector. Its squared value at the specified site is at most $`2r`$ times that same norm. The full squared norm dominates the interval norm. Taking the supremum of the ratio of squared site value to full squared norm gives $`Q_{ii}\ll r/m`$ at every site.

Put $`\ell=\max_i Q_{ii}`$. Applying (4) to this complex projection, integrate the coordinate tails separately before summing. Since $`\sum_i Q_{ii}=r`$, the expected excess at threshold $`a`$ is at most $`(8r/a)\exp(-a^2/(4\ell))`$. Thus $`a=C\sqrt{\ell\ln(2/\ell)}`$ gives $`\mathbb E R\gg\sqrt{mr/\ln(2+m/r)}`$. If $`m/d\le\ln(2m)`$ use the degree term in (5a). Otherwise $`\ln(2+m/r)\ll\ln(2+m/d)`$ and the lower bound on $`r`$ gives (5a). In particular, at $`n\ge d/(1000H)`$ along a sequence with $`H\to0`$ and $`H\ln(2d/H)\to0`$, the lower bound exceeds the degree by a factor of order at least $`[H\ln(2d/H)]^{-1/2}`$. The same conclusions hold at every marked reduction satisfying the full signed norm bound above.

## An exact asymptotic for multinacci powers

Let $`\beta_d\in(1,2)`$ be the root of $`T^d-\sum_{i=0}^{d-1}T^i`$, $`d\ge2`$. Put $`K=n-R`$ and $`\lambda=(n-d)_+2^{-d}`$. Uniformly in $`n>d`$, as $`d\to\infty`$,

```math
 \mathbb E K=(d+1)\lambda\big(1+O(2^{-d})\big).
 \qquad
 \frac{K}{(d+1)\lambda}\ \longrightarrow\ 1
 \quad\text{in probability if }\lambda\longrightarrow\infty.             \tag{6}
```

Read the powers in descending order. The strict excursions of the signed-digit walk $`z\mapsto\beta_d z+c`$, $`c\in\{-1,0,1\}`$, from zero back to zero have the following complete description. Apart from a zero digit at zero, each begins with $`a=\pm1`$. There are $`j\ge1`$ subsequent blocks of length $`d`$, each starting with $`d-1`$ copies of $`-a`$. The block ends with an erased digit except in the last block, which ends with $`-a`$. This follows since a state that can still return has modulus strictly less than $`1/(\beta_d-1)`$. From $`a`$ the first $`d-1`$ opposite digits are forced. The last state is $`a/\beta_d`$, from which digit zero restarts at $`a`$ and digit $`-a`$ reaches zero. [Strict excursion proof and the all-prime norm threshold](exact-first-meeting-times-at-moving-multinacci-roots.md#the-strict-excursions-over-the-reals)

A short excursion ($`j=1`$) fits the prescribed signs exactly at a consecutive pattern $`a(-a)^d`$. Let $`N`$ count its starting positions. Its expectation is $`\lambda`$. Different starts less than $`d`$ apart are incompatible. Starts exactly $`d`$ apart have joint probability $`2^{-2d}`$, since the common bit determines the orientation of the second pattern. More widely separated patterns are independent. Thus $`\mathrm{Var}(N)\le\lambda`$. A collection of short patterns with disjoint sites gives a legitimate zero mask by concatenating their excursions and erasing the other sites. Dropping at most one pattern per touching pair gives expected retained length at least $`(d+1)[\lambda-(n-2d)_+2^{-2d}]`$.

Conversely, every retained zero mask is a concatenation of strict excursions and erased digits. A particular interval of span $`1+jd`$ supports the $`j`$-block excursion with probability $`2^{-1-j(d-1)}`$, allowing both signs $`a`$. It retains $`2+j(d-1)`$ sites. Consequently the expected total contribution of all compatible $`j\ge2`$ intervals is at most

```math
  \sum_{j\ge2}(n-jd)_+\,[2+j(d-1)]\,2^{-1-j(d-1)}
                     \ll (d+1)\lambda\,2^{-d}.                            \tag{7}
```

These two bounds prove the expectation in (6) and also $`\mathbb E|K-(d+1)N|\ll(d+1)\lambda\,2^{-d}`$. Chebyshev's and Markov's inequalities give the concentration in (6). In particular, a uniformly random signing must erase a fraction $`1-(1+o(1))(d+1)2^{-d}`$ when $`d\to\infty`$ and $`\lambda\to\infty`$.

Every compatible long excursion contains the short pattern in the original signs. Consider the first block whose last prescribed sign is $`-a`$. Each earlier block's last sign was $`a`$, and the first block itself was preceded by $`a`$. Hence $`K=0`$ exactly when every run of identical signs after the first has length at most $`d-1`$. For $`n\ge1`$ the number of signings with $`K=0`$ is exactly $`2\sum_{s=0}^{n-1}c_s`$, where $`c_0=1`$, $`c_s=0`$ for $`s<0`$ and $`c_s=\sum_{i=1}^{d-1}c_{s-i}`$ for $`s>0`$. Choose the first sign and first run length, then compose the remaining length from the allowed run lengths. For $`d=2`$ this gives $`2n`$ signings. For each fixed $`d\ge3`$ the logarithmic rate of this count is $`\ln\beta_{d-1}`$, by the recurrence or its generating function $`(1-\sum_{i=1}^{d-1}z^i)^{-1}`$. The same fixed-degree singleton count has a generating function in the classical representation-multiplicity calculation. [Grabner, Kirschenhofer and Tichy, equation (2.6)](https://www.math.tugraz.at/~grabner/Publications/Erdos-Measure.pdf#page=5)

There is also a transition at $`\lambda`$ of order one. For every integer $`l\ge1`$,

```math
    \mathbb E\binom{N}{l}
     =2^{-dl}\binom{n-d-(l-1)(d-1)}{l},                                 \tag{8}
```

where there are zero choices if the upper argument is less than $`l`$. Indeed count the sets of starts separated by at least $`d`$. Reading from left to right, even for touching patterns, the next event has probability $`2^{-d}`$ conditional on the earlier events. Thus if $`d\to\infty`$ and $`\lambda\to\tau\in(0,\infty)`$, the factorial moments give $`N\Rightarrow\mathrm{Pois}(\tau)`$ and (7) gives $`K/(d+1)\Rightarrow\mathrm{Pois}(\tau)`$. For $`\lambda\to0`$, $`\Pr(K>0)=\Pr(N>0)\le\lambda`$.

Let $`W_n`$ be the endpoint of the fair binary word corresponding to the signing and $`F`$ its fiber. Write $`H(W_n)`$ for the Shannon entropy in natural logarithms. All expectations refer to the original uniform word. Flipping the sites of any compatible zero mask gives precisely the words in $`F`$. A disjoint collection of short patterns may be flipped in every combination. Conversely each word of $`F`$ specifies a collection of compatible strict excursions. Writing $`T`$ for the number of touching short pairs and $`L`$ for the number of compatible long intervals, this gives $`N-T\le\log_2|F|\le N+L`$. Both $`\mathbb ET`$ and $`\mathbb EL`$ are $`O(\lambda 2^{-d})`$ by the interval counts above. Thus, uniformly for the growing degrees and finite widths of (6),

```math
                 n\ln2-H(W_n)
           =\mathbb E\ln|F|=(\ln2)\lambda\big(1+O(2^{-d})\big).          \tag{9}
```

At $`\lambda\to\tau\in(0,\infty)`$, with probability tending to one there are neither touching short pairs nor long excursions. The entire fiber is then obtained by independently flipping the $`N`$ disjoint short patterns. In particular the fraction of distinct endpoints among the $`2^n`$ words converges to $`e^{-\tau/2}`$, since that fraction equals $`\mathbb E|F|^{-1}`$ and $`\mathbb E\,2^{-\mathrm{Pois}(\tau)}=e^{-\tau/2}`$. For fixed-degree limiting multinacci entropy a classical formula uses generating functions for representation multiplicities. [Grabner, Kirschenhofer and Tichy, Theorem 1](https://www.math.tugraz.at/~grabner/Publications/Erdos-Measure.pdf#page=3)

The sharper native norm bound $`\beta_d^n(6d)^{d-1}<p`$ from the cited excursion proof transfers every mask to each marked root $`x`$ and back. The estimates hold also at $`-x,x^{-1},-x^{-1}`$ under the fair signing law, by alternating signs or reversing sites. At $`n=\lceil\log_2p\rceil`$ it suffices that $`n2^{-d-1}>(d-1)\ln(6d)+\ln2`$. In particular growing degrees in this all-prime range satisfy the concentrated regime (6). The Poisson statement applies natively and at reductions satisfying the norm condition at the stated width.

## Signed masks that survive reduction in a dyad

At the original width one can test a prescribed catalogue $`\mathcal P_X`$ of monic irreducible integer polynomials simultaneously at every one of their marked roots. Let $`X<p\le2X`$, $`N=\lceil\log_2(2X)\rceil`$, $`n=\lceil\log_2p\rceil`$, and set

```math
 B_X=2+\sum_{P\in\mathcal P_X}
              \big(\deg(P)\ln(2N)+N\ln M(P)\big),
 \qquad
 s_n=\sqrt{\frac n2\,\big(\ln B_X+4\ln\ln X\big)}.                       \tag{10}
```

Outside $`O(X/(\ln X)^4)`$ primes, with probability at least $`1-1/\ln X`$ over one signing, every modular zero mask at any of these marks whose cardinality is outside $`[n/2-s_n,n/2+s_n]`$ is a native zero mask for the corresponding $`P`$. Consequently, simultaneously for all these marks, their minimum erasures either equal the native minima or lie in that interval. Also, writing $`c_n`$ for the collision probability of independent fair binary words, at the retained primes one has simultaneously

```math
 0\le c_n(x)-c_n(\alpha)\le B_X(\ln X)^3/X
          \qquad(P(x)=0\bmod p,\ P(\alpha)=0).                          \tag{11}
```

To prove the estimates, fix one of the two possible widths $`N-1,N`$. Fix a mask and its signs, and write $`G`$ for the resulting signed polynomial. If $`P\nmid G`$, the integer norm of $`G(\alpha)`$ is nonzero with log absolute value at most $`\deg(P)\ln(2N)+N\ln M(P)`$. Multiplication by $`G`$ on $`\mathbb Z[T]/(P)`$ has this determinant. Its nullity modulo $`p`$ is at least the number of distinct common roots modulo $`p`$, even at a ramified prime, by divisibility by their distinct linear factors. The Smith normal form therefore charges one factor $`p`$ per marked root. If $`P\mid G`$, every reduction preserves the zero mask. These statements include the empty mask, which is already native.

Average the norm charge over the signs and sum over the catalogue and the two widths. The number of candidate masks outside the interval is at most $`2^{n+1}\exp(-2s_n^2/n)`$ by the fair binomial tail, and $`2^n\le4X`$. The sum over the primes of the probabilities of even one spurious mask anywhere in the catalogue is $`O(X/(\ln X)^5)`$. Markov's inequality gives the asserted exceptional-prime count. For (11), average the very same charge over all masks uniformly instead. Independent fair binary words differ on a uniform mask, with independent fair difference signs there, so the excess of the modular collision law is exactly the probability of a spurious mask in this sampling. The summed excess over primes and marked labels is $`O(B_X/\ln X)`$, giving (11) by a second application of Markov's inequality.

For example take the multinacci polynomials with $`d_0(X)\le d\le D(X)`$, where $`d_0\to\infty`$ and $`\ln(2D)=o(\ln X)`$. Here $`B_X\ll 2+D^2\ln(2N)+DN`$ and $`s_n/n\ll\sqrt{(\ln(2D)+\ln\ln X)/\ln X}=o(1)`$. Put $`e_0=(d_0 2^{-d_0})^{1/2}`$. By (6), $`\sum_{d\ge d_0}\mathbb E K_d/n\ll e_0^2`$, including $`K_d=0`$ for $`d\ge n`$. At each retained prime, simultaneously for all these degrees and roots, with probability $`1-O(e_0+1/\ln X)`$ the modular erased fraction lies either within $`O(e_0)`$ of one or within $`s_n/n`$ of one half. The same conclusion includes negatives and reciprocals by enlarging the catalogue and using the four sign transformations above.

At every retained prime all these marks have $`|S_n(x)|=p^{1-o(1)}`$. Indeed any single native fiber is specified, relative to its reference word, by at most $`\lfloor n/(d+1)\rfloor`$ disjoint strict excursion intervals. Choosing their ordered endpoint sites determines all their digits, including the orientation at each start. Its size is therefore at most $`\sum_{j\le n/(d+1)}\binom n{2j}\le\exp(O(n\ln(2d)/d))`$, with the sum starting at zero. The native collision is at most its peak probability, bounded by $`2^{-n}\exp(O(n\ln(2d)/d))`$. Now (11) gives $`c_n(x)\le p^{-1+o(1)}`$, and Cauchy–Schwarz gives the support bound.
