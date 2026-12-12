# What one predictable linear statistic forces at the original binary multiplier

For independent fair bits $`B_0,\ldots,B_{n-1}`$, write $`W(T)=\sum_{j\lt n}B_jT^j`$. At a prime $`p`$ and a nonzero multiplier $`x`$, observe only $`X=W(x)\in\mathbb F_p`$. Let $`Y_m(x)`$ be the number of distinct endpoints at length $`m`$ and $`E=-\ln\Pr(X=X')`$ for an independent copy. A decoder may be any function of the observed endpoint, chosen separately for each mark. Its success probability refers to the original uniform word.

Consider a quadratic time change and a Hasse derivative of the original polynomial. Either statistic can use the observed multiplier itself.
```math
 Z=\sum_{j=0}^{n-1}B_j y^{j^2},\qquad
 Z_a=W^{[a]}(y)=\sum_{j=a}^{n-1}\binom ja B_j y^{j-a},
                 \qquad y\in\mathbb F_p^\times .
```
Put $`\gamma=\max_f\Pr(f(X)=Z)`$ or use $`Z_a`$ in its place. For the quadratic clock assume $`\mathrm{ord}(y^2)\ge n`$. For the derivative assume $`0\le a<n<p`$. Then
```math
 \begin{aligned}
 \gamma^2&\le\frac{m-1}{n-m+1}+2^{-m}Y_m(x)
                           &&(1\le m\le n,\ \text{quadratic clock}),
 \\ \gamma^2&\le\frac{m-1}{n-a}+2^{-m}Y_m(x)
                           &&(1\le m\le a+1,\ \text{derivative}).
 \end{aligned}                                                         \tag{1}
```
Thus even a decoder that succeeds on a small fixed fraction of words can force a nearly full support on a *shorter* prefix. For example, in the first line, if $`m-1\le\gamma^2(n-m+1)/2`$, one must have $`Y_m(x)\ge(\gamma^2/2)2^m`$.

At the original width $`n=\lceil\log_2p\rceil`$, for $`E=o(n)`$ and $`m=\lceil16(E+1)\rceil`$ the first line gives
```math
       \gamma\ll \sqrt{(E+1)/n}+e^{-cE}.
                                                                          \tag{2}
```
The same bound holds for the middle derivative $`a=\lfloor n/2\rfloor`$ at *every* $`y\ne0`$. More generally the second line gives $`\gamma\ll\sqrt{(E+1)/(n-a)}+e^{-cE}`$ whenever $`a+1\ge m`$. In particular, at multipliers of order greater than $`\sqrt p`$, a fixed positive success probability for either the quadratic clock with $`y=x`$ or the middle derivative with $`y=x`$ implies $`E\gg_\gamma n`$. The known every-prime lower bound $`E\gg n(\ln\ln n/\ln n)^3`$ makes the exponentially small term in (2) negligible there. [Original-width dissociation bound](how-the-depth-of-a-scattering-channel-controls-the-exceptional-multiplier-count.md#applying-the-two-estimates)

## Comparing two words in the same observed fiber

Take a window of $`m`$ bits starting at position $`i`$. Freeze the complementary bits at an assignment for which the decoder still succeeds with probability at least $`\gamma`$ over the window bits. The frozen part contributes a known constant to each linear reading. The observed window contributes $`x^i S`$, where $`S=\sum_{j\lt m}b_jx^j`$ always has the same law. Do this separately for each $`i`$. The resulting decoders use one common source $`S`$, although their prescribed targets and their fixed complements may differ.

Suppose there are $`L`$ such predictions and any two distinct length-$`m`$ words agree in at most $`d_0`$ of the target readings. Draw $`S`$ according to its ordinary endpoint distribution. In that fiber draw $`b,b'`$ independently and uniformly. For prediction $`i`$, write $`v_i(S)`$ for its conditional success. Both words agree with the prediction with probability $`\mathbb E v_i(S)^2\ge\gamma^2`$. Moreover $`\Pr(b=b')=2^{-m}Y_m(x)`$ since a fiber of size $`t`$ has mass $`t/2^m`$ and conditional coincidence probability $`1/t`$. Counting the agreements gives
```math
       L\gamma^2\le d_0+(L-d_0)\,2^{-m}Y_m(x)
          \qquad (0\le d_0\le L).                                       \tag{3}
```
If the available degree bound exceeds $`L`$, use $`d_0=L`$.

For the quadratic clock, window $`i`$ specifies, after rescaling by $`y^{-i^2}`$, the evaluation at $`y^{2i}`$ of $`\sum_{j\lt m} b_j y^{j^2}T^j`$. Distinct binary words give different polynomials of degree below $`m`$. The evaluation points for $`0\le i\le n-m`$ are distinct. This gives the first line of (1). The same line applies to the rational reading $`\sum_j B_j/(1+y^j)`$ when $`\mathrm{ord}(y)>2n`$. Indeed the shifted readings evaluate $`\sum_{j\lt m}b_j/(1+y^j T)`$ at $`T=y^i`$. Distinct words have a nonzero difference with distinct simple poles and numerator of degree below $`m`$, and none of the evaluation points is a pole.

For $`Z_a`$ the window reading, after rescaling by $`y^{a-i}`$, equals $`\sum_{j\lt m}b_j y^j\binom{i+j}{a}`$. In $`\mathbb F_p[T]`$ its columns $`\binom{T+j}{a}`$ are independent for $`0\le j\lt m\le a+1`$. In the expansion $`\sum_{l=0}^j\binom jl\binom{T}{a-l}`$ the coefficient matrix is triangular with unit diagonal and the degrees $`a-l`$ are distinct. When $`m\le a`$, every column vanishes at the $`a-m+1`$ points $`T=0,\ldots,a-m`$. Divide by the product of their linear factors, taking the empty product when $`m=a+1`$. All the remaining polynomials have degree at most $`m-1`$, and no nonzero difference polynomial vanishes identically. The $`n-a`$ shifts from $`a-m+1`$ to $`n-m`$ are distinct and avoid every removed root. Formula (3) proves the second line.

For (2), let $`b`$ denote the largest number of dissociated positions in the $`m`$-bit prefix. The largest atom of the full word is at most $`2^{-b}`$, by fixing every other bit. Thus $`b\ln 2\le E`$. The usual binary shattering bound gives $`Y_m(x)\le\sum_{j\le b}\binom mj`$. In fact the lexicographically first word for each output cannot shatter a nondissociated set, since replacing its later of two equal subsums would contradict this choice. With $`m=\lceil16(E+1)\rceil`$, $`b/m\le1/(16\ln2)`$, so $`2^{-m}Y_m(x)\le e^{-c m}`$ by the fair binomial tail. Inserting this in (1) proves (2). [Binary shattering argument](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

## What can be predicted from several readings

One may give the decoder all four field values $`W(x),W(-x),W(x^{-1}),W(-x^{-1})`$ and the integer number of occupied sites. In (1) replace $`Y_m(x)`$ by at most $`(m+1)Y_m(x)^4`$. Indeed each shifted observation is an invertible rescaling and translation of its own prefix observation. Reversing the prefix preserves the support count for inversion, and complementing the odd bits gives the same count at the negative multiplier. The tuple therefore has at most the displayed number of prefix values, and the proof of (3) is unchanged. Taking $`m=\lceil 256(E+1)\rceil`$ gives (2) again, because $`4h_2(1/(256\ln2))<\ln2/2`$, where $`h_2`$ the binary entropy in nats. Knowing the number of occupied sites also permits the projective reading $`\sum_j B_j(1-y^j)/(1+y^j)`$ in place of the rational reading above, since their difference after multiplication of the latter by two is known.

Two positive-rate examples give different prediction probabilities. At $`x=2`$ every residue occurs at width $`n=\lceil\log_2p\rceil`$. Choosing one representing word per residue recovers the full word with probability $`p/2^n>1/2`$, and hence predicts any statistic at least this often. Now take a reducing root of $`T^2-T-1`$. Here $`E\ge\lceil n/2\rceil\ln2`$ at all large reducing primes. The norm of any nonzero native signed difference is $`O(n^2\varphi^n)<p`$, and at the real golden root the even powers are dissociated since $`\varphi^2>2`$. In every length-$`m`$ support one may forbid one three-bit pattern in each disjoint triple, because $`1+x=x^2`$. Thus $`2^{-m}Y_m(x)\le(7/8)^{\lfloor m/3\rfloor}`$. Taking $`m\asymp\ln n`$ with a sufficiently large constant in (1) gives success $`O(\sqrt{\ln n/n})`$ from the single observation $`W(x)`$ even for its own middle derivative. The same bound applies to the quadratic clock at orders greater than $`2n`$.

## The Hankel rank of a general linear statistic

Let $`\ell_0,\ldots,\ell_{n-1}`$ lie in any field. Suppose a decoder predicts $`\sum_j\ell_jB_j`$ from $`X`$ with probability $`\gamma>1/2`$. Put $`\rho_m=\max_s\Pr(S=s)`$ at width $`m`$, and write $`D(v\Vert 1/2)=v\ln(2v)+(1-v)\ln(2(1-v))`$ with the usual endpoint convention. At every width $`1\le m\le n`$,
```math
 r_m D(\gamma\Vert 1/2)\le H_{\mathrm{Sh}}(S)\le 2\ln(1/\rho_m)\le 2E,
 \qquad r_m=\mathrm{rank}\,(\ell_{i+j})_{0\le i\le n-m,\,0\le j\lt m}.     \tag{4}
```
Thus a single statistic whose shifted coefficient rows have rank proportional to $`n`$ certifies exponential growth at the original mark whenever its prediction advantage over one half is bounded away from zero. A single central bit has Hankel rank comparable to $`n`$ and any constant bit guess succeeds with probability one half. Exact prediction gives $`E\ge r_m\ln 2`$ because agreement of two prefix endpoints then forces agreement in all the independent row readings, whose largest joint atom is at most $`2^{-r_m}`$.

For the first inequality in (4), again use the separately frozen complements. Choose $`r_m`$ linearly independent rows and let $`K`$ count correct row predictions on the common $`m`$-bit word. Under its true joint law with $`S`$, $`\mathbb E K\ge r_m\gamma`$. Instead pair the word with an independent label having the same law as $`S`$. At a fixed label, simultaneous success on any $`j`$ selected rows has probability at most $`2^{-j}`$ by choosing $`j`$ pivot columns and fixing the other bits. Hence for $`t\ge0`$ expansion of the product gives $`\mathbb E_{\mathrm{ind}}e^{tK}\le((1+e^t)/2)^{r_m}`$. The relative entropy between the true joint law and the independent law equals $`H_{\mathrm{Sh}}(S)`$. Jensen under the true law gives $`H_{\mathrm{Sh}}(S)\ge t\mathbb E K-\ln\mathbb E_{\mathrm{ind}}e^{tK}`$. Optimizing $`t`$ proves the claim.

For the entropy upper bound, Li's largest-fiber coupling for real Bernoulli sums works for observations in any abelian group. Here are the details at the Shannon order. Let $`Y`$ be a uniform word in a largest fiber of the endpoint map on $`m`$ bits, independently of the ordinary uniform word $`b`$. Put $`D=b\oplus Y`$, the coordinatewise binary sum. Then $`D`$ is uniform and independent of $`Y`$, and $`I(S;D)\le I(b;D)=-\ln\rho_m`$. Given $`D`$, the value of $`S`$ is a constant plus twice the sum of the $`Y`$-digits on positions where $`D=0`$. Its entropy is at most that of this partial sum. The latter has the law of $`U`$ given $`U+V=\tau`$, where $`U,V`$ are the independent unconditioned sums on the two complementary masks and $`\tau`$ is the modal endpoint. By Cauchy–Schwarz the sum of the square roots of its atom probabilities is at most $`\rho_m^{-1/2}`$. Its Shannon entropy is therefore at most $`-\ln\rho_m`$, by Jensen. Adding this to $`I(S;D)`$ proves (4). The final inequality follows because the full endpoint collision probability is at most the prefix peak. [Li, Theorem 1.4 and Lemma 2.1](https://arxiv.org/html/2609.01529v2#S2)

The bounds concern prediction *from* the ordinary endpoint. In the reverse direction the endpoint itself can seldom be recovered from a binary linear sketch of substantial codimension. [Bound for decoding the endpoint from parity measurements](how-much-binary-endpoint-information-survives-parity-constraints.md#predicting-the-endpoint-from-binary-linear-measurements)

## The middle derivative at a specified point

At the original width and $`a\ge(n-1)/2`$, observation of $`W^{[a]}(1)`$ or $`W^{[a]}(-1)`$ distinguishes exactly the suffix $`B_a,\ldots,B_{n-1}`$. Indeed, for $`0\le j\lt n-a`$ put $`c_j=\binom{a+j}{a}`$. The sum of its predecessors is $`\binom{a+j}{a+1}=c_j j/(a+1)<c_j`$. Also $`\sum_{j\lt n-a}c_j=\binom{n}{a+1}\le2^{n-1}<p`$, using the sum of the binomial coefficients in a single parity class. These two inequalities keep every nonzero signed sum nonzero modulo $`p`$, also after alternating the signs. Put $`m=n-a`$. Blindly guessing a suffix gives the lower bound below. After freezing the first $`a`$ bits a decoder can guess at most one word from each suffix endpoint fiber, which gives the upper bound.
```math
    2^{-m}\le\max_f\Pr\big(f(X)=W^{[a]}(\pm1)\big)\le 2^{-m}Y_m(x).
                                                                         \tag{5}
```
For $`a=\lfloor n/2\rfloor`$ and $`E=o(n)`$, shattering gives $`\ln Y_m=o(n)`$. Thus the optimal guessing probability is $`\exp[-(\ln2)n/2+o(n)]`$ at every such mark. Even success $`e^{-o(n)}`$ for this one statistic forces $`E\gg n`$.

An exponential upper bound at the measured point itself also holds in a fixed algebraic family. Let $`P`$ be a fixed irreducible nontorsion monic unit polynomial that divides a nonzero signed word $`U`$. Let $`x`$ be any root of $`P`$ at a sufficiently large prime, put $`a=\lfloor n/2\rfloor`$ and take $`m=\lfloor\delta n\rfloor`$ for a small constant $`\delta>0`$ depending on $`P`$. A conjugate $`\beta`$ has $`|\beta|>1`$. The terms $`c_j\beta^j`$ for $`j\lt m`$ have successive absolute ratios greater than two if $`\delta<1/4`$. Their nonzero signed sums are therefore nonzero algebraic integers. Such a sum has absolute norm at most
```math
                 \bigg(\sum_{j\lt m}c_j\bigg)^{\deg P} M(P)^m .
```
This is less than $`p`$ for all large primes for small enough $`\delta`$, since $`\sum_{j\lt m}c_j=\binom{a+m}{m-1}`$ has logarithm $`O(\delta n\ln(2/\delta))`$. All these sums remain nonzero at $`x`$. Freezing the other sites shows that predicting $`W^{[a]}(x)`$ has probability at most $`2^{-m}Y_m(x)`$. A fixed signed relation $`U`$ of width $`g`$ lets one omit a binary pattern on every disjoint $`g`$-block. Keep one of two equal-endpoint patterns and replace the other. Hence $`2^{-m}Y_m(x)\le(1-2^{-g})^{\lfloor m/g\rfloor}`$, and the guessing probability is $`e^{-\Omega_{P,U}(n)}`$. This applies in particular to either golden root in the preceding example.

There is a direct bound for all three types of target whenever a signed return $`U`$ of width $`g`$ and support size $`w`$ is known at the actual mark. For the quadratic or rational reading let $`L=n-g+1`$, with their order assumptions as above. For the derivative assume $`a\ge g-1`$ and let $`L=n-a`$. By the difference-polynomial arguments in (1), the two binary orientations of $`U`$ give different target values at all but at most $`g-1`$ of these $`L`$ shifts. Greedily retain disjoint $`g`$-blocks from the good shifts. Their number $`b`$ is at least $`\max(0,L-g+1)/(2g-1)`$. On the support of each retained copy, group its two opposite binary patterns together and leave other patterns in singleton classes. Reveal all these class labels and all outside bits. The ordinary endpoint $`X`$ is then fixed. The number $`K`$ of two-pattern classes has the binomial law with mean $`b\,2^{1-w}`$. Given the labels, the target is a translate of $`K`$ independent fair bits with nonzero field weights. Its largest atom is at most $`C/\sqrt{K+1}+1/p`$. Apply Hölder to the absolute Fourier factors, each of which is a permutation of $`|\cos(\pi h/p)|`$, then sum the Gaussian bound for its $`K`$th power over centered residues. The binomial lower-tail bound gives
```math
              \gamma\ll (1+b\,2^{1-w})^{-1/2}+p^{-1}.                  \tag{6}
```
In particular the quadratic and rational readings at a fixed bounded-width relation have success $`O_U(n^{-1/2})`$. This estimate uses only the relation at the observed finite mark.

## The derivative at the measured multiplier on a common set of primes

Let $`\eta_*=(\ln3)/(2\ln2)`$. Outside $`O(X_0^{\eta_*}\ln X_0)`$ primes in each dyadic interval $`X_0<p\le2X_0`$, the following holds at **every** nonzero $`x`$ and every $`(n-1)/2\le a<n`$. Given the first $`a`$ bits, the two readings $`W(x), W^{[a]}(x)`$ together determine the remaining $`m=n-a`$ bits. Predicting the second reading from the first satisfies
```math
       2^{-m}\le\max_f\Pr\big(f(X)=W^{[a]}(x)\big)
                        \le 2^{-m}Y_m(x).                               \tag{7}
```
This gives one set of primes of relative density one on which, whenever $`E=o(n)`$, the middle derivative at the measured multiplier has optimal guessing probability $`\exp[-(\ln2)n/2+o(n)]`$ by the shattering estimate.

For each nonzero signed suffix difference $`u\in\{-1,0,1\}^m`$, set $`U(T)=\sum_{j\lt m}u_jT^j`$ and $`D(T)=\sum_{j\lt m}u_j c_jT^j`$, where $`c_j=\binom{a+j}{a}`$. If $`l`$ is its highest occupied position and $`|z|\ge1`$, then $`\sum_{j<l}|u_j c_j z^j|\le |z|^l\sum_{j<l}c_j<c_l|z|^l`$ since $`l\le a`$. Consequently $`D`$ has no root of modulus at least one. Strip the common initial power of $`T`$ from $`U,D`$, obtaining $`U_0,D_0`$. Up to sign $`U_0`$ is monic with unit constant term, so each of its nonconstant irreducible factors has some root of modulus at least one. Its resultant with $`D_0`$ is therefore nonzero. A one-site difference has $`U_0=\pm1`$ and can be discarded.

By the product over the roots of $`U_0`$, the resultant's absolute value is at most $`\binom n{a+1}^{\deg U_0}M(U_0)^{m-1}`$, since $`\sum_{j\lt m}c_j=\binom n{a+1}`$. Here $`M(U_0)\le\|U_0\|_1\le m`$. Its logarithm is $`O(n^2)`$, so it has $`O(n)`$ prime factors in the dyad. There are at most two original widths $`n=\lceil\log_2p\rceil`$ and $`O(3^{\lceil n/2\rceil})`$ possible signed lists summed over all $`a`$. Removing their resultant primes gives the stated exception count. At every remaining prime a simultaneous collision of the two suffix readings would give $`U_0(x)=D_0(x)=0`$. Freezing the prefix, each ordinary endpoint fiber therefore has pairwise distinct derivative values. At most one suffix in each fiber can be guessed correctly; blindly guessing a suffix gives the lower bound of (7).

At sufficiently slow high-order marks, the derivative reading **alone** determines the suffix. Fix $`\eta>\eta_*`$, for example $`\eta=0.80`$. There exists $`h_0=h_0(\eta)>0`$ such that this stronger assertion holds for every upper order $`a`$ and every $`x`$ of order greater than $`\sqrt p`$ with $`E\le h_0n`$, outside $`O_\eta(X_0^\eta)`$ primes in each dyad. The observed-atom inverse supplies the monic irreducible polynomial $`P`$ of a nontorsion unit with $`P(x)=0\bmod p`$, degree $`d\ll h_0 n/\ln(2+1/h_0)`$ and log Mahler measure $`H\ll h_0`$. The catalogue with these caps has size at most $`\exp[O(1+h_0^2n/\ln(2+1/h_0))]`$, uniformly for sufficiently small fixed $`h_0`$. The degree-by-degree polynomial count is $`\exp[O(dh_0+\sqrt d)]`$, and the lower bound $`H\gg d^{-1/2}`$ for nontorsion units absorbs $`\sqrt d`$ and the sum over contributing degrees. [Observed-atom caps and their uniform catalogue](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#one-native-factor-controls-all-its-residue-roots)

Each such $`P`$ has a root of modulus at least one. By irreducibility $`\mathop{\mathrm{Res}}(P,D)`$ is nonzero and its absolute value is at most $`\binom{n}{a+1}^{d}e^{(m-1)H}`$. Removing its prime factors for every catalogue polynomial and signed list costs at most $`O(n)3^{\lceil n/2\rceil}\exp[O(1+h_0^2n/\ln(2+1/h_0))]`$ primes per dyad. Choosing $`h_0`$ small enough yields the claimed bound. A collision of derivative readings would make the corresponding $`D`$ vanish at $`x`$, despite this resultant being prime to $`p`$.
