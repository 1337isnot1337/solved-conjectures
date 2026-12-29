# Which block entropy profiles can the binary affine cycle realize?

Let $`B_i`$ be independent fair bits, $`S_j(x)`$ the set of binary sums on $`1,x,\ldots,x^{j-1}`$, and $`\mu_j`$ their law modulo a prime $`p`$. Write $`h_j=H(\mu_j)`$ for Shannon entropy in nats, $`h_0=0`$, and $`C_j=\sum_z\mu_j(z)^2`$ for collision probability. Shannon entropy at all cyclic cuts is determined by the entropies of single blocks. The prime field imposes a further quantitative constraint on the collision probabilities of consecutive blocks.

## All cyclic cuts at once

Suppose $`x\ne0`$ and $`x^n\ne1`$. Each $`n`$-bit word determines one closed path for the arrows $`z\mapsto xz+B_i`$. Write $`Z_t`$ for its state at time $`t`$ modulo $`n`$. Given a nonempty set $`T`$ of cut times, list its cyclic gap lengths $`g_1,\ldots,g_k`$, including the wraparound gap. Then

```math
                         H((Z_t)_{t\in T})=\sum_{j=1}^k h_{g_j}.            \tag{1}
```

Successive cut states $`z,z'`$ determine the endpoint from zero on that arc as $`z'-x^{g_j}z`$. These arc endpoints are independent. Conversely they determine all the cut states since closing the cycle requires just one division by $`1-x^n`$. This bijection proves (1) for all Rényi entropies as well, including log support and min-entropy. The one-cut case gives the closed-start distribution. [Closed binary walks](closed-binary-walks-and-the-spectral-radius-on-small-sets.md)

The sequence $`h_j`$ is nondecreasing and concave. Adding a bit gains its mutual information with the endpoint, and independent convolution decreases that information. **Every** nondecreasing concave sequence with $`h_0=0`$ gives an entropic set function on the left of (1), with the empty set assigned zero. Indeed, there are $`a_j\ge0`$ with $`h_g=\sum_{j=1}^n a_j\min(g,j)`$. Take successive decreases of the increments and take $`a_n=h_n-h_{n-1}`$. Give each cyclic interval of length $`j`$ (one for each start, including at $`j=n`$) a private independent variable of entropy $`a_j`$. At time $`t`$ observe all variables on intervals containing $`t`$. Exactly $`\sum_\ell\min(g_\ell,j)`$ intervals of length $`j`$ meet the cuts, by counting their starts in each gap. Independence gives (1). In particular $`h_j=\min(j,L)\ln2`$ is realized by observing sliding $`L`$-bit windows on a circle of independent fair bits. Thus universal information inequalities on these cut observations, even at all refinements simultaneously, impose no additional condition on the class of nondecreasing concave profiles. Realization by the specified affine arrows is a further requirement.

## Heat gained from one measured prime-field block

With absolute constants $`c,C>0`$, every $`x\in\mathbb F_p^\times`$, every $`m\ge1`$ and every integer $`r\ge2`$ satisfy, for $`K=p C_m`$,

```math
 \max\left\{pC_{rm}-1,\ \max_z|p\mu_{rm}(z)-1|\right\}
     \le \frac{C(K-1)}{\sqrt r}\exp\!\left(-\frac{cr}{K^2}\right).        \tag{2}
```

In particular $`O(K^2\ln(2/\epsilon))`$ consecutive blocks suffice for relative pointwise error $`\epsilon\in(0,1)`$. Before saturation, (2) gives min-entropy at least $`-\ln C_m+\frac12\ln r-O(1)`$ whenever $`\sqrt r\le K`$. Thus one free block forces a further gain even if later blocks overlap in many endpoints.

Let $`\phi(h)=\mathbb E\,e^{2\pi i hX_m/p}`$ for a block endpoint $`X_m`$. The function $`D(h)=(1-|\phi(h)|^2)^{1/2}`$ is subadditive. It is $`2^{-1/2}`$ times the $`L^2`$ distance of $`e^{2\pi i h(X_m-X'_m)/p}`$ from one, with $`X'_m`$ independent. Write $`B(s)=\{h:D(h)\le s\}`$. Parseval gives $`\sum_{h\ne0}|\phi(h)|^2=K-1`$. Also $`C_m\le1/2`$ by the first fair bit and independent convolution, so $`|B(1/2)|\le1+4(K-1)/3<p`$. For $`0<s\le1/4`$, taking $`j=\lfloor1/(2s)\rfloor`$ gives $`jB(s)\subseteq B(1/2)`$. Cauchy–Davenport implies $`j(|B(s)|-1)+1\le|B(1/2)|`$. Consequently

```math
 |B(s)|-1\le C(K-1)s\quad(0\lt s\le1/4),\qquad
 \min_{h\ne0}D(h)\ge c/K.                                               \tag{3}
```

For $`K=1`$ the distribution is already uniform. Otherwise (3) gives $`\sum_{0<D(h)\le1/4}\exp(-rD(h)^2/4)\ll(K-1)/\sqrt r`$ by summation by parts, integrating $`rs^2e^{-rs^2/4}`$ and including the endpoint term. Since $`|\phi|^r\le e^{-rD^2/2}`$, the remaining half of the exponent contributes $`e^{-cr/K^2}`$. On $`D>1/4`$ use $`|\phi|^r\le|\phi|^2(15/16)^{(r-2)/2}`$. Thus the same right-hand side as (2) bounds $`\sum_{h\ne0}|\phi(h)|^r`$. The transform of the full walk is $`\prod_{j=0}^{r-1}\phi(hx^{jm})`$. Hölder over the nonzero frequencies bounds its absolute sum by the last power sum, since each dilation permutes the frequencies. Fourier inversion bounds relative pointwise error. Parseval gives the collision bound using the squared absolute transform.

If the $`r`$ block multipliers $`x^{jm}`$ are distinct, the stronger estimate is

```math
 \max\left\{pC_{rm}-1,\ \max_z|p\mu_{rm}(z)-1|\right\}
 \le\frac{C(K-1)}{\sqrt r}
       \exp\!\left[-c\min\!\left(r,\frac{r^3}{K^2}\right)\right].        \tag{3a}
```

For a nonzero $`h`$ the $`r`$ frequencies $`hx^{jm}`$ are distinct. By (3) the $`i`$-th smallest of their $`D`$-values is at least $`c\min(1,i/K)`$. Summing its square over $`\lceil r/2\rceil\le i\le r`$ bounds their total squared distance below by $`c\min(r,r^3/K^2)`$. Use this lower bound on half the absolute Fourier product. For the other half, Hölder gives the power sum at exponent $`r/2`$, at most $`C(K-1)/\sqrt r`$ for $`r\ge4`$ by the preceding proof. Enlarging the absolute constant handles $`r=2,3`$ via (2). Thus relative pointwise error $`\epsilon`$ follows by taking

```math
 r=\left\lceil C\left(K^{2/3}\ln^{1/3}(2K/\epsilon)
                           +\ln(2K/\epsilon)\right)\right\rceil
```

whenever $`\mathop{\mathrm{ord}}_p(x^m)\ge r`$. Indeed both entries in the minimum in (3a) then exceed a suitable multiple of $`\ln(2K/\epsilon)`$. The distinctness hypothesis holds in particular when the original mark has order greater than $`rm`$.

The measured collision law at a second multiplier can replace the order hypothesis. Put $`\lambda=x^m`$ and let $`C_s(\lambda)`$ be the collision probability of its first $`s`$ fair bits, for any $`s\ge1`$. The left side of (2) is also at most

```math
 \frac{C(K-1)}{\sqrt r}
 \exp\!\left[-\frac12\left\lfloor\frac rs\right\rfloor
                     \big(1-KC_s(\lambda)\big)_+\right].                \tag{3b}
```

Indeed, let $`W`$ be the difference of two independent $`s`$-bit endpoints at $`\lambda`$. Its largest atom is $`C_s(\lambda)`$ by Cauchy–Schwarz. For $`h\ne0`$, Parseval gives $`\mathbb E_W|\phi(hW)|^2\le KC_s(\lambda)`$. On the other hand, take $`Y=X_m-X'_m`$ independent of $`W`$. Conditioning on $`Y`$ gives

```math
 \mathbb E_W D(hW)^2
   =\mathbb E_Y\left[1-\prod_{j=0}^{s-1}
       \frac{1+\cos(2\pi h\lambda^jY/p)}2\right]
   \le \frac12\sum_{j=0}^{s-1}D(h\lambda^j)^2 .
```

Here all product factors lie in $`[0,1]`$. Thus the squared distances on each group of $`s`$ consecutive blocks sum to at least $`2(1-KC_s(\lambda))_+`$, since multiplying $`h`$ by a power of $`\lambda`$ preserves nonzeroness. Use this on half the Fourier product, then the same Hölder bound as in (3a) on the rest. This proves (3b), including $`r=2,3`$ upon enlarging the absolute constant. In particular if $`KC_s(\lambda)\le1/2`$, each group of $`s`$ blocks contracts every nonconstant Fourier mode by a factor at most $`e^{-1/2}`$.

## A full prefix profile at high-order prime-field marks

Let $`\beta`$ be a fixed nontorsion algebraic unit. Write $`Y_j(\beta)`$ for its number of native binary endpoints and $`h_j^{(\gamma)}(\beta)`$ for their Rényi entropy of order $`0\le\gamma\le\infty`$, with the Shannon limit at one. Suppose that an integer $`M`$ satisfies $`Y_M(\beta)<2^{M/2}`$. This holds for all sufficiently large $`M`$ when $`H=\ln M(\beta)<(\ln2)/2`$, where $`M(\beta)`$ denotes Mahler measure, by the native lattice bound $`\ln Y_j(\beta)\le jH+O_\beta(\ln(2+j))`$. A positive proportion of primes in every sufficiently large dyad have a mark $`x`$ of order above $`\sqrt p`$ and an integer $`L\sim(\log_2p)/M`$ such that at **every** prefix $`j\le n=\lceil\log_2p\rceil`$, writing $`j=vL+r`$ with $`0\le r<L`$, one has

```math
 H_\gamma(\mu_j)=(L-r)h_v^{(\gamma)}(\beta)+r h_{v+1}^{(\gamma)}(\beta)
                    \qquad(0\le\gamma\le\infty).                         \tag{4}
```

Take two distinct primes $`L\sim(\log_2 X)/M`$ on a dyad $`X<p\le2X`$ by the prime number theorem. For each choice the $`L`$-th radical $`\alpha^L=\beta`$ has relative degree $`L`$ for sufficiently large $`X`$. Indeed, a smaller relative degree $`e`$ would make $`\beta^e`$ an $`L`$-th power by the relative norm, hence so would $`\beta`$ by coprimality. Roots of $`\beta`$ of such unbounded orders in its own number field are excluded by Northcott finiteness. Splitting exponents into classes modulo $`L`$ now expresses every native endpoint as a tuple of independent binary sums at $`\beta`$, with lengths $`v`$ and $`v+1`$, proving the formula there.

At common width $`N=\lceil\log_2(2X)\rceil`$ the log support divided by $`L`$ tends to $`\ln Y_M(\beta)`$ by this formula. The number of pairs of distinct representatives is therefore at most $`X^{2\ln Y_M(\beta)/(M\ln2)+o(1)}`$. Each difference has nonzero integral norm of log size $`O_\beta(L\ln(2N)+NH)`$ by bounding it at each conjugate. Thus the dyadic primes dividing these norms for either radical number $`o(X/\ln X)`$. Off those primes all prefix partitions survive, by padding with zero bits. A positive dyadic proportion have a reduction of $`\beta`$ of order above $`\sqrt p`$ by the fixed-unit order sieve. Primes congruent to one modulo both radical primes number $`O(X/(\ln X)^2+1)`$ by counting integers. For all remaining primes in the positive-proportion set, at least one of the two power maps is an automorphism of the multiplicative group. Taking the unique corresponding root gives $`x`$ of the same order. This proves (4) using the moving-radical construction. [High-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Moving-radical transfer](when-the-odd-part-misses-the-first-meeting-of-two-binary-walks.md#simultaneous-cancellation-for-a-linear-window-of-boundary-states)

For example, take the plastic number, the real root $`\beta>1`$ of $`T^3-T-1`$. Here $`H=\ln\beta<(\ln2)/2`$. The first three bits are free. At width four the only nonzero signed relations are the two signs of the minimal polynomial. There are two doubletons among the sixteen words, since the bit at exponent two may be fixed either way, with all other fibers singletons. Thus the Shannon curve at the marks in (4) has slope $`\ln2`$ up to site $`3L`$ and exactly $`3\ln2/4`$ from site $`3L`$ to $`4L`$ for large fixed $`M`$. At the final site the increment is at most $`H+O_\beta(\ln M/M)`$ by native concavity and the lattice bound. If Lehmer's conjecture fails, choosing a unit with arbitrarily small $`H`$ and then sufficiently large fixed $`M`$ makes the terminal slope arbitrarily small. The initial free fraction and the positive dyadic proportion may depend on the source.

## What fails in a cyclic ring of composite order

For integers $`s\ge2`$ and $`\ell\ge1`$, let $`N=3^{s\ell}`$, $`x=-(1+3^\ell)\bmod N`$ and $`n=\lceil\log_2 N\rceil`$. The additive group is cyclic and generated by $`x^0=1`$. The multiplicative order of $`x`$ is $`2\cdot3^{(s-1)\ell}`$ by the binomial valuation $`v_3((1+3^\ell)^{3^j}-1)=\ell+j`$. For each fixed $`s`$ there are arbitrarily large $`\ell`$ with $`n`$ odd, since $`s\log_2 3`$ is irrational. At those widths $`1-x^n`$ is a unit, so (1) holds with the same invertible map between states and arc endpoints.

Reflecting the bits at odd positions only translates the distribution. The endpoint for $`1+3^\ell`$ is represented by the first $`s`$ integer binomial moments of the bits, since $`(3^\ell)^s=0\bmod N`$. Thus $`|S_n(x)|\le\prod_{j=0}^{s-1}(1+\binom n{j+1})`$. If $`n^s<3^\ell`$, each moment is a base-$`3^\ell`$ digit. On any mask of at most $`s`$ distinct positions, equality of endpoints gives equality of these moments. The binomial evaluation matrix on the positions has full column rank over the rationals by Vandermonde, so all bits on the mask agree. For $`s=2`$ and large $`\ell`$ one even has $`|S_t|=(t+1)(1+t(t-1)/6)`$ for all $`t\le n`$. The $`k`$-bit words realize every index sum between the sums of the $`k`$ smallest and the $`k`$ largest indices, giving $`k(t-k)+1`$ possibilities in each layer.

Choose $`s\to\infty`$ and then suitable $`\ell`$ so large that $`s^2\ln n=o(n)`$ and $`n`$ is odd. Each of these cyclic power lists is injective on every mask of size at most $`s`$, and its multiplier has order $`N^{1-o(1)}`$. Nevertheless $`\ln |S_n(x)|=o(n)`$ at the original width. The nilpotent element $`3^\ell`$ permits the finite moment representation. The prime-field estimate (3) uses the absence of proper nonzero additive subgroups.
