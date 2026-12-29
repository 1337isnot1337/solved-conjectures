# The one-step translate of a biased prime-cycle walk

Fix a bias $`0<q<1`$ and draw independent bits with probability $`q`$ of one. At an odd prime $`p`$ and a nonzero multiplier $`x`$, let $`Y_t=\sum_{j=0}^{t-1}B_jx^j`$, $`h_t=H(Y_t)`$ in nats, and let $`\tau_n`$ be the total variation distance between the law of $`xY_{n-1}`$ and its translate by one. These are the two conditional endpoint distributions after specifying the last arrow of the walk $`z\mapsto xz+B`$ from zero. For $`q=1/4`$, take $`n=\lceil\log_2 p\rceil`$ and assign to each tail word on $`1\le j<n`$ the integer weight $`3^{n-1-k}`$ if it has $`k`$ ones. With $`w_z`$ the sum of the weights at residue $`z`$, the test is the single number
```math
                \tau_n=\frac{1}{2\cdot4^{n-1}}\sum_z|w_z-w_{z-1}|.      \tag{1}
```
For each positive integer level, take the runs of consecutive residues whose weight reaches that level. Each run is proper since at most $`M`$ residues have positive weight, where $`M=2^{n-1}<p`$. Summed over levels, the number of runs is half the sum of the absolute differences in (1), since a run has two ends. Their lengths sum to $`4^{n-1}`$. Thus $`1/\tau_n`$ is exactly the mean length when every run at every level is counted once.

Fix $`0<a<1/2`$. Lehmer's conjecture is equivalent to the existence of $`c>0`$ such that (1) exceeds $`c`$ at every sufficiently large prime and every multiplier of order greater than $`p^a`$. A sequence of individual prime–multiplier pairs violating every positive bound would suffice to disprove Lehmer, regardless of the frequency of its primes.

More generally fix positive $`c_0,C,\kappa,\epsilon`$ with $`\epsilon<1`$, and write $`L=\ln p`$. Assume $`c_0L\le n\le CL`$, $`\varphi(\mathrm{ord}_p x)\ge\kappa L`$ and $`h_n\le(1-\epsilon)L`$. For sufficiently small $`\tau_n`$ at every sufficiently large prime there is a monic irreducible polynomial $`P`$ of a nontorsion algebraic unit, satisfying $`P(x)=0\bmod p`$ and
```math
 \ln M(P)\le (\pi q(1-q)+o(1))\tau_n^2,\qquad \deg P\ll n\tau_n^2.      \tag{2}
```
The error tends to zero with $`\tau_n`$ for the fixed parameters. At $`n=\lceil\log_2p\rceil`$ the entropy hypothesis holds automatically for every fixed $`q\ne1/2`$, since $`h_n\le nH_b(q)`$ with $`H_b(q)=-q\ln q-(1-q)\ln(1-q)<\ln2`$.

## Adding fair bits to one common noise distribution

Write $`g_n=h_n-h_{n-1}`$. It is the mutual information about the distinguished bit, and it decreases with $`n`$ by independent convolution. With probability $`1-\tau_n`$ the two conditional endpoint laws can use a common draw independent of that bit. The remaining event can reveal at most $`H_b(q)`$, so $`g_n\le H_b(q)\tau_n`$.

For any integers $`t,j\ge1`$, let $`U_j(t)`$ be the width-$`t`$ sum with independent uniform digits on $`0,\ldots,2^j-1`$. At the same multiplier,
```math
 H(U_j(t))\le h_n+t\big[H_b(q)+(2^j-1)\ln2\big]\tau_n.                 \tag{3}
```
Indeed the law of the longer biased word $`Y_{n+t}`$ changes by at most $`\tau_n`$ in total variation under **each** translation $`x^i`$ for $`0\le i<t`$. Its positions $`i+1,\ldots,i+n-1`$ give an independent component with the law of $`x^i(xY_{n-1})`$. Translation by $`2^l x^i`$ consequently costs at most $`2^l\tau_n`$ by the triangle inequality. Now add an independent $`U_j(t)`$ to this background, one fair bit at a time on its $`j`$ binary planes. Each preceding addition contracts total variation. A fair bit on plane $`l`$ therefore increases entropy by at most $`2^l\tau_n\ln2`$, by the same common-draw argument. The background starts with entropy at most $`h_n+t g_n`$, and the sum with independent noise has entropy at least $`H(U_j(t))`$. Summing over the sites and planes proves (3).

In particular let $`S_n`$ be the ordinary binary support and $`h_n^{\mathrm{fair}}`$ its entropy for fair independent bits. Along **any** sequence of prime–multiplier pairs and widths $`n\to\infty`$, one has
```math
 \ln|S_n|=o(n)
 \quad\Longleftrightarrow\quad
 \text{there are biases }q_n\to0\text{ with }\tau_n(q_n)\to0.
```
Both sides use exactly the original window and multiplier. Indeed $`g_n\le h_n/n\le\ln|S_n|/n`$, while conditional Pinsker gives $`g_n\ge2q(1-q)\tau_n^2`$ by comparing each translated law to their mixture. If $`v_n=\ln|S_n|/n\to0`$, take $`q_n=\sqrt{v_n}`$ for large $`n`$. Conversely (3) at $`j=1,t=n`$ gives
```math
 h_n^{\mathrm{fair}}/n\le H_b(q)+(H_b(q)+\ln2)\tau_n(q).
```
Vanishing fair entropy per site implies subexponential support. A largest dissociated subset of size $`b`$ gives $`b\ln2\le h_n^{\mathrm{fair}}`$ by conditioning on the other bits. The lexicographically least representatives of the endpoints can shatter only dissociated site sets, since replacing the larger of two equal-sum patterns would contradict minimality. The Sauer–Shelah inequality gives $`|S_n|\le\sum_{i=0}^b\binom ni`$, whose logarithm is $`o(n)`$ when $`b=o(n)`$. [Subset-sum rank argument](when-disjoint-repairs-force-slow-growth-of-binary-sums.md#an-equivalence-at-the-original-width)

## An algebraic unit at the observed prime

Write $`u=\tau_n`$. This is positive since all Fourier factors $`1-q+qe^{2\pi i k/p}`$ are nonzero for odd $`p`$, so the tail law cannot be uniform. Apply the evaluation-kernel lattice filtration at $`w=\tfrac12\ln(1/u)`$, starting at width $`2n`$. In width $`t`$ it selects a rational subspace of codimension $`k_t\le b_0=\lfloor L/w\rfloor`$. If $`k_t=0`$, the covering bound gives
```math
 H(U_j(t))\ge L-2t\sqrt{2A e^w/2^j},
```
with $`A`$ absolute. Take $`2^j`$ the least power of two above $`K e^w`$ for a sufficiently large fixed $`K`$. For $`2n\le t\le2n+b_0+1\le3n`$ this lower bound is at least $`(1-\epsilon/4)L`$. Since $`2^j=O(u^{-1/2})`$, (3) is at most $`(1-\epsilon)L+O(n\sqrt u)\le(1-\epsilon/2)L`$ for sufficiently small $`u`$. This excludes zero codimension at each of those widths. [Evaluation-kernel filtration and covering bound](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

Two consecutive positive codimensions in that interval must agree, by monotonicity and $`k_t\le b_0`$. The equal-codimension argument supplies a marked irreducible integral factor $`P`$ of degree at most $`b_0`$. Here and below marked means $`P(x)=0\bmod p`$. At width $`2n`$, let $`V`$ be the value of the biased word at a complex root $`\alpha`$ of $`P`$ and $`W`$ its modular value. The latter is determined by the former. The projected-lattice bound holds for independent Bernoulli digits of any parameters. It gives
```math
 H(V\mid W)\le\Lambda=-b_0\ln\left(1-\exp[-e^{2w}/(4\pi\mathrm e)]\right).
```
In particular $`\Lambda/n`$ is smaller than every fixed positive power of $`u`$ as $`u\to0`$. If $`P`$ were not a unit polynomial, all binary words would have distinct native values, since a trimmed nonzero signed difference has leading and constant coefficients of magnitude one. This would give $`H(V)=2nH_b(q)`$, whereas $`H(W)\le nH_b(q)+n g_n`$. If $`P`$ were cyclotomic its degree would be at least $`\varphi(\mathrm{ord}_p x)\ge\kappa L>b_0`$ for small $`u`$. Thus $`\alpha`$ is a nontorsion unit. [Plateau and decoding argument](how-much-information-the-next-binary-power-adds.md#when-the-first-bit-is-nearly-unpredictable) · [Conditional entropy for arbitrary Bernoulli digits](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#decoding-the-native-value-of-an-ordinary-word)

For any observation with a bit of prior $`q`$, its mean absolute posterior change from $`q`$ equals $`2q(1-q)`$ times the variation distance between its two conditional laws. Reveal the earlier bits in the length-$`2n`$ word, one at a time, up to position $`n-1`$. Subtraction and dilation identify the conditional experiment at position $`i`$ with the first-bit experiment of length $`2n-i`$. By conditional Pinsker and Cauchy–Schwarz the average increase of the absolute posterior change upon observing $`V`$ in addition to $`W`$ is at most $`\sqrt{\Lambda/(2n)}`$. Indeed the sum of the corresponding conditional mutual informations is at most $`H(V\mid W)`$ by the chain rule. Since variation decreases under convolution, the native distance satisfies
```math
          \tau_{2n}(\alpha)\le u+\frac{\sqrt{\Lambda/(2n)}}{2q(1-q)}.    \tag{4}
```

Take a real linear observation of the power basis taking $`1`$ to one and $`\alpha^j`$ to $`u_j`$. Conditional on the bit, its tail is a real sum of variance $`q(1-q)\sum_{j=1}^{2n-1}u_j^2`$, shifted by one between the two laws. Every half-open interval of length one has tail mass at most $`\tau_{2n}(\alpha)`$. Smoothing by a uniform random variable on an interval of length one therefore gives density at most $`\tau_{2n}(\alpha)`$, and hence variance at least $`1/(12\tau_{2n}(\alpha)^2)`$. The stable Gramian observation gives $`\sum_{j\ge1}u_j^2=(e^{2H}-1)^{-1}`$ for $`H=\ln M(\alpha)`$. The finite power-basis observation gives $`\sum_{j=1}^{2n-1}u_j^2\le(2^{\deg P/(2n)}-1)^{-1}`$. Together with (4) these prove $`H\ll_q u^2`$ and the degree bound in (2). [Both linear observations and the smoothing calculation](how-many-disjoint-sets-can-match-the-first-binary-power.md#a-linear-observation-shared-by-the-matchings)

## The leading constant and the converse

For fixed $`\alpha`$ the native variation distance decreases to a limit $`\tau_\infty(\alpha)`$. Uniformly in degree, the following asymptotic holds as $`H\downarrow0`$, with $`v=q(1-q)`$ fixed:
```math
                  \tau_\infty(\alpha)=(1+o_q(1))\sqrt{H/(\pi v)}.       \tag{5}
```
For the proof put $`s^2=1-e^{-2H}`$. The stable Gramian gives coefficients $`c_j`$ of a real linear observation of the signed or centered word with $`c_0=s^2`$, $`\max_j|c_j|\le s^2`$ and $`\sum_{j\ge0}c_j^2=s^2`$. In length $`l`$ define $`Z=\sum_{j<l}c_j(B_j-q)`$ and $`m=\mathbb E[B_0-q\mid Y_l(\alpha)]`$. Then $`\mathbb E[mZ]=v s^2`$. The mutual information $`I_l`$ of the first bit decreases to the native entropy rate, at most $`H`$ by counting points in the archimedean box of the fixed unit. [Native support bound and stable Gramian](how-much-information-the-next-binary-power-adds.md#the-two-native-prediction-estimates)

Let $`K(t)=\ln\mathbb E\exp(t(B_0-q))`$. Tilting the prior by $`T=Z/v`$ gives a Bernoulli law of mean $`q+K'(T)`$. The relative entropy identity for this tilt and Pinsker give
```math
 I_l\ge\mathbb E[mT-K(T)]+2\mathbb E[(m-K'(T))^2].
```
The third moment of $`T`$ is $`O_q(s^4)`$ because $`\sum|c_j|^3\le s^4`$, and its fourth absolute moment is $`O_q(s^4)`$ by independence. The derivatives of $`K`$ through order four, except for $`K`$ itself, are bounded on the real line, as seen by differentiating the tilted Bernoulli mean. Taylor expansion gives $`\mathbb E K(T)=\tfrac12 v\mathbb ET^2+O_q(s^4)`$ and $`\|K'(T)-Z\|_2=O_q(s^2)`$. Since $`\mathbb E[mT]=s^2`$, $`v\mathbb ET^2\to s^2`$ as $`l\to\infty`$, and $`H=-\tfrac12\ln(1-s^2)=s^2/2+O(s^4)`$, it follows that $`\limsup_l\|m-Z\|_2=O_q(s^2)`$.

At infinite length $`Z/(\sqrt v\,s)`$ has variance one and largest individual summand $`O_q(s)`$. As $`s\to0`$ the Lindeberg central limit theorem and uniform integrability of the absolute values give $`\mathbb E|Z|=(\sqrt{2/\pi}+o_q(1))\sqrt v\,s`$. One can first truncate the square-summable series at variance loss $`o(vs^2)`$ along any sequence. The posterior identity $`2v\tau_l(\alpha)=\mathbb E|m|`$ proves (5). Now $`\tau_{2n}(\alpha)\ge\tau_\infty(\alpha)`$ sharpens (4) to the height coefficient in (2).

If Lehmer fails, choose fixed nontorsion units with $`H\downarrow0`$. For each fixed unit with $`nH<(1-\delta)\ln p`$ for a fixed $`\delta>0`$, signed differences that are nonzero at that unit have nonzero norm of magnitude at most $`n^{\deg P}e^{nH}<p`$ for sufficiently large $`p`$. At any degree-one reduction the entire binary partition then agrees with the native partition, including its biased probabilities. The primes splitting in the fixed normal closure have positive density. Those with a reduction of order at most $`(2X)^a`$ divide the product of the nonzero norms of $`\alpha^i-1`$ for $`i\le(2X)^a`$, of total log size $`O_\alpha(X^{2a})`$, and hence exclude $`o(X/\ln X)`$ dyadic primes. Thus each sufficiently small fixed unit gives high-order examples of (1) tending to its native limit along a positive proportion of primes in every sufficiently large dyadic interval. A diagonal choice in (5) attains the leading coefficient in (2) if units of arbitrarily small positive measure exist. Conversely a uniform Mahler gap and (2) force a uniform positive lower bound in (1), since $`\varphi(r)\ge\sqrt{r/2}`$.

Unconditionally (2) and Dobrowolski's lower bound give $`\tau_n\gg_q(\ln\ln n/\ln n)^{3/2}`$ under the stated fixed parameters, including at every eligible prime for (1). A positive constant in place of this lower bound remains open. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

## A uniform bound from one multiplicative relation

Suppose $`b x^k=a\bmod p`$, where $`k\ge1`$ and $`a,b`$ are nonzero coprime integers prime to $`p`$, with $`a/b\ne\pm1`$. At $`n=\lceil\log_2p\rceil`$ and fixed $`q\ne1/2`$, every sufficiently large prime and every such mark satisfy
```math
 \tau_n\gg_q\min\left\{1,\left(\ln(|a|+|b|)+\frac{k}{\ln p}\right)^{-1/2}\right\}.     \tag{6}
```
Here the argument also permits small multiplicative order. If $`\tau_n`$ is small, the plateau gives a marked unit. The finite power-basis observation proves $`\deg P\ll_q n\tau_n^2`$ also when the unit is cyclotomic, and then its log measure is zero. Thus the height upper bound and the degree bound hold in either case. A rational power $`\alpha^k=a/b`$ of an algebraic unit would be a rational unit, which is excluded. The nonzero integer norm of $`b\alpha^k-a`$ is divisible by $`p`$, and its log absolute value is at most $`(\deg P)\ln(|a|+|b|)+k\ln M(P)`$. This proves (6). In particular a single positive constant works for all roots of $`x^k=2`$ through $`k\le C\ln p`$, with $`C`$ fixed.

The original fair walk at its full width illustrates the role of the bias. For $`x=2`$ the fair tail is uniform on twice the residues $`0,\ldots,M-1`$ with $`M=2^{n-1}<p`$. Dividing the translation by two moves this interval by $`(p+1)/2`$ modulo $`p`$ and its overlap has size $`2M-p`$. Thus its variation distance is $`(p-M)/M`$, tending to zero along primes just above powers of two. Such a sequence can have $`\mathrm{ord}_p2>p^a`$ for any fixed $`a<1/2`$. First choose a fixed relative interval just above a power of two; it has positive asymptotic prime density within that dyad by the prime number theorem. The product of $`2^i-1`$ for $`i\le(2M)^a`$ excludes $`o(M/\ln M)`$ primes. Then shrink the relative interval along a diagonal. At a fixed bias $`q\ne1/2`$, every matched pair in this example differs in the highest of its $`n-1`$ digits, since its ordinary interval indices differ by at least $`(p-1)/2\ge M/2`$. Its matched mass is at most $`2\min(q,1-q)`$, giving $`\tau_n\ge|1-2q|`$ at every such prime.
