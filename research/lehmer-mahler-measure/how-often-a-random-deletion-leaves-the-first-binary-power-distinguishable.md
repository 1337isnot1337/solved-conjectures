# How often a random deletion leaves the first binary power distinguishable

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$ and $`B_i`$ independent fair bits. Retain each of the sites $`1,\ldots,n-1`$ independently with probability $`\theta`$, where $`0<\theta<1`$, and reveal the retained set $`A`$. Write $`\nu_A`$ for the law of $`\sum_{i\in A}B_ix^i`$. The mean fraction of words left unmatched when the first bit is flipped is
```math
 T_{n,\theta}(x)=\mathbb E_A\|\nu_A-\nu_A(\,\cdot-1)\|_{\mathrm{TV}} .
```
Indeed in the two equally large classes with first bit zero and one, match words with the same endpoint up to the smaller multiplicity at each residue. Given the mask and endpoint, the optimal probability of guessing the first bit is $`(1+T_{n,\theta})/2`$.

Put $`Q=\ln p`$ and $`n=\lceil C Q\rceil`$. Assume $`C\theta\ln2<1`$ and $`\varphi(\mathrm{ord}_p x)\ge\kappa Q`$, with $`C,\theta,\kappa>0`$ fixed. This includes every fixed retention probability strictly below one at the original width $`n=\lceil\log_2p\rceil`$. At every sufficiently large prime, if $`T=T_{n,\theta}(x)`$ is sufficiently small, there is a monic irreducible polynomial $`P`$ of a nontorsion algebraic unit with $`P(x)=0\bmod p`$ and
```math
 \ln M(P)\le\frac{\pi}{4}T^2+O_{C,\theta,\kappa}(T^4),\qquad
 \deg P\ll_{C,\theta,\kappa}nT^2.                                          \tag{1}
```
Here $`M(P)`$ is the Mahler measure. In particular $`T\gg_{C,\theta,\kappa}(\ln\ln n/\ln n)^{3/2}`$ by Dobrowolski's theorem. The number of eligible marks at one prime with $`T\le u`$ is at most $`\exp(O_{C,\theta,\kappa}(1+nu^4))`$ for every sufficiently small $`u>0`$, including a threshold depending on the prime.

## Coupling masks to cover the original word

Write $`h_t`$ for the ordinary endpoint entropy in nats at width $`t`$, and $`a_t`$ for the mean endpoint entropy after independently retaining each of the $`t`$ sites with probability $`\theta`$ and revealing the mask. Set $`a_0=0`$ and $`g_t=a_t-a_{t-1}`$. The gain $`g_t`$ is $`\theta`$ times the expected first-bit mutual information conditional on the retained tail sites. It decreases with $`t`$ because each additional independent bit adds noise when retained. The information about a fair bit with posterior probability $`(1+z)/2`$ is the mean of a convex function of $`|z|`$ bounded above by $`|z|\ln2`$. The mean of $`|z|`$ is the total variation between the two conditional laws. Hence $`g_t\le\theta T_{t,\theta}\ln2`$.

For $`r=\lceil1/\theta\rceil`$ one has the finite inequalities
```math
 h_t\le a_t+2(r-1)(a_{2t}-a_t)
 \le a_t+2(r-1)t g_t
 \le t\ln2\,\bigl[\theta+2(r-1)\theta T_{t,\theta}\bigr].                 \tag{2}
```
Take independent uniforms $`U_i`$ on the unit circle, one per site. Mask $`A_j`$ includes site $`i`$ when $`U_i`$ belongs to the circular interval of length $`\theta`$ starting at $`j/r`$, for $`0\le j<r`$. Every mask has the prescribed independent law across sites, and their union contains every site. Conditional on all masks, use independent fair bits for each occurrence and write $`Y_j`$ for the endpoint in mask $`A_j`$. Selecting one occurrence per site shows that the entropy of $`\sum_jY_j`$ is at least $`h_t`$.

For two different masks $`A_i,A_j`$ take a fresh independent mask with endpoint $`Z`$. Conditional on the masks, the pair $`(Y_i+x^t Z,-Y_j+x^t Z)`$ determines $`Y_i+Y_j`$ and retains entropy $`H(Z)`$ given $`Y_i,Y_j`$. Its joint entropy is consequently at least $`H(Y_i+Y_j)+H(Z)`$. After averaging, each marginal has mean conditional entropy $`a_{2t}`$: the comparison mask is independent of each original mask, and negating a fixed-mask fair endpoint translates its law. Thus the mean entropy gain from adding $`Y_j`$ to $`Y_i`$ is at most $`2(a_{2t}-a_t)`$ even when their masks are dependent. Conditional on masks, adding $`Y_j`$ to several earlier independent endpoints gains no more entropy than adding it to the first one alone. Summing the $`r-1`$ gains gives (2).

Let $`\tau`$ be the unmatched fraction using the whole tail. Convolution with the omitted fair bits gives $`\tau\le T`$. For sufficiently small $`T`$, (2) and $`C\theta\ln2<1`$ imply $`h_n\le(1-\varepsilon)Q`$ with fixed $`\varepsilon>0`$. The all-prime first-bit theorem now applies with ordinary prediction advantage $`v=\tau/2\le T/2`$, giving (1) and its counting bound. [First-bit inverse and its mark count](how-much-information-the-next-binary-power-adds.md#when-the-first-bit-is-nearly-unpredictable)

## An all-prime criterion at a fixed retention probability

For any fixed $`0<a<1/2`$ and the above $`C,\theta`$, Lehmer's conjecture is equivalent to a fixed positive lower bound for $`T_{n,\theta}(x)`$ for all sufficiently large primes and all marks of order greater than $`p^a`$. The same equivalence holds if the bound is required only on a relative-density-one set of primes. Under Lehmer, (1) gives the lower bound even for all marks with $`\varphi(\mathrm{ord}_p x)\ge\kappa Q`$.

For the converse, conditioning on the omitted fair bits gives $`a_n\le h_n`$. Concavity gives $`g_n\le a_n/n`$, while Pinsker's inequality for the posterior of the first fair bit gives $`g_n\ge\theta T_{n,\theta}^2/2`$. Thus at every mark,
```math
                         T_{n,\theta}^2\le\frac{2h_n}{\theta n}.           \tag{3}
```
If Lehmer fails, fix a nontorsion unit $`\alpha`$ with arbitrarily small $`H=\ln M(\alpha)>0`$. Counting the native endpoints in the archimedean embedding box gives $`h_n(x)\le nH+O_\alpha(\ln(2+n))`$ at every reduction of $`\alpha`$. A positive proportion of primes in each sufficiently large dyad $`X<p\le2X`$ split completely in a fixed normal closure. The primes for which any reduction has order at most $`(2X)^a`$ divide the product of the norms of $`\alpha^j-1`$ for $`j\le(2X)^a`$. Its log absolute value is $`O_\alpha(X^{2a})`$, so the deletion costs $`o(X/\ln X)`$ primes. Choosing $`H`$ sufficiently small in (3) defeats each proposed positive lower bound on a positive dyadic proportion, which can depend on that bound. [Native box and prime-order argument](when-disjoint-repairs-force-slow-growth-of-binary-sums.md#a-prescribed-testing-scale-across-primes)

## The leading coefficient for a prescribed retention probability

For fixed $`C,\theta,\kappa`$ under the hypotheses of (1), the marked unit can be taken to satisfy the sharper bound
```math
           \ln M(P)\le\left(\frac{\pi\theta}{4}+o_{C,\theta,\kappa}(1)\right)T^2
                   \qquad (T\longrightarrow0).                            \tag{4}
```
The estimate is uniform in the prime and the multiplier. It reflects the information in the revealed mask.

Use the same projection that gives the marked polynomial in the first-bit inverse. At width $`2n`$, let $`V`$ and $`W`$ be the native and modular endpoints. With the full unmatched fraction $`\tau\le T`$, its parameter is $`w=\gamma/(\tau/2)`$ for a fixed $`\gamma>0`$, and the projected lattice $`\Gamma`$ has rank $`b\le Q/w`$. For every fixed mask the same projection gives
```math
 H(V\mid W,A)\le\Lambda=-b\ln\!\left(1-\exp[-e^{2w}/(4\pi\mathrm e)]\right).
```
In fact the centered projection of the retained bits has moment generating function bounded in direction $`v`$ by $`e^{\|v\|^2/8}`$, by multiplying the retained fair-bit factors. Exponential tilting and Cauchy–Schwarz give Hellinger overlap with its translate by $`z`$ at most $`e^{-\|z\|^2/2}`$. The conditional entropy on a modular coset is bounded on average by the logarithm of the sum of these overlaps over $`\Gamma`$, as in the proof of the ordinary first-bit inverse. Thus the bound holds after averaging over the masks too. [Projection and Gaussian lattice bound (4)](how-much-information-the-next-binary-power-adds.md#from-an-unusually-small-increment-to-a-native-word)

Take an independent mask of density $`\theta`$ on all $`2n`$ sites. For each $`i<n`$ reveal the mask and all preceding bits. Conditional on retention of $`i`$, the difference between the native and modular optimal probabilities of guessing $`B_i`$ is at most the square root of half the corresponding conditional mutual information by Pinsker. When $`i`$ is omitted the difference is zero. The chain rule bounds the sum of these information quantities, weighted by the retention probability $`\theta`$, by $`H(V\mid W,A)\le\Lambda`$. Subtract the revealed bits and divide by $`x^i`$ or $`\alpha^i`$ as appropriate. The accuracy decreases with the remaining width, so averaging over $`i<n`$ and using Cauchy–Schwarz yields
```math
 T^{\alpha}_{2n,\theta}\le T_{n,\theta}(x)+\sqrt{2\Lambda/(\theta n)}.
                                                                            \tag{5}
```
Here $`\alpha`$ is a complex root of $`P`$ and $`T^{\alpha}_{l,\theta}`$ denotes the unmatched fraction for that native list. Since $`Q\asymp n`$ and $`\tau\le T`$, the square-root error is smaller than any fixed positive power of $`T`$ as $`T\to0`$.

Write $`H=\ln M(P)`$ and $`s^2=1-e^{-2H}`$. Normalizing the Gram matrix of the strictly contracting conjugates gives real coefficients $`c_j`$ with $`c_0=s^2`$, $`\sum_{j\ge0}c_j^2=s^2`$, $`|c_j|\le s^2`$, and with $`\sum_{j<l}c_j d_j`$ determined by the native endpoint of any digit word $`(d_j)`$. Indeed the normalized columns $`u_j=D^j u_0`$ have $`\sum_j u_j u_j^{\mathsf T}=I`$ and $`DD^{\mathsf T}=I-u_0u_0^{\mathsf T}`$; determinants give $`\|u_0\|^2=s^2`$. Take $`c_j=u_0^{\mathsf T}u_j`$. [Native prediction estimates and Gram matrix](how-much-information-the-next-binary-power-adds.md#the-two-native-prediction-estimates)

Use independent fair signs $`\epsilon_j`$, with the first sign always retained and the remaining retention indicators denoted by $`M_j`$. Since the mask is available, subtracting its known center converts bit endpoints into sign endpoints. Let $`m_l`$ be the conditional mean of the first sign given the native endpoint and mask. The observable
```math
 Z_l=\theta^{-1}\left(c_0\epsilon_0+\sum_{0\lt j\lt l}c_j M_j\epsilon_j\right)
```
satisfies $`\mathbb E m_l Z_l=s^2/\theta`$ and $`\lim_l\mathbb E Z_l^2=s^2/\theta+(1-\theta)s^4/\theta^2`$. The native first-bit mutual information satisfies $`I_l\ge\mathbb E m_l^2/2`$ by Pinsker. It is $`(a_l^\alpha-a_{l-1}^\alpha)/\theta`$, so its decreasing limit is at most $`H/\theta`$ by the native box bound. Consequently
```math
 \limsup_l\mathbb E(m_l-Z_l)^2
 \le(2H-s^2)/\theta+(1-\theta)s^4/\theta^2=O_\theta(s^4).
```
The infinite sum $`Z_\infty`$ exists in mean square. After division by its standard deviation each independent centered summand is bounded by $`O_\theta(s)`$. As $`H\downarrow0`$ the sum therefore converges in distribution to the standard normal, uniformly along all choices of units: expanding its characteristic function at each fixed argument gives the Gaussian limit since the sum of absolute third moments is $`O_\theta(s)`$. Bounded second moments give convergence of the first absolute moments. It follows that
```math
 \lim_{l\to\infty}T^\alpha_{l,\theta}
 =\lim_l\mathbb E|m_l|
 =(1+o_\theta(1))\,2\sqrt{H/(\pi\theta)}
                      \qquad(H\downarrow0).                               \tag{6}
```
The left side is at most $`T^\alpha_{2n,\theta}`$. Equation (1) first gives $`H\to0`$; (5) and (6) then prove (4).

If Lehmer fails, the coefficient in (4) is attained on a diagonal of actual reductions. Fix a unit with $`CH<1`$. A nonzero value of a signed word of width $`n`$ has absolute norm at most $`n^{\deg P}e^{nH}<p`$ for all sufficiently large primes. The full binary partitions at the source and at every reduction thus coincide, including their restrictions to every mask. Along the positive-proportion high-order primes used in (3), $`T_{n,\theta}(x)`$ tends to the native limit in (6). Taking successively smaller positive $`H`$ and then sufficiently large reduction primes gives $`H/T_{n,\theta}(x)^2\to\pi\theta/4`$ for these sources.

## How often a sparse mask can match the bit

Write $`\bar\rho_\theta=1-T_{n,\theta}(x)`$. Let $`b`$ be the largest size of a subset of the original $`n`$ sites on which every binary sum is distinct, and put $`R_*=\sup_{0<\theta<1}\bar\rho_\theta/\theta`$. At every mark and width,
```math
                b\,\bar\rho_\theta\le(2n-1)\theta,\qquad
                R_*\le(2n-1)/b .                                         \tag{7}
```
Indeed reveal an independent $`\theta`$-mask on a word of width $`2n-1`$. Its mean conditional endpoint entropy is at most $`(2n-1)\theta\ln2`$. For each $`0\le i<n`$ the retained sites in $`i+1,\ldots,i+n-1`$ give a translated copy of the original test after dividing by $`x^i`$. The extra independent bits can only decrease the variation under translation by $`x^i`$. Now add fresh independent fair bits at the $`b`$ distinguished sites. Given the mask, every such addition costs at most $`\ln2`$ times the corresponding variation, even after the preceding additions. Their own sum has entropy $`b\ln2`$, and adding the independent background can only increase it. Averaging gives $`b\ln2\le(2n-1)\theta\ln2+bT_{n,\theta}\ln2`$.

Consequently, along arbitrary sequences with $`n\to\infty`$, $`R_*\to\infty`$ if and only if $`\ln|\mathrm{supp}(X_n)|/n\to0`$ for the ordinary fair endpoint $`X_n`$ at the same mark and width. In one direction (7) gives $`b=o(n)`$, and the support has size at most $`\sum_{j\le b}\binom nj`$ by the binary rank bound. In the other, write $`u=h_n/n`$, which tends to zero under the support hypothesis. Taking $`\theta=8u`$ in (3) gives $`\bar\rho_\theta\ge1/2`$ and $`R_*\ge1/(16u)`$ eventually. Thus a diverging normalized matching probability suffices even if the matched fraction itself tends to zero. [Binary rank and the support bound](growth-between-consecutive-layers-of-prime-cycle-subset-sums.md)

At $`n=\lceil C\ln p\rceil`$ and order at least $`\kappa n`$ one has $`b\gg_{C,\kappa}n/F(n)`$, where $`F(n)=(\ln n/\ln\ln n)^3`$. Indeed the digit-test alternative gives this many independent sites directly or gives $`\ln|\mathrm{supp}(X_n)|\gg n\ln\ln n/\ln n`$, which by the same binomial bound requires $`b\gg n/\ln n`$. Thus $`\bar\rho_\theta\ll_{C,\kappa}\theta F(n)`$ at every sufficiently large prime. In particular if $`\theta=o(1/F(n))`$, fix any maximum matching for each mask and draw an independent fair word. The probability that the word belongs to the chosen equal-endpoint matching tends to zero. [All-prime digit-test alternative](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md)

A comparison with the fixed half-mask test gives an algebraic witness and a count at an individual prime. At any $`0<\theta\le1/2`$ with $`R=\bar\rho_\theta/\theta>0`$,
```math
                             T_{n,1/2}(x)^2\le\frac{72}{R}.                \tag{8}
```
To prove this, color the $`n-1`$ tail sites independently and uniformly with $`r=\lfloor1/\theta\rfloor`$ colors. For the first $`s=\lfloor r/2\rfloor`$ color classes let $`S=\sum_{i=1}^s\rho(A_i)`$, where $`\rho(A_i)=1-\|\nu_{A_i}-\nu_{A_i}(\cdot-1)\|_{\mathrm{TV}}`$. This function increases with the set. Given one class, another occurs by independently sampling its complement with probability $`1/(r-1)`$. Its conditional mean score therefore decreases as the first class grows. Increasing and decreasing functions of independent Bernoulli indicators have nonpositive covariance, by conditioning on each indicator in turn. Hence $`\mathrm{Var}(S)\le\mathbb ES=s\bar\rho_{1/r}`$.

Conditional on the colors, the mutual information about the first bit from the sum over that bit and the union of the selected classes is at most $`\min(\ln2,3/(2S))`$, with bound $`\ln2`$ at $`S=0`$. This is the disjoint matching bound applied just to that union: in each bin disjoint pairs differing by one provide independent fair copies of the distinguished jump. The union is a product mask of density $`s/r`$. Writing $`m=\mathbb ES>0`$, Chebyshev's inequality bounds the probability of $`S<m/2`$ by $`4/m`$. The mean mutual information of the union test is thus at most $`(4\ln2+3)/m\le6/m`$. By Pinsker and monotonicity under adding sites, $`T_{n,1/2}^2\le T_{n,s/r}^2\le12/m`$. Finally $`s\ge r/3`$, $`r\ge1/(2\theta)`$ and $`\bar\rho_{1/r}\ge\bar\rho_\theta`$, giving (8). [Entropy bound from disjoint matchings](when-disjoint-repairs-force-slow-growth-of-binary-sums.md#extracting-independent-copies-of-the-same-jump)

At $`n=\lceil\log_2p\rceil`$ and $`\varphi(\mathrm{ord}_p x)\ge\kappa\ln p`$, (1) and (8) give a marked nontorsion unit with $`\ln M(P)\ll_\kappa1/R`$ and $`\deg P\ll_\kappa n/R`$ whenever $`R`$ is sufficiently large. Even if the density is chosen separately at each mark, the number of eligible marks at one prime for which $`R_*\ge R`$ is at most $`\exp(O_\kappa(1+n/R^2))`$ for all sufficiently large $`R`$: densities above one half have score ratio at most two, and (8) compares every smaller density to the same half-mask test.
