# The smallest cuts and the Fourier spectrum at a prescribed size

Let $`G=\mathbb F_p`$ and prescribe jumps $`a_1,\ldots,a_n`$. For the prime-cycle question these are $`1,x,\ldots,x^{n-1}`$. Write $`Y_Q`$ for the number of different sums with one digit from $`\{0,\ldots,Q-1\}`$ at each jump. For nonempty $`A\subset G`$ put $`k=|A|`$, $`r_A(t)=|A\cap(A+t)|`$, $`e_i=1-r_A(a_i)/k`$ and $`\Phi(A)=n^{-1}\sum_i e_i`$. Thus $`\Phi(A)`$ is the probability that a uniform jump from a uniform point of $`A`$ leaves the set. All logarithms are natural.

The full binary support gives the following lower bound on the additive energy $`E(A)=\sum_t r_A(t)^2`$, at every prime and every width.

```math
 \frac{E(A)}{k^2}\ge \frac{Y_2}{\prod_i(1+2e_i-e_i^2)}
                 \ge \frac{Y_2}{(1+2\Phi(A)-\Phi(A)^2)^n}.               \qquad (1)
```

There is also an exact asymptotic statement after removing the constant Fourier coefficient. At logarithmic width, the least size exponent of a cut with vanishing escape probability is exactly the least possible Fourier entropy deficit exponent at **any larger prescribed size**. The same exponent governs the largest Fourier coefficient and every moment between Shannon entropy and that peak.

## Intersecting random translates

Fix an integer $`m\ge2`$. Draw $`m`$ independent uniform points $`z_1,\ldots,z_m`$ in $`A`$ and put $`T_i=z_1-z_i`$. Their translates have a common point in $`C=\bigcap_{i=1}^m(A+T_i)`$. Each relative shift vector with $`T_1=0`$ has probability $`|C|/k^m`$, since an anchor $`z_1\in C`$ determines the tuple. Consequently

```math
 \mathbb E|C|=\sum_t\left(\frac{r_A(t)}k\right)^m,
 \qquad \mathbb E\frac{r_C(a_i)}{|C|}=(1-e_i)^m.
```

For the first identity, every additional anchor at displacement $`t`$ requires all $`m`$ sampled points to have their $`t`$-translates inside $`A`$. For the second, count all $`m`$-tuples in $`A\cap(A+a_i)`$ by their relative shifts. The different-summands Plünnecke inequality applied to each nonempty $`C`$ gives $`Y_Q\le |C|\prod_i(1+(Q-1)e_i(C))`$. Take logs, average and use Jensen's inequality on each term to obtain

```math
 Y_Q\le\sum_t\left(\frac{r_A(t)}k\right)^m
        \prod_i\left[1+(Q-1)\big(1-(1-e_i)^m\big)\right].               \qquad (2)
```

Taking $`m=Q=2`$ gives (1), since $`2e-e^2`$ is concave. The proof of (2) works for any list in any finite abelian group. [Different-summands bound for the whole digit sumset](how-many-power-jumps-can-stay-inside-a-small-set.md#the-whole-digit-sumset-from-one-cut)

## Removing the constant coefficient

Use $`\widehat A(h)=\sum_{a\in A}\exp(2\pi iha/p)`$, and write $`\mathbb E_h`$ for uniform averaging over all $`p`$ characters. For $`0<k<p`$ set

```math
 R(A)=\frac{E(A)-k^4/p}{k^2}
     =\sum_t\left(\frac{r_A(t)}k-\frac{k}p\right)^2,
 \qquad W(h)=\frac{|\widehat A(h)|^2\mathbf{1}_{h\ne0}}{k(1-k/p)} .
```

Parseval gives $`\mathbb E_h W=1`$. Define $`D_1(A)=\mathbb E_h W\ln W`$, $`D_q(A)=\ln(\mathbb E_h W^q)/(q-1)`$ for $`0<q\ne1`$, and $`D_\infty(A)=\ln\max_h W`$. Use $`0\ln0=0`$. These are the Rényi divergences of the nonprincipal spectral probability $`W(h)/p`$ from uniform frequency. The raw Fourier **second** moment is fixed by Parseval. Order two **of the spectral probability** measures the fourth moment of the amplitude, with $`\exp D_2(A)=R(A)/(1-k/p)^2`$.

There is an elementary physical interpretation even for $`k>\sqrt p`$. Suppose $`k\le p^\eta`$, $`0<\eta<1`$, and fix $`m\ge2`$ with $`m(1-\eta)>1`$. When $`r_A(t)/k>2k/p`$, its $`m`$th power is at most $`4(r_A(t)/k-k/p)^2`$. The other terms in (2) sum to at most $`p(2k/p)^m=o(1)`$. Thus $`\mathbb E|C|\le4R(A)+o(1)`$ and $`\mathbb E\Phi(C)\le m\Phi(A)`$. By Markov's inequality, some nonempty $`C`$ satisfies both $`|C|\le12R(A)+o(1)`$ and $`\Phi(C)\le3m\Phi(A)`$. All errors here are uniform for the indicated size bound.

For Shannon entropy there is a direct finite estimate. For any $`0<u<1`$,

```math
 D_1(A)\ge \ln Y_Q+n(Q-1)\ln u-
              \frac{2nu\Phi(A)}{(1-u)(1-k/p)} .                         \qquad (3)
```

Use independent integer digits of law proportional to $`u^{|j|}`$ and let $`K`$ be their sum law on $`G`$. Translating a digit vector by any word in $`\{0,\ldots,Q-1\}^n`$ preserves at least $`u^{(Q-1)n}`$ times its mass. Hence $`K(y)\ge u^{(Q-1)n}K(0)`$ for each of the $`Y_Q`$ outputs. Its Fourier transform $`F(h)`$ is the positive product of factors $`(1-u)^2/|1-u\exp(2\pi iha_i/p)|^2`$, and $`\mathbb E_h F=K(0)`$. The entropy inequality $`D_1\ge\mathbb E_h W\ln F-\ln\mathbb E_h F`$ follows by Jensen under $`W(h)/p`$. In the absolutely convergent series for $`-\ln F`$, the term at frequency $`j a_i`$ is $`2u^j(1-\cos(2\pi h j a_i/p))/j`$. Its cosine defect has $`W`$-average $`e_{ja_i}/(1-k/p)`$, where $`e_{ja_i}=1-r_A(ja_i)/k\le j e_i`$ by the triangle inequality for symmetric differences. Summing proves (3).

## The exponent at every prescribed size

Consider any sequence of primes $`p\to\infty`$ with a prescribed list of $`n\le C\ln p`$ jumps at each prime. Define

```math
 d_* = \inf_{\Phi(A)\to0}\limsup\frac{\ln |A|}{\ln p}
     = \sup_{Q\ge2}\limsup\frac{\ln Y_Q}{\ln p}.                       \qquad (4)
```

The supremum is over fixed integer digit sizes. The different-summands bound $`Y_Q\le |A|(1+(Q-1)\Phi(A))^n`$ proves one inequality. For the reverse, uniform independent $`Q`$-digit words give a law supported on $`Y_Q`$ points. Shifting the digit at one site costs total variation at most $`1/Q`$. Integrating the escape counts of its positive level sets gives the total variation, and integrating their sizes gives one. Some nonempty level set therefore has size at most $`Y_Q`$ and conductance at most $`1/Q`$. For each successive integer $`Q`$ take a tail of the prime sequence where $`\log_p Y_Q`$ is at most the right side of (4) plus $`1/Q`$. Choosing these tails successively later lets $`Q`$ tend to infinity and proves the equality.

Fix $`d_*<\eta<1`$ and $`M=\lfloor p^\eta\rfloor`$. For every order $`1\le q\le\infty`$,

```math
 \inf_{\substack{|B|=M\\\Phi(B)\to0}}
       \limsup\frac{D_q(B)}{\ln p}=d_* .                                \qquad (5)
```

For the lower bound, put $`1-u=\sqrt{\Phi(B)+1/\ln p}`$ in (3) on the tail where it is less than one. Each fixed $`Q`$ costs $`o(\ln p)`$. Take the limsup and then the supremum in (4). Rényi divergence is nondecreasing in its order by convexity of $`q\mapsto\ln\mathbb E_h W^q`$. When $`\eta<d_*`$ there are no such cuts. At $`\eta=d_*\in(0,1)`$, if such cuts exist, (5) still holds since $`D_\infty(B)\le\ln(M/(1-M/p))`$.

For the matching upper bound take any near-minimizing cut $`A`$ with $`k=o(M)`$. The following construction works uniformly whenever $`k=o(M)`$ and $`M=o(p)`$. Put $`s=(M/p)^{1/3}`$, $`L=\lceil(1+s)M/k\rceil`$. Let $`U_j`$ be the union of the first $`j`$ of $`L`$ independent uniform translates of $`A`$. The expected overlap loss $`Lk-|U_L|`$ is at most $`\binom L2 k^2/p=o(sM)`$, so $`|U_L|\ge M`$ with probability tending to one. Each $`\widehat U_j(h)`$, $`h\ne0`$, has mean zero by translation invariance. Changing one center changes its value by at most $`2k`$. The bounded-differences inequality on its real and imaginary parts, followed by a union bound over $`j\le L`$ and $`h\ne0`$, gives with probability tending to one

```math
       \max_{j\le L,\ h\ne0}|\widehat U_j(h)|\ll \sqrt{Mk\ln(2p)} .
```

Stop when the size first reaches $`M`$ and remove fewer than $`k`$ points. For the resulting $`B`$, the Fourier bound survives. Before trimming, the outgoing boundary is at most the sum of the translate boundaries. Each removed destination adds at most one outgoing edge per jump. Thus

```math
 \Phi(B)\le (1+s+k/M)\Phi(A)+k/M,
 \qquad \exp D_\infty(B)\ll \frac{k\ln(2p)}{1-M/p}.                    \qquad (6)
```

Choose cuts with limsup size exponent arbitrarily close to $`d_*`$ from above and less than $`\eta`$. Formula (6) bounds all the divergences simultaneously, proving (5). The new Fourier control concerns the centered energy, for which the constant term $`M^4/p`$ can be much larger than the quantity being estimated. [Random translates and uncentered energy](how-often-powers-visit-a-fixed-rank-progression-at-every-prime.md)

## A criterion at one size

Fix any $`0<\eta<1`$, any order $`q\in[1,\infty]`$ and any eligibility condition on marks. At $`n\le C\ln p`$ the following two exceptional-prime statements are equivalent.

- For each $`\varepsilon>0`$ some $`\delta>0`$ gives $`O_\varepsilon(X^\varepsilon)`$ primes $`p\le X`$ carrying an eligible mark with $`Y_2\le p^\delta`$.
- For each $`\varepsilon>0`$ some $`\sigma>0`$ gives the same count for primes carrying an eligible mark with a set of exactly $`\lfloor p^\eta\rfloor`$ points satisfying both $`\Phi(B)\le\sigma`$ and $`D_q(B)\le\sigma\ln p`$.

Indeed, (3) at $`Q=2`$ with $`1-u=\sqrt\sigma`$ forces $`\log_pY_2\le\sigma+O_C(\sqrt\sigma)`$ under the second pair of bounds. Conversely, given $`\sigma`$ choose a fixed integer $`v`$ with $`2^{-v}<\sigma/2`$. Binary digit planes give $`Y_{2^v}\le Y_2^v`$. The level-set construction then supplies a set with $`\Phi(A)\le2^{-v}`$ and $`k\le p^{v\delta}`$. Taking $`v\delta<\min(\eta,\sigma)/2`$ in (6) gives the desired exact-size set at every sufficiently large such prime. Both inclusions use the same mark and have uniform thresholds, so they apply to dyadic prime counts as well.

For a concrete sharp size exponent take $`a_i=2^{i-1}`$ and $`n=\lfloor c\log_2p\rfloor`$, with $`0<c<1`$. For each fixed $`Q`$, the integer digit sums fill $`[0,(Q-1)(2^n-1)]`$, which embeds in $`G`$ for all sufficiently large $`p`$. Thus $`d_*=c`$ and (5) has precisely this positive exponent at every $`\eta\in(c,1)`$.

The same example shows that the logarithm of the product bound in (1) can be sharp up to an absolute additive constant. Take $`A=[0,2^m)`$ with $`0\le m<n`$ and $`2^{n+1}<p`$. Direct counting gives $`E(A)/k^2=(2k^2+1)/(3k)`$ and $`e_i=\min(1,2^{i-1-m})`$. The last $`n-m`$ factors in (1) are two, and the sum of the logs of the preceding factors is at most $`2\sum_{i\le m}e_i<2`$. Thus both $`\ln(Y_2 k^2/E(A))`$ and the log product equal $`(n-m)\ln2+O(1)`$, while $`n\Phi(A)=n-m+O(1)`$. Taking $`n-m\to\infty`$ with $`n-m=o(n)`$ shows that the loss of order $`n\Phi(A)`$ can persist even as $`\Phi(A)\to0`$.
