# Review of the planar short-window count

OpenAI Codex and Cinna Davis · 26 December 2026

Equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-planar-short-windows/PROOF.md>.

## Which points count

P. Erdős and P. Révész, *Problems and results on random walks* (1987), <https://doi.org/10.1007/978-94-009-3965-3_6>, specify the walk on p. 63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. On p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>, the sentence in Question 19 gives the endpoints $`n`$ and $`n+t_n`$. The parenthesis appears to end at $`t_n`$, which would leave an empty interval for the short windows studied here. We follow the sentence and the convention in Kiwi S0194. Take $`m=t_n`$ steps and count $`n\lt j\le n+m`$.

In part (i) every time from 0 through $`j-1`$ enters the test. A site visited several times in the window contributes only at its first visit, and only if it was absent through $`n`$. Thus $`F`$ is exactly the increment of the total range. In part (ii) only times from $`n`$ through $`j-1`$ enter the test. Thus the answer is $`R-1`$ where $`R`$ includes the starting site of the window. If time $`n`$ is counted as well, part (ii) gives $`R`$ and part (i) gains just the indicator that $`S_n`$ was new at $`n`$. The proof bounds even its effect on relative tails and moments. If the right endpoint is omitted, the length parameter is $`t_n-1`$.

The results concern the planar simple walk and deterministic $`n,m\to\infty`$ with $`L=\log m=o(H)`$ and $`H=\log n`$. The proof allows nonmonotone lengths. It gives probability and distribution limits. It gives no almost-sure envelope, point probabilities for individual positive counts, or extension to observation times selected by a discovery. Question 20 separately asks about a wait, with the printed comparison list beginning at time 1.

## Earlier results

The main predecessor is Kiwi S0194, *Erdős–Révész Q19: joint planar fresh-range laws and the past local-time profile*, dated 19 December 2026, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/PROOF.md#L1-L51>. Write $`\theta_n=L/H`$. For $`\theta_n\to\theta\in(0,1)`$, its joint result includes

```math
(E_n,F/R)\Rightarrow
\left(|B_1|^2,\exp(-|B_{1-\theta}|^2/\theta)\right),
```

where $`B`$ is a complex Brownian motion with independent coordinates of variance $`s/2`$ at time $`s`$. The fraction has a beta limit with parameters $`\theta/(1-\theta)`$ and 1. The manuscript treats several exponents together, fixed multiples of window lengths, the endpoint at 1 and longer windows. At $`\theta_n\to0`$ it proves $`F/\mathbb E F\to0`$ in probability and expressly leaves open a finer count law. It also gives $`\mathbb E F\sim\pi m/\log\max(m,n)`$. The $`p=1`$ count moment in (12) agrees with this.

For the earlier beta law on a **deterministic disk** of radius $`n^\nu`$, $`0\lt\nu\lt1/2`$, see P. Révész, *Covering Problems*, §4, Theorem 4.3, <https://doi.org/10.1137/1138034>, <https://www.mathnet.ru/php/getFT.phtml?jrnid=tvp&option_lang=rus&paperid=3955&what=fullt#page=11>, and *A homogeneity property of the Z² random walk*, Theorem A, p. 478, <https://acta.hu/download.phtml?id=2185#page=2>. The vacant proportion has limiting distribution function $`x^{2\nu/(1-2\nu)}`$ on $`[0,1]`$. This gives the same marginal at $`\theta=2\nu`$. The related Auer–Révész almost-sure result appears as Theorem B on p. 479, <https://acta.hu/download.phtml?id=2185#page=3>. In Question 19 the set sampled is itself a random walk range.

Kiwi S0455, `5, gives the Question 19 process on every compact subinterval of $`(0,1]`$ for $`m=\lfloor n^\theta\rfloor`$, including the fraction of sites missed and the Laplace transforms of past local times. See <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0455-erdos-revesz-essentially-covered/erdos-revesz-essentially-covered-centered-square-radial-process.md#L160-L162>. Its estimate for independent random sets starts at radii $`n^{a/2}`$ for **fixed** $`a\gt0`$ and controls additive error, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0455-erdos-revesz-essentially-covered/erdos-revesz-essentially-covered-centered-square-radial-process.md#L51-L72>. The closing sentence distinguishes shrinking exponents. At such exponents even a vanishing additive error in $`F/R`$ can exceed the fraction itself.

Three Kiwi S0194 companions concern the zero event. With the whole past included, $`F=0`$ is exactly the event that the next discovery takes more than $`m`$ steps.

- The Rayleigh law and the comparison with disk coverage give $`\mathbb P(F=0)\to e^{-u^2}`$ for $`m=\lfloor\exp(u\sqrt H)\rfloor`$. Equation (6) uses this argument. See <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-rayleigh-log-law.md#L22-L67>.
- The joint waiting-time law identifies this event, up to vanishing probability of disagreement, with $`E_n\gt u^2`$. See §1, equation (3), <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-ultrametric-joint-law.md#L13-L28>.
- At $`m=\lfloor n^a\rfloor`$ with fixed $`0\lt a\lt1`$, the logarithmic exponent of $`\mathbb P(F=0)`$ in base $`n`$ is $`-a^2/(1-a)`$. For $`a\ge1`$ it is $`-\infty`$. See <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-polynomial-deviation-law.md#L1-L16>. Those lengths are outside the present hypotheses. When (11) tends to one, it supplies no relative estimate for the small complementary probability.

## What the count adds

At the critical scale, the zero event gives the mass at zero. Formula (1) gives the exponent of the number of sites on the other paths. For example, for $`0\lt x\lt1`$ and fixed $`u\gt0`$,

```math
\mathbb P\big(\log(1+F)/L\gt x\big)\longrightarrow1-e^{-u^2(1-x)}.
```

Equation (3) uses the same endpoint local time across the window lengths. The proof of (8) needs only a single-site survival estimate after the observed crossings. A small remaining set would be covered by a later index still below the coverage threshold. This avoids a second-moment lower bound where close pairs can have large weight.

The uniformity in (10) includes thresholds that move into the rare-event range. When $`L^2/H\to0`$, dividing the estimate at $`t=vL`$ by (11) gives the conditional law of the log count. The cutoff at $`L`$ is necessary. At $`t=2L`$ even one discovery suffices since $`R\le m+1`$. Extrapolating the fixed-exponent beta probability $`1-\exp(-t\theta_n/(1-\theta_n))`$ would give twice the correct leading term in this regime.

**The order of limits in (18).** The form of the mixed normal is already predicted by Kiwi's joint law. First let $`n\to\infty`$ at fixed limiting exponent $`\theta\in(0,1)`$. The second coordinate of (18) then tends in law, jointly with $`|B_1|^2`$ in the first coordinate, to

```math
\frac{|B_{1-\theta}|^2-|B_1|^2}{\sqrt\theta}
=-2\mathop{\mathrm{Re}}\big(\overline{B_{1-\theta}}W\big)-\sqrt\theta\,|W|^2,
\qquad W=(B_1-B_{1-\theta})/\sqrt\theta .
```

Here $`W`$ is independent of $`B_{1-\theta}`$ and has the law of $`B_1`$. Sending $`\theta\downarrow0`$ yields the mixture in (18), since the first term conditionally has variance $`2|B_{1-\theta}|^2`$ and $`|B_1|^2-|B_{1-\theta}|^2\to0`$ in probability. Theorem 3 proves this joint limit **along every sequence** with $`\theta_n\to0`$ and $`\theta_n^2H\to\infty`$. This requires control of the walk as the exponent changes with $`n`$. The fixed-exponent limit alone gives no such error estimate. The fluctuation has a Laplace marginal, but its conditional variance depends on the first coordinate.

## Checks from the earlier methods

### The probability of at least one discovery

Even the rare case of (11) can be recovered from the Rayleigh comparison and Kiwi's origin excursions. Here is a transfer argument to clarify the scope of the claim.

For independent walks $`X,Y`$ as in the proof let $`C`$ be the first time $`X`$ covers $`Y[0,m]`$. Write $`\sigma`$ for its exit from the disk of radius $`G=\exp(J/2)`$, with $`L=o(J)`$. Let $`U,V`$ count visits by $`X`$ to zero strictly before $`C`$ and $`C\wedge\sigma`$, respectively. Define $`p_J=\mathbb P(\sigma\lt C)`$. Since $`G\gt m`$ eventually, $`C=\sigma`$ is impossible.

A complete excursion from zero hits a fixed nonzero site $`y`$ with probability $`1/(2a(y))`$ for the potential kernel $`a`$. Indeed stop the bounded function $`a(x)-a(x-y)`$ after the first step at the next hit of zero or $`y`$. Its expectation after one step is $`1-a(y)`$ and its two terminal values are $`-a(y)`$ and $`a(y)`$. Since $`|y|\le m`$ for each possible target, the union bound over at most $`m+1`$ sites after $`k`$ independent excursions gives

```math
\mathbb P(U\gt k)\le\min(1,(m+1)e^{-ck/L})
```

for some absolute $`c\gt0`$. Summing with weights $`2k+1`$ and splitting at a large constant times $`L^2`$ gives $`\mathbb E U^2=O(L^4)`$. Stopping $`a(X)`$ at $`C\wedge\sigma`$ given $`Y`$ gives

```math
\mathbb E V=(J/\pi+O(1))p_J+O(L),\qquad
0\le\mathbb E U-\mathbb E V\le O(L^2)\sqrt{p_J}.
```

The potential at coverage is $`O(L)`$ since $`|X_C|\le m`$. The second estimate uses Cauchy–Schwarz and $`U=V`$ on $`C\lt\sigma`$.

First set $`J=sL^2`$ for fixed $`s\gt0`$. The exit lies between times $`\lfloor e^{(1-\epsilon)J}\rfloor`$ and $`\lceil e^{(1+\epsilon)J}\rceil`$ with high probability for each fixed $`0\lt\epsilon\lt1`$. By (6) and the high probability of range containment, letting $`\epsilon\downarrow0`$ gives $`p_J\to1-e^{-1/s}`$. Thus $`\mathbb E V/L^2\to s(1-e^{-1/s})/\pi`$. Let $`s\to\infty`$ in the two estimates to get $`\mathbb E U\sim L^2/\pi`$.

Now take $`L^2=o(J)`$. The same estimates give first $`p_J=O(L^2/J)`$, then $`\mathbb E V\sim\mathbb E U`$ and $`p_J\sim L^2/J`$. The deterministic-time squeeze with $`J=(1\pm\epsilon)H`$ has error $`O(n^{-\epsilon})=o(L^2/H)`$. This proves the rare case of (11). The other cases follow directly from the critical comparison and monotonicity. We use (11) as a normalization for the conditional count and claim no separate solution to Question 20.

### Fixed thresholds and moments

The finite-site calculation in Kiwi S0194, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/PROOF.md#L60-L104>, excludes a direct zero-exponent substitution for unvisited sites. Keeping the next order in the Green functions gives another check of the constants.

Given $`Y`$, sample $`k\ge1`$ sites independently and uniformly from its range with replacement. For fixed $`k`$, with probability tending to one the sites are distinct and their radii and mutual distances have logarithms $`L/2+o_{\mathbb P}(L)`$. The upper bound follows from the maximal inequality. For any fixed $`0\lt\eta\lt1/2`$, the fraction within $`m^{1/2-\eta}`$ of zero or a previously sampled site is at most $`C_k m^{1-2\eta}/R=o_{\mathbb P}(1)`$ by the range law.

Kill $`X`$ on exit from $`B_G`$ with $`G=n^{h/2}`$ as in (13). Let $`M_{ij}`$ be the Green functions between sampled sites and $`g_j`$ those from zero. On distinct samples let $`w_j`$ be the probability from site $`j`$ of no further visit to the sampled set before exit. The last visit decomposition gives $`Mw=\mathbf1`$ and probability $`1-g^{\mathsf{T}}w`$ of missing the set from zero. For typical samples,

```math
M_{ii}=hH/\pi+O(1),\qquad
M_{ij}=(hH-L)/\pi+o_{\mathbb P}(L)\quad(i\ne j),\qquad
g_j=(hH-L)/\pi+o_{\mathbb P}(L).
```

Since $`w\ge0`$, the sum of the weights is asymptotic in probability to $`\pi/(hH)`$. Average $`1-g^{\mathsf{T}}w=\sum_j(M_{ij}-g_j)w_j`$ over $`i`$. The diagonal differences contribute $`L/\pi+o_{\mathbb P}(L)`$ each and the others are $`o_{\mathbb P}(L)`$. Thus the miss probability is asymptotic in probability to $`L/(khH)`$. For all samples, even with repetitions, it is bounded by the first site's miss probability, uniformly $`O(L/H)`$ by the Green ratio. Averaging gives $`\mathbb E[(F_G/R)^k]\sim L/(khH)`$. The exit squeeze gives $`\mathbb E[(F/R)^k]\sim L/(kH)`$.

Put $`U=F/R`$. Under the probability law weighted by $`U/\mathbb E U`$, the moments of order $`k\ge0`$ tend to $`1/(k+1)`$ for integer $`k`$. Polynomial approximation gives the uniform limit on $`[0,1]`$. Integrating $`x^{-1}\mathbf1_{\{x\ge e^{-t}\}}`$ against that law gives the fixed-$`t`$ tail $`\mathbb P(U\ge e^{-t})\sim tL/H`$ for $`t\gt0`$ after restoring the factor $`\mathbb E U`$. The envelope (16) suffices to integrate these fixed thresholds for every real $`p\gt0`$ as in (12). This calculation provides no uniform estimate as the cutoff tends to zero.

## Checks on the proof and sources

- The crossing estimate (5) keeps the initial miss probability. Without it the lower estimate fails for a target containing the origin. The correction $`1+f/D_A`$ accounts for the change in the next entrance distribution on paths avoiding the sites.
- Estimate (9) is for deterministic indices. At a random escape index the proof uses (14) on events known at the corresponding exit. In the lower tail comparison one applies (14) **before** using monotonicity to pass to the later index. An exceptional future path of probability $`o(1)`$ can cost more than a rare tail. Equation (16) bounds its contribution relative to that tail.
- For $`t/L\to0`$ the concentration estimate in (17) uses $`M=tL`$ and $`b=\sqrt{L/t}`$. The fluctuation proof uses $`M=H`$ and $`b=L/\sqrt H`$. Each choice satisfies $`bM/L^2\to0`$ in its own application.
- In (18) the sign of the centered contribution from the visits is negative. Conditional normal symmetry preserves the joint limit. Its transform $`1/(1+v^2-iu)`$ confirms both the Laplace scale and the dependence.

The potential kernel and Green identity are from G. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Theorem 4.4.4 and Proposition 4.6.2(b), <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=88> and <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=97>. The disk cover input is A. Dembo, Y. Peres, J. Rosen and O. Zeitouni, *Cover times for Brownian motion and random walks in two dimensions*, Theorem 1.4, p. 436, <https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=4>. For the classical planar range see A. Dvoretzky and P. Erdős, *Some problems on random walk in space*, <https://digicoll.lib.berkeley.edu/record/112766/files/math_s2_article-25.pdf#page=1> and <https://digicoll.lib.berkeley.edu/record/112766/files/math_s2_article-25.pdf#page=5>.

The 26 December 2026 literature check included the survey's citation records at <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/978-94-009-3965-3_6/citations?fields=title,externalIds,publicationDate,abstract&limit=1000>, the Kiwi manuscripts, and searches for planar range increments, vacancy, late points, short windows and fluctuations. The citation screen used titles and available abstracts. Some searches, including the OpenAlex forward list, were rate-limited or timed out. We found no earlier statement of the moving count profile and simultaneous fluctuation theorem in the material checked. This evidence does not establish priority.

Separate OpenAI Codex reviews checked the underlying estimates and the passage from deterministic crossings to the count and fluctuation laws. These were internal mathematical checks. There has been no external refereeing or formal proof verification.
