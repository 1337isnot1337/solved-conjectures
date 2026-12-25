# Counting coordinate excursions at several time scales

**Research draft, 25 December 2026.** Gemini Neon proposed this extension of the excursion count in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/EXCURSIONS.md. OpenAI Codex prepared the note for Cinna Davis. The finite inequalities use the earlier box argument. The planar exponents below require additional hypotheses. Independent review remains open.

Let $`c_s`$ count $`s`$-step nearest-neighbor self-avoiding walks from zero on $`\mathbb Z^d`$, $`d\ge2`$. Write $`\mu`$ for their connective constant. Let $`\lambda_\ell`$ be the growth rate when only returns whose intervening subwalk fits in a translate of $`\{0,\ldots,\ell-1\}^d`$ are forbidden. Let $`b_w`$ be the weak-bridge bound of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/README.md. Use base-two logarithms and set

```math
 w\ge4,\qquad h=\left\lfloor\frac{w-1}{3}\right\rfloor,\qquad
 L=\left\lceil\log_2\left(2(2d)^4w^{3d}\right)\right\rceil .
```

The first two sections of the excursion argument give a deterministic decomposition into $`K`$ pieces. For coordinate $`i`$ the construction uses $`N_i`$ intervals with disjoint edges, each with absolute displacement $`h`$ in that coordinate. We use exactly the following two conclusions, the second summed over walks of length $`n`$ allowed at width $`w`$.

```math
 K-1\le2\sum_i N_i,\qquad
 \sum_\omega b_w^{-n}2^{-L(K(\omega)-1)}\le C_{w,d}.
 \tag{1}
```

## A finite bound

Choose an integer $`U\ge0`$. Put $`S=2^U h`$ and $`s_u=2^{u+1}h`$ for $`0\le u\lt U`$. Let $`\pi_u`$ be the probability that some coordinate has span at least $`\lceil h/2\rceil`$ under the uniform $`s_u`$-step self-avoiding walk. For positive $`\alpha_u`$ define

```math
 M_u=c_{s_u}\left(1+(2^{6d\alpha_u}-1)\pi_u\right),\quad
 \theta=\left(1+\sum_u L/\alpha_u\right)^{-1},\quad
 \theta_u=\theta L/\alpha_u .
```

Then the proposed bound is

```math
 b_w\le\mu\le\lambda_{\max(w,S)}\le
 W=\left(b_w2^{2dL/S}\right)^\theta
       \prod_u M_u^{\theta_u/s_u}.
 \tag{2}
```

Rational choices of the parameters make this a finite algebraic expression. The width in (2) matters. When $`S`$ is large, local exclusion at width $`w`$ alone need not make a block of length $`S`$ self-avoiding.

Take $`n`$ a multiple of $`S`$. At scale $`u`$ divide the edges into successive blocks of length $`s_u`$. Write $`Z_u`$ for the number of these blocks satisfying the span condition. For one coordinate there are at most $`n/S`$ completed intervals of length at least $`S`$. Each shorter completed interval has length in a unique range $`[s_u/2,s_u)`$. It shares edges with at most two successive blocks at that scale. Since its displacement has absolute value $`h`$, at least one such block has span at least $`\lceil h/2\rceil`$ in that coordinate.

A block of length $`s_u`$ can share edges with at most three of these intervals for any one coordinate. If four met it in order, the two interior intervals would fit strictly between its first and last edges, but would need at least $`s_u`$ edges together. Thus

```math
 K-1\le 2dn/S+6d\sum_u Z_u .
```

Substitute this upper bound for $`K-1`$ in the negative exponent in (1). Restrict the sum to walks allowed at width $`\max(w,S)`$. At each scale the translated blocks are self-avoiding, since a return in at most $`S`$ steps has coordinate spans at most $`\lfloor S/2\rfloor`$ and so fits in the permitted cube. The ordered blocks recover the walk. Dropping restrictions between blocks yields

```math
 \sum_\omega 2^{6d\alpha_u Z_u}\le M_u^{n/s_u}.
```

Apply Hölder's inequality to the negative weight with power $`\theta`$ and these positive weights with powers $`\theta_u`$. They sum to one and the exponents involving $`Z_u`$ cancel. The number of allowed walks is at most $`C_{w,d}^{\theta}W^n`$, giving (2). For $`U=0`$ this uses (1) alone.

Writing $`\Delta_s=\log_2(c_s/\mu^s)`$ and subtracting $`\log_2 b_w`$ in (2) gives

```math
 0\le\log_2(W/b_w)\le
 \frac{2dL}{S}
 +\sum_u\frac{L}{\alpha_u s_u}
 \left[\Delta_{s_u}+
 \log_2\left(1+(2^{6d\alpha_u}-1)\pi_u\right)\right].
 \tag{3}
```

Indeed the term $`(1-\theta)\log_2(\mu/b_w)`$ on the right before division is at most $`(1-\theta)\log_2(W/b_w)`$.

## Conditional planar estimates

Suppose the following two inequalities hold for all large $`s`$ with fixed positive constants and for $`r\ge s^\nu`$, where $`0\lt\nu\lt1`$, $`\kappa>0`$, $`\sigma,\tau\ge0`$.

```math
 \Delta_s\le C s^\sigma(\log_2(2s))^\tau,\qquad
 \Pr_s\left(\max_i\mathop{\mathrm{span}}_i\ge r\right)
 \le C\exp\left(-c(r/s^\nu)^\kappa\right).
 \tag{4}
```

Take $`S\le c_0 h^{1/\nu}`$ for a sufficiently small constant $`c_0`$. Choose $`6d\alpha_u`$ as the integer part of $`c(\lceil h/2\rceil/s_u^\nu)^\kappa/\ln 2`$. Decreasing $`c_0`$ makes these integers positive and comparable to $`(h/s_u^\nu)^\kappa`$, with the logarithm involving $`\pi_u`$ bounded. The error in (3) is then at most a constant times

```math
 L/S+L h^{-\kappa}\sum_{u=0}^{U-1}
 s_u^{\nu\kappa+\sigma-1}(\log_2(2s_u))^\tau.
 \tag{5}
```

For example, take the **hypothetical** planar span bound with $`\nu=3/4`$ and $`\kappa=4`$. Both of the following choices make the sum in (5) bounded by a constant times its last term. Round $`S`$ down to the next available dyadic multiple of $`h`$.

* Using the Hammersley–Welsh estimate $`\Delta_s=O(\sqrt s)`$, take $`S\asymp h^{8/7}`$. The two contributions are $`O(L/S)`$ and $`O(L h^{-4}S^{5/2})`$. This gives $`O(w^{-8/7}\log w)`$.
* If also $`c_s/\mu^s\le s^{O(1)}`$, take $`S\asymp h^{4/3}(\log h)^{-1/3}`$. The second contribution becomes $`O(L h^{-4}S^2\log S)`$. This gives $`O(w^{-4/3}(\log w)^{4/3})`$.

Neither example establishes the needed planar span bound.

## A separate sufficient condition using long blocks

For a walk $`\eta`$ let $`G_h(\eta)`$ be the sum over coordinates of the maximum number of edge-disjoint time intervals of span at least $`h`$ in that coordinate. Greedily ending each interval at the first qualifying time works, since moving that end earlier leaves every later interval available.

Split a walk into $`m`$ blocks $`\eta_j`$ of length $`t`$. In each coordinate at most $`m-1`$ completed intervals have a block boundary in their interior. Hence $`K-1\le 2d(m-1)+2\sum_jG_h(\eta_j)`$. Applying the same cancellation directly to self-avoiding walks with powers $`\beta/(\beta+2L)`$ and $`2L/(\beta+2L)`$ gives, for every $`\beta>0`$,

```math
 \log_2(\mu/b_w)
 \le\frac{2dL}{t}+\frac{2L}{\beta t}
 \left(\Delta_t+\log_2\mathbb E_t[2^{\beta G_h}]\right).
```

With $`t=\lceil h^{8/3}\rceil`$, a bound $`\log_2\mathbb E_t[2^{\beta G_h}]=O(t h^{-4/3})`$ for one fixed positive $`\beta`$ would suffice, together with Hammersley–Welsh, for $`O(w^{-4/3}\log w)`$. That exponential moment remains an assumption. These estimates leave the exact value in https://www.erdosproblems.com/528 undetermined.
