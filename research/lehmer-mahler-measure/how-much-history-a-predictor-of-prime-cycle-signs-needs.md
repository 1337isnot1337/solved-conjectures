# How much history a predictor of prime-cycle signs needs

Fix $`C>0`$, $`n=\lceil C\ln p\rceil`$, and $`x\in\mathbb F_p^\times`$ of order $`q`$ with $`\varphi(q)\gg n`$. This includes $`q\ge(\log_2p)^2`$ at large primes. Let $`E`$ be the negative log largest atom of the ordinary sum of independent fair bits times $`1,x,\ldots,x^{n-1}`$. Put $`t=n/E`$. Choose a uniform starting frequency $`h\in\mathbb F_p`$, and record the bits $`Z_i=\mathbf1_{[0,1/2)}(hx^i/p\bmod1)`$. All entropies below use natural logarithms.

At **every** sufficiently large prime with $`t`$ sufficiently large there is a positive integer $`d`$ and constants $`a,c>0`$ depending only on $`C`$ for which

```math
 d\ge \exp\!\big(c t^{1/3}\ln(2+t)\big),\qquad
 d_{\mathrm{TV}}\big(\mathcal L(Z_j,\ldots,Z_{j+m-1}),\mathrm{Unif}(\{0,1\}^m)\big)
 \ll_C e^{-at},\qquad 1\le m\le\min(d,e^{at}).                         \tag{1}
```

The threshold for $`t`$ may depend on the lower bound for $`\varphi(q)/n`$. A consecutive block may start at any $`j\ge0`$. At the same mark a predictor using $`o(n)`$ consecutive past bits has error tending to zero when $`t\to\infty`$. A predictor of the last bit of a block in (1) from all the other bits in that block succeeds with probability at most $`1/2+O_C(e^{-at})`$. The same small advantage bound applies to a predictor that reads **any two** earlier signs in the preceding $`n-1`$ sites, even if the second index depends on the first answer.

For every fixed $`\gamma>0`$ and $`q\ge p^\gamma`$, all these statements hold separately for a uniform start on **each** coset of $`\langle x\rangle`$, with an additional $`O_{C,\gamma}(p^{-c_\gamma})`$ in the total variation and prediction-advantage bounds. The long-history predictor may depend on the coset. The fair-block and two-probe estimates also hold when the starting exponent in a coset is uniform in any interval of length between $`p^\gamma`$ and $`q`$.

## A short block has no bounded Fourier relation

The observed-atom lattice construction supplies a marked nontorsion algebraic unit $`\alpha`$ of degree $`d\ll_C E`$ and $`\ln M(\alpha)\ll_C1/t`$. At its slope cutoff $`w=(\ln2)\ln p/(8E)\gg_C t`$, every modular integral relation of width $`n`$ with Euclidean coefficient norm at most $`e^w`$ vanishes at $`\alpha`$. Indeed such a relation has zero projection onto the high-slope space, and every integral word in the low space is divisible by the marked factor. Its degree is $`o(n)`$ as $`t\to\infty`$, so the order hypothesis excludes a cyclotomic factor. Dobrowolski's bound and Northcott's finiteness theorem give the degree lower bound in (1), decreasing $`c`$. [Observed-atom construction and its projection estimate](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Write $`M=\lfloor e^{4at}\rfloor`$ with $`a`$ chosen small enough that $`M\sqrt m\le e^w`$ throughout (1). For $`m\le d`$, no nonzero polynomial of width $`m`$ and height at most $`M`$ vanishes at $`x`$. Otherwise it would vanish at $`\alpha`$ and have degree below $`d`$. Translating the indices of the block multiplies every evaluation by a nonzero power of $`x`$.

The same assertion holds for a relation on any three distinct sites in a window of length $`n`$, for all sufficiently large $`t`$. Here is the needed coefficient-independent fact. By Smyth's theorem an algebraic unit of sufficiently small positive log measure is reciprocal. A reciprocal unit satisfying $`A+B\alpha^u+C'\alpha^v=0`$ with nonzero rational coefficients and $`0<u<v`$ also satisfies the inverse relation. Multiplying the two identities for $`A+B\alpha^{\pm u}`$ shows that $`\alpha^u+\alpha^{-u}`$ is a rational algebraic integer. Its absolute value is at least three since $`\alpha`$ is nontorsion. Thus $`\mathbb Q(\alpha^u)`$ is real quadratic; the relative norm of $`\alpha`$ to that field is a nontorsion unit, since its $`u`$th power is a positive integer power of $`\alpha^u`$. Its Mahler measure is at most $`M(\alpha)`$ by grouping conjugates, and is at least the golden ratio by the integral trace and norm of a real quadratic unit. A binomial relation would give a rational power of $`\alpha`$, necessarily $`\pm1`$. This excludes every such relation after the same lattice test. [Dobrowolski, proof of Lemma 15](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=26) · [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169)

## Smoothing the sign and counting predictors

For the uniform start put $`\Delta=0`$. For the indicated orbit laws, every nonzero additive Fourier coefficient of the start law is at most $`\Delta\ll_\gamma p^{-c_0(\gamma)}`$ in absolute value. Multiplying the start by any nonzero scalar preserves this estimate. Completion of an interval indicator by its discrete Fourier series, of normalized coefficient one-norm $`O(\ln(2p))`$, thus gives discrepancy from its circular length $`O(1/p+\Delta\ln(2p))`$ on every interval. [Bourgain, Theorem 3.2, with one base](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf#page=5)

Convolve each of the two semicircle indicators on $`\mathbb R/\mathbb Z`$ with the Fejér kernel $`K_M`$ of mass one and degree less than $`M`$. Independently shift each observed phase by a sample from $`K_M`$ before recording its bit. A shift by $`z`$ changes the bit on at most two intervals of total length $`2\|z\|_{\mathbb R/\mathbb Z}`$. The estimate $`K_M(z)\ll\min(M,1/(M\|z\|^2))`$ bounds the chance of changing any of the $`m`$ bits by $`O(m[\ln(2M)/M+1/p+\Delta\ln(2p)])`$.

Each smoothed indicator has constant coefficient $`1/2`$ and Fourier coefficient one-norm $`O(\ln(2M))`$ by the $`O(1/|k|)`$ bound for the semicircle. In the product for any specified bit pattern, the only harmonic tuple giving the zero character of the start is the all-zero tuple, by the preceding relation test. Thus the probability of each smoothed pattern differs from $`2^{-m}`$ by at most $`\Delta(K\ln(2M))^m`$ with absolute $`K`$. Summing over patterns and adding the coupling error proves (1). Indeed $`m\le d\ll_C n/t`$ gives $`m\ln(2K\ln(2M))=O_C(n\ln(2+t)/t)`$, which is less than $`c_0(\gamma)\ln p/2`$ for sufficiently large $`t`$. For uniform starts the harmonic error vanishes identically. The same proof on three sites gives the two-probe conclusion; for an adaptive rule, sum over the four possible answer branches, each using a specified pair. Randomization independent of the sign sequence can be conditioned on throughout.

Let $`H_m=H(Z_0,\ldots,Z_{m-1})`$. A predictor with $`N`$ states, arbitrary initial state correlated with the word, access to previous true bits and fresh independent randomness satisfies, for mean error $`e`$ over $`m`$ steps,

```math
             \ln N\ge H_m-m h_2(e)
               \ge m\big[(1-\varepsilon)\ln2-h_2(e)\big]-h_2(\varepsilon).        \tag{2}
```

Here $`h_2`$ is binary entropy and $`\varepsilon`$ is the total variation from the fair law in (1). The first inequality follows by conditioning on the initial state and random coins: the predictions and error indicators reconstruct the word successively. Concavity bounds the errors' joint entropy by $`m h_2(e)`$. For the second inequality, couple to a fair word with disagreement probability $`\varepsilon`$ and encode the disagreement event and, on disagreement, the entire fair word. Thus even when it can start with information about the future, a predictor of fixed advantage needs exponentially many states in the block length in (1).

## When a longer history predicts the next bit

For a stationary start (uniform on the field or on a whole coset), the half-circle entropy bound gives

```math
 H_n\ll_{C,\gamma} E\ln(2+n/E),\qquad
 \Pr(\text{Bayes error from the last }s\text{ bits})\le \frac{H_n}{2s\ln2},
                \qquad 1\le s\lt n .                                      \tag{3}
```

For the first bound let $`b`$ be the binary dissociated rank and $`Y`$ the binary support size. The carrier-noise proof uses a width-$`Q`$ sine vector with support at most $`Y(Q-1)^b`$. Use the squared moduli of its unitary Fourier coefficients as the law of independent added noise with mean phase distance $`O(1/Q)`$ per site. The noisy start carries at most $`\ln Y+b\ln(Q-1)`$ nats of information about the original start, by Fourier uncertainty, for every start law. At a coset start the bit-flip intervals above add only $`O(1/p+\Delta\ln(2p))`$ to the error bound $`O(1/Q)`$. Take $`Q\asymp(n/b)\ln(2+n/b)`$. The resulting conditional entropy is $`O(b)`$, and $`\ln Y\le b\ln(\mathrm e n/b)`$ by binary Sauer. Finally $`b\ln2\le E`$ by conditioning on the remaining digits. For the second bound the conditional entropy of the next bit decreases with history length by stationarity, so is at most $`H_n/s`$ after $`s`$ past bits, by averaging the first $`s`$ increments. Binary entropy dominates $`2\ln2`$ times Bayes error. In particular $`s=\lceil n\sqrt{\ln(2+t)/t}\rceil=o(n)`$ suffices for vanishing error along $`t\to\infty`$. [Entropy of the half-circle observations](how-one-half-circle-records-binary-power-sum-growth.md) · [Support and energy of the sine vector](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md#a-vector-with-controlled-support-and-translation-energies)

The order assumption for an individual orbit affects the conclusion. At $`n=\lceil\log_2p\rceil`$, fix a large dyad $`X<p\le2X`$ and a prime $`q\asymp(\ln X)^2`$ above $`(\log_2(2X))^2`$. There are $`\gg X/(q\ln X)`$ primes congruent to one modulo $`q`$ in the dyad by Siegel–Walfisz. For $`m=\lfloor(\ln X)/(2\ln3)\rfloor`$, every nonzero signed polynomial $`F`$ of width $`m`$ has nonzero resultant against $`\Phi_q`$ since $`m<q-1`$. Its log absolute value is at most $`(q-1)\ln m`$. Removing all its dyadic prime divisors for all fewer than $`3^m`$ hosts costs $`O(X^{1/2}q\ln m/\ln X)`$ primes. At every remaining prime all order-$`q`$ roots have $`m`$ independent binary sites, so $`E\ge m\ln2\gg n`$. Yet every single coset supplies at most $`q`$ different words and has entropy at most $`\ln q=O(\ln\ln p)`$. [Siegel–Walfisz theorem](https://people.maths.ox.ac.uk/~sanders/tant/notes.pdf#page=21)
