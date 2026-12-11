# From the finite digit law to trigonometric polynomials

This section uses the estimates (E1) and (E2) of the [entropy argument](entropy.md). Write $`e(t)=\exp(2\pi i t)`$. All functions are periodic of period one. Integrals with no measure indicated are over one period with Lebesgue measure. Set
```math
\beta_3=0.2992,\qquad \beta_5=0.0328,\qquad
\beta_3+\beta_5=0.332.
```

## Scores and the conclusion needed

For a base $p$ and length $J$, take a target word $d$ of $J$ digits. Define $C_d(v)$ as the number of positions $1\le i\le J$ for which digits $i,\ldots,J$ after the radix point of $v$ are lexicographically greater than the corresponding target digits. Throughout, digits are obtained by flooring, with zeros after a terminating expansion. Such a comparison ensures the strict inequality of fractional parts beginning at that position, regardless of any later digits on either side.

**Lemma.** Fix $p=3$ or $5$, and arbitrarily small $\xi,\sigma>0$. For a uniform random $d$, with probability $1-o(1)$ as $J\to\infty$, there are real trigonometric polynomials $W,G$ with the following properties. Here $c>0$ is fixed independently of $J,d$ and all implicit constants may depend on the fixed parameters.

* $`W\ge0`$, $`\int W=1`$, $`|G|\le1`$ and $`\int WG\ge\mu-\xi`$ with $\mu$ from (E1).
* For every real $v$ and $`|z|\le c p^{-J}`$, we have $`G(v)\le C_d(v+z)/J`$.

Both $W$ and $WG$ have frequencies of magnitude $O(p^J)$. For either polynomial $F$ and every $R\ge1$,

```math
\sum_{|k|\le R}|\widehat F(k)|\ll \exp(\sigma J)R^{\beta_p}. \tag{C1}
```

The norm in (C1) is local in frequency. A bound for the whole spectrum alone would give too much error at low frequencies.

## One finite word

Fix a small tolerance $\epsilon>0$ to be chosen in terms of $\xi$. We work first with length $N$, alphabet size $M=p^N$ for the whole word, and target word $d$ of length $N$. Let
```math
f_d(v)=\sqrt{M W_d(\lfloor M\{v\}\rfloor)},\qquad
g_d(v)=H_d(\lfloor M\{v\}\rfloor).
```
Thus $`\int|f_d|^2=1`$. The notation $W_d$ and $H_d$ here refers to the word probabilities and scores in the entropy argument.

The probability distribution $`|\widehat f_d(k)|^2`$ on all integer frequencies is
```math
Q_d(k\bmod M)\mathop{\mathrm{sinc}}^2(k/M),\qquad
\mathop{\mathrm{sinc}}(x)=\frac{\sin(\pi x)}{\pi x},\qquad \mathop{\mathrm{sinc}}(0)=1.
```
This follows by integrating on each cell. For a fixed representative $0\le r\lt M$ the weights $`\mathop{\mathrm{sinc}}^2(r/M+\ell)`$ over $\ell\in\mathbb Z$ sum to one by Parseval for $`e((r/M)v)`$ on the unit interval. They are $`O((1+|\ell|)^{-2})`$, so the conditional entropy given the residue is bounded by an absolute constant. By (E2) the mean entropy of the whole distribution is at most $`h_pN+O(1)`$.

Keep only $|k|\le KM$ for a large fixed integer $K$, and normalize the resulting Fourier polynomial to have norm one in $L^2$. Call it $P_d$. The discarded mass is $O(1/K)$ uniformly. Thus $`\|P_d-f_d\|_2\ll K^{-1/2}`$, and the change in the squared modulus has at most twice that norm in $L^1$. Entropy after conditioning on the retained set is at most the original entropy divided by the probability retained, by the entropy chain rule. First choose $K$ sufficiently large and later $N$ sufficiently large. The distribution of coefficients $`\pi_d(k)=|\widehat P_d(k)|^2`$ then satisfies
```math
\mathbb E_d\mathop{\mathrm{Ent}}_p(\pi_d)\le \beta'_p N
\quad\text{for a fixed }h_p\lt\beta'_p\lt\beta_p, \tag{C2}
```
and the $L^1$ change of density can be taken below $\epsilon$.

We also need a lower approximation to $g_d$ that tolerates further changes of the argument. Set it to zero within distance $`2\epsilon/M`$ of each cell endpoint, convolve with the Fejér kernel of order $K'M$ and subtract $\epsilon$. Call the result $B_d$. Take $K'$ so large that the kernel mass at circular distances $`>\epsilon/M`$ is at most $\epsilon$, using the bound $`O(1/(K'M\|v\|_{\mathbb R/\mathbb Z}^2))`$. This choice is independent of $N$. Then

```math
|B_d|\le1,\qquad B_d(v)\le g_d(v+z)\quad(|z|\le\epsilon/M).
```

Indeed a nonzero term from within that kernel radius belongs to the same cell as $v+z$, and the remaining mass is absorbed by the subtraction. Outside strips of width $3\epsilon/M$ the loss from $g_d$ is at most $2\epsilon$. Since $|f_d|^2$ is constant on each cell, the strips have total mass at most $6\epsilon$. It follows from (E1) and the density estimate that
```math
\mathbb E_d\int |P_d|^2 B_d\ge\mu-O(\epsilon+1/N). \tag{C3}
```

## Concatenation and compression

Choose a fixed number $g$ of spare digits so that $`p^g>10(2K+K'+1)`$. We may take $N$ arbitrarily large compared with $g$ since $K,K'$ are fixed first. Put $`D=p^{N+g}`$ and $`m=\lfloor J/(N+g)\rfloor`$. In successive groups of $N+g$ digits use the first $N$ as words $`d_0,\ldots,d_{m-1}`$, leaving the last $g$ unused. Define
```math
P(v)=\prod_{i=0}^{m-1}P_{d_i}(D^iv),\qquad
G(v)=\frac{N}{J}\sum_{i=0}^{m-1} B_{d_i}(D^iv).
```

A strict suffix comparison within a group suffices for the full word comparison. The bound on $B$ therefore gives the lemma's pointwise assertion, for example with $c=\epsilon$. Also $|G|\le1$.

Each frequency of $P$ has a unique expression $`k=\sum_i k_i D^i`$ from its labeled factors. In fact the labels have magnitude at most $KM\lt D/10$, and the largest differing digit dominates all smaller ones. In $|P|^2$ or in $`|P|^2 B_{d_i}(D^iv)`$ the corresponding single-place magnitudes are at most $`(2K+K')M\lt D/10`$. A zero frequency then requires every place to give zero. Thus $`\int |P|^2=1`$, its squared Fourier coefficients have the product distribution of the $\pi_{d_i}$, and
```math
\int |P|^2 G=\frac{N}{J}\sum_i\int |P_{d_i}|^2 B_{d_i}.
```

The right side is at least $\mu-\xi/2$ with probability $1-o(1)$ by (C3) and the law of large numbers, taking $\epsilon$ small enough and then $N$ large enough.

For a random label drawn conditionally from $\pi_{d_i}$ let $`I_i=-\log_p\pi_{d_i}(k_i)`$. With the independent words also random these variables are independent, identically distributed and bounded, since $N$ is now fixed and zero weights are never drawn. By (C2), with probability $1-o(1)$
```math
\sum_{i=0}^{j-1} I_i\le \beta_p j(N+g)+\sigma J/\log p
\qquad(0\le j\le m). \tag{C4}
```

For example, apply Kolmogorov's maximal inequality to the centered variables with threshold $`\sigma J/\log p`$. By Markov's inequality, for all but $o(1)$ of the target words, deleting labels that fail any of (C4) costs $o(1)$ in squared norm. Delete them and renormalize the polynomial in $L^2$ to obtain $P'$. Put $W=|P'|^2$. This changes the density in $L^1$ by $o(1)$ and proves the integral bound for $G$.

For any fixed retained prefix length $j$ there are at most $`e^{\sigma J}D^{\beta_p j}`$ prefixes by (C4), since each has at least the reciprocal of this count bound under the product law. Every interval of length $2R$ meets at most $`O(e^{\sigma J} R^{\beta_p})`$ retained frequencies. Indeed choose $j$ minimal with $D^j\ge R$, capped at $m$. If $j\lt m$, the higher places contribute an integer multiple of $D^j$, with only a bounded number of possibilities for a given interval since the lower places have magnitude below $D^j$. If $j=m$, the prefix count alone suffices. The factor $D^{\beta_p}$ is a constant.

For $W$, sum $`|\widehat P'(k)\widehat P'(l)|`$ over differences $k-l$ in **any** interval of length $2R$. Apply $2|ab|\le |a|^2+|b|^2$ and the preceding local count to both indices. This gives (C1) even on translated intervals. The bound for $WG$ follows by convolution since $G$ has bounded coefficient sum, with the bound allowed to depend on $N,K'$ but independent of $J$. The frequency cutoffs follow from the geometric series. This proves the lemma.
