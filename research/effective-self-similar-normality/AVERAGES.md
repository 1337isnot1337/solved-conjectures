# From scale estimates to a rate along the whole orbit

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3491)

This argument uses the [walk estimate](https://github.com/1337isnot1337/solved-conjectures/blob/56b3abd3f2e09556cf66e13e2dc49c98d17c3e4e/research/effective-self-similar-normality/WALK.md) and the [near-lattice estimate](https://github.com/1337isnot1337/solved-conjectures/blob/56b3abd3f2e09556cf66e13e2dc49c98d17c3e4e/research/effective-self-similar-normality/LATTICE.md). The passage from conditional averages on stopped cylinders to pointwise normality goes back to earlier work, in particular [Algom, Rodriguez Hertz and Wang](https://arxiv.org/pdf/2012.06529#page=8). We quantify it allowing long observation delays. The bound for the conditional Fourier terms will hold simultaneously over a real interval of frequencies. This allows us to use the derivative at the sampled point.

## 1. Setting and rate

Let $`\mu`$ be a non-atomic self-similar probability for a finite system on the line,
```math
 \mu=\sum_{i=1}^r w_i (F_i)_*\mu,\qquad F_i(x)=s_i x+t_i,\qquad
 0\lt |s_i|\lt 1,\quad w_i>0,\quad \sum_i w_i=1.
```
Let $`X`$ denote the compact support. Write $`e(u)=\exp(2\pi i u)`$, $`\widehat\mu(t)=\int e(tx)\,d\mu(x)`$ and $`\|u\|=\operatorname{dist}(u,\mathbb Z)`$. Fix $`0\lt\sigma\le1`$ such that
```math
 \mu(I)\le C |I|^\sigma\qquad\text{for every interval }I .
 \tag{1}
```
Such an exponent always exists. Indeed some two words of a common length have images of $`X`$ separated by a positive distance, by coding two distinct points and taking long prefixes. Let $`\rho>0`$ be the minimum absolute slope at this word length and $`p>0`$ the lesser of the two word probabilities. For the maximum interval mass $`M(u)`$ at length $`u`$ smaller than the separation we have $`M(u)\le(1-p)M(u/\rho)`$. Iteration gives (1), decreasing the exponent if necessary.

Write the integer observation base as $`m=B^v`$ with $`v\ge1`$ integral and $`B\ge2`$ an integer that is not a perfect power. Put
```math
 a_i=-\log_B |s_i|,\qquad A=\max_i a_i.
```
Assume at least one $`a_i`$ is irrational. For $`N`$ large set
```math
 \begin{aligned}
 q_*(N)&=\min\{q\in\mathbb N:\ q\ge1,\,
  \max_i\|q a_i\| \lt q B^{-N^{1/4}}\},
 \\ Q_m(N)&=\max\left\{\lfloor c_0\log\log N\rfloor,\,
   \min\{\lfloor N^{\sigma/1000}\rfloor,q_*(N)-1\}\right\}.
 \end{aligned}
 \tag{2}
```
Here $`c_0>0`$ is sufficiently small depending on the system and base. Unsubscripted logarithms are natural. The minimum defining $`q_*(N)`$ exists since the left hand side in its test is at most one half. The minimum tends to infinity by irrationality.

**Proposition.** Fix $`0\lt\alpha\le1`$ and a function $`f`$ of class $`C^{1,\alpha}`$ on a neighborhood of $`X`$. Let $`m_1,\ldots,m_s=m`$ be strictly increasing integers above one and let $`f_1,\ldots,f_{s-1}`$ be fixed Lipschitz functions on $`X`$. Write $`f_s=f`$. For $`\mu`$-almost every $`x`$ with $`f'(x)\ne0`$ we have, simultaneously for all large integers $`N`$ and integer vectors with $`0\lt |h_s|\le \max_j|h_j|\le Q_m(N)^{1/8}`$,
```math
 \left|\frac1N\sum_{n=1}^N e\left(\sum_{j=1}^s h_j m_j^n f_j(x)\right)\right|
 \le C(x) Q_m(N)^{-\sigma/6}.
 \tag{3}
```
Only the largest active base needs the hypothesis here. A single base is allowed.

## 2. Choosing the delay

Put $`Q=Q_m(N)`$. We allow the walk to remain still by adjoining $`F_0(x)=x`$ with weight $`1/2`$ and halving the given weights. The invariant law is unchanged. Let $`I_j`$ be independent indices with these probabilities. Set $`a_0=0`$, $`S_0=0`$, $`S_j=\sum_{l=1}^j a_{I_l}`$, and let $`\mathcal G_j`$ be the information in the first $`j`$ indices. Products in coding order $`F_{I_1}\circ\cdots\circ F_{I_j}`$ have absolute slope $`B^{-S_j}`$. By the strong law, $`S_j/j`$ tends almost surely to a positive constant. The coding limit $`x`$ has law $`\mu`$. Indeed the nested images of $`X`$ shrink to one point almost surely, and starting the product at an independent point of law $`\mu`$ gives that law at each finite step.

Fix a constant $`C_0\ge1`$. For some deterministic integer $`1\le K\le 2N^{1/4}`$ we will prove the following estimate, almost surely for all sufficiently large $`N`$. For any fixed positive integer $`C_1`$ and simultaneously for every
$`C_0^{-1}\le b\le C_0 Q^{1/8}`$,
```math
 \frac1N\sum_{j=1}^{C_1N}
 \sum_{z\in\mathbb Z:\,0\le S_j-z\le A}
 |\widehat\mu(b B^{K+z-S_j})|^2
 \le C Q^{-\sigma/3}.
 \tag{4}
```
The arguments can be intersected over integer $`C_0,C_1`$.

**Using the walk.** If no integer $`1\le q\le Q`$ has $`\max_i\|q a_i\|\le N^{-1/16}`$, take the first case of the [walk lemma](https://github.com/1337isnot1337/solved-conjectures/blob/56b3abd3f2e09556cf66e13e2dc49c98d17c3e4e/research/effective-self-similar-normality/WALK.md). If such an integer exists and $`q_*(N)>Q`$, use nearest integers $`p_i`$ to $`qa_i`$. Then
```math
 B^{-N^{1/4}}\le \max_i |a_i-p_i/q|\le N^{-1/16},
```
and the second case applies. Use $`K,L`$ from the respective case. Thus $`K\le 2N^{1/4}`$ and $`L\le 2N^{1/2}`$.

Write $`Z_j(b)`$ for the inner sum in (4). It is bounded by a constant. For $`j\ge L`$ the walk lemma, applied to the last $`L`$ steps with starting value $`S_{j-L}`$, gives
```math
 \mathbb E[Z_j(b)\mid\mathcal G_{j-L}]\le C Q^{-\sigma/3}.
```
Subtract these expectations. In each residue class of indices modulo $`L`$ the differences are martingale differences. The probability that the absolute value of their combined sum exceeds $`N^{1-1/24}`$ is at most
```math
 C L\exp(-c N^{1-2/24}/L)\le C' N^{1/2}\exp(-c'N^{5/12}).
 \tag{5}
```
Indeed a class with at most $`C N/L`$ entries would have to exceed $`N^{1-1/24}/L`$ in absolute value. Apply Azuma's inequality to each class and sum the bounds.

Each $`Z_j(b)`$ has Lipschitz constant $`O(B^K)`$ as a function of $`b`$ because $`z\le S_j`$ and the support is bounded. A net of mesh at most $`N^{-2} B^{-K}`$ needs only $`\exp(O(N^{1/4}))`$ points. The union bound in (5) remains summable in $`N`$. Borel–Cantelli and interpolation give (4), since the first $`L`$ terms cost $`O(N^{-1/2})`$ after division, and $`N^{-1/24}\le Q^{-\sigma/3}`$.

**Using the lattice.** It remains to handle $`q_*(N)\le Q`$. Then $`q=q_*(N)\le\lfloor c_0\log\log N\rfloor`$ by (2). Nearest integers $`p_i`$ satisfy $`\max_i |a_i-p_i/q|\lt B^{-N^{1/4}}`$. Some $`p_i/q`$ is nonintegral for all sufficiently large $`N`$, because a fixed irrational $`a_i`$ has positive distance from the integers. Put $`H=N^{1/5}`$ and $`K=\lceil 3H/2\rceil`$. For large $`N`$ the error is at most $`B^{-4H}`$ and every tested frequency in (4) lies between $`B^H`$ and $`B^{2H}`$. The [near-lattice estimate](https://github.com/1337isnot1337/solved-conjectures/blob/56b3abd3f2e09556cf66e13e2dc49c98d17c3e4e/research/effective-self-similar-normality/LATTICE.md) gives a bound
```math
 C\exp\{-c\exp(-Cq)\log H\}\le C\exp(-c'\sqrt{\log N})
```
on each Fourier modulus if $`C c_0\le1/2`$. This is enough for (4) on every path.

## 3. Conditioning the orbit

For integer $`t\ge1`$ let $`\tau_t`$ be the first $`j`$ with $`S_j\ge t`$, and put $`\tau_0=0`$. Let $`\mathcal F_t`$ be the sigma field of the stopped prefix. These stopping times are almost surely finite and the fields increase with $`t`$. Write $`G_t`$ for the similarity coded by the prefix and $`r_t`$ for its signed slope. We have
```math
 t\le S_{\tau_t}\le t+A,\qquad
 |r_t|=B^{-S_{\tau_t}} .
```
Given the prefix, the conditional law of $`x`$ is $`(G_t)_*\mu`$, by independence of the tail. This conditioning is on symbols and requires no geometric separation.

For the chosen vector $`h`$ let $`Y_n`$ be the summand in (3). Discard terms with $`n\le \lceil\sqrt N\rceil`$ at a cost $`O(N^{-1/2})`$ in the average. For the remaining terms put $`t_n=vn-K`$, positive for large $`N`$. We claim that almost surely for all large $`N`$ and all tested vectors
```math
 \frac1N\left|\sum_{n>\lceil\sqrt N\rceil}^{N}
 \bigl(Y_n-\mathbb E[Y_n\mid\mathcal F_{t_n}]\bigr)\right|
 \le C N^{-1/24}.
 \tag{6}
```
Set $`D=\lceil4\log_B N\rceil`$. The oscillation of $`Y_n`$ on the stopped cylinder at $`vn+D`$ is $`O(Q^{1/8}B^{-D})`$ since the functions are Lipschitz on $`X`$ and its image there has diameter $`O(B^{-vn-D})`$. So one may replace $`Y_n`$ by its conditional expectation there with an error $`O(N^{-3})`$ per summand. The new differences are bounded, are measurable at $`vn+D`$ and have conditional mean zero at $`vn-K`$. Split indices into residue classes modulo $`K+D+1`$, so that the fine time of the preceding term is no later than the coarse time of the current one. As in (5), Azuma's inequality on real and imaginary parts gives a summable probability bound even after a union bound over all the vectors, whose number grows at most polynomially. This proves (6).

For a realization with $`f'(x)\ne0`$ evaluate the conditional integral at time $`t_n`$ by linearizing $`f`$ about $`x`$. The image $`G_{t_n}(X)`$ contains $`x`$ and has diameter $`O(B^{-vn+K})`$. On this image the phase error from linearization is at most
```math
 C Q^{1/8} B^{-\alpha v n+(1+\alpha)K}.
```
Replacing each lower-base term by its value at $`x`$ costs $`O(Q^{1/8}B^K (m_j/m)^n)`$ in the phase. These errors are $`O(N^{-3})`$ since $`n>\sqrt N`$ and $`K\le 2N^{1/4}`$. Taylor's estimate is valid on short enough segments by compactness and the neighborhood hypothesis. The bound holds for expansion about any point in that image. In particular the expansion point need not be measurable at the stopping time.

Dropping the constant phase and ignoring the sign of the slope, we obtain
```math
 |\mathbb E[Y_n\mid\mathcal F_{t_n}]|
 \le \left|\widehat\mu\!\left(bB^{K+t_n-S_{\tau_{t_n}}}\right)\right|+O(N^{-3}),
 \qquad b=|h_s f'(x)|.
 \tag{7}
```
Choose an integer $`C_0`$ so that $`C_0^{-1}\le |f'(x)|\le C_0`$. By the strong law $`\tau_{vN}\le C_1 N`$ eventually for some fixed integer $`C_1`$. The squared Fourier moduli on the right of (7) are terms in (4) with $`j=\tau_{t_n}`$ and $`z=t_n`$. No pair $`(j,z)`$ is used twice because the $`t_n`$ are distinct. Positivity, (4) and Cauchy–Schwarz give an average of the moduli at most $`C Q^{-\sigma/6}`$. Together with (6) and the discarded terms this proves (3) on a full-probability set of codes restricted to $`f'(x)\ne0`$. The resulting assertion is measurable in $`x`$ alone, so it holds for the stated measure.
