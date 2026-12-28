# Conditional averages at the largest active frequency

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3465)

This is a theorem about powers modulo one. No arithmetic restriction on the bases is needed. We adapt the stopped conditional averages used for the integer-base theorem of [Algom, Rodriguez Hertz and Wang, Theorem 1.4 in the preprint](https://arxiv.org/pdf/2012.06529#page=8). See also [Algom, Sections 2 and 3](https://arxiv.org/pdf/2504.18192v1#page=7) for the martingale argument and stopping times. We work directly with the oscillatory functions at each time. This allows real bases, different changes of variables and several growth rates in one character.

## Statement

Let $`\mu`$ be a non-atomic probability on the line satisfying
```math
 \mu=\sum_{j=1}^M p_j (S_j)_*\mu,\qquad
 S_j(u)=r_j u+t_j,\qquad 0\lt |r_j|\lt1,\quad p_j>0,\quad\sum_j p_j=1 .
```
Its support $`K`$ is compact. Put $`e(t)=\exp(2\pi\mathrm i t)`$ and $`\widehat\mu(t)=\int e(tu)\,d\mu(u)`$. The Rajchman condition means $`\widehat\mu(t)\to0`$ as $`|t|\to\infty`$.

Fix real numbers $`1\lt b_1\lt\cdots\lt b_s=b`$ and real constants $`c_1,\ldots,c_s`$ with $`c_s\ne0`$. Let $`f_i`$ be real $`C^1`$ functions on a neighborhood of $`K`$, with $`f_s'(x)\ne0`$ at $`\mu`$-almost every $`x`$. Suppose that either

* $`\mu`$ is Rajchman, or
* at least one $`-\log_b |r_j|`$ is irrational.

Then for $`\mu`$-almost every $`x`$,
```math
 \lim_{N\to\infty}\frac1N\sum_{n=1}^N
 e\left(\sum_{i=1}^s c_i b_i^n f_i(x)\right)=0. \tag{1}
```
The exceptional set may depend on all the prescribed data. Only the fastest base in (1) enters the hypotheses. No disjointness of the images of the maps is required.

## The two conditional averages

Use independent letters $`J_1,J_2,\ldots`$ of law $`(p_j)`$. The coded point $`X=\lim_{m\to\infty}S_{J_1}\circ\cdots\circ S_{J_{m}}(0)`$ has law $`\mu`$. This follows by contraction, or by starting with an independent variable of law $`\mu`$ in place of zero and iterating the measure identity. The attractor is bounded since all ratios have modulus bounded by a constant strictly below one.

Write $`\ell_j=-\log_b |r_j|`$, $`L=\max_j\ell_j`$ and
```math
 R_0=0,\qquad R_m=\sum_{a=1}^m\ell_{J_a},\qquad
 \tau(t)=\min\{m:R_m\ge t\},\qquad U_t=R_{\tau(t)}-t
```
for $`t\ge0`$. Thus $`0\le U_t\le L`$. The stopped prefix generates a sigma field $`\mathcal F_t`$ increasing in $`t`$. Conditional on that prefix, the law of $`X`$ is the image of $`\mu`$ under the prefix map $`u\mapsto d_t+q_t u`$, with $`|q_t|=b^{-t-U_t}`$. Indeed the stopping condition is determined by the finite prefix, leaving the remaining letters independent. This is a conditioning on codes even when a point has many addresses.

Denote by $`Z_n`$ the summand in (1) at $`X`$. Fix a positive integer $`h`$ and ignore $`n\le h`$. Since the diameter of the image of $`K`$ after stopping at $`n+h`$ is at most $`b^{-n-h}\mathrm{diam}(K)`$, we have
```math
 |Z_n-\mathbb E(Z_n\mid\mathcal F_{n+h})|\le C b^{-h}. \tag{2}
```
Here and below the first finitely many terms can be discarded. Derivatives are uniformly bounded on a closed neighborhood of $`K`$ inside the domains, and for close points the whole segment lies in this neighborhood. The constant in (2) is independent of $`h`$.

The differences
```math
 \mathbb E(Z_n\mid\mathcal F_{n+h})-\mathbb E(Z_n\mid\mathcal F_{n-h})
```
are bounded martingale differences along each residue class modulo $`2h`$, since the fine field at the preceding index is the current coarse field. Their averages vanish almost surely. For clarity, for any bounded sequence of martingale differences $`D_k`$, the martingale $`\sum_{k\le m}D_k/k`$ is bounded in $`L^2`$ by orthogonality and so converges almost surely. Kronecker's lemma gives the asserted averaging rule, also for complex variables. We may use it simultaneously for all positive integer $`h`$.

Fix a sampled point $`X=x`$ on such a path. In the coarse conditional integral every argument $`z=d_{n-h}+q_{n-h}u`$ with $`u\in K`$ is within $`C b^{h-n}`$ of $`x`$. For each fixed $`h`$ the change of the slower terms in the phase on replacing $`z`$ by $`x`$ is bounded by
```math
 C b^h\sum_{i\lt s}(b_i/b)^n=o(1).
```
In the fastest term use the affine approximation at $`x`$. The error in the phase is at most $`C b^h\omega(C b^{h-n})=o(1)`$, where $`\omega`$ is a modulus of continuity of $`f_s'`$ on the closed neighborhood. Integrating the resulting exponential in $`u`$ and discarding the constant phase gives
```math
 \left|\mathbb E(Z_n\mid\mathcal F_{n-h})\right|
 \le \left|\widehat\mu\left(A b^{h-U_{n-h}}\right)\right|+o(1),
 \qquad A=|c_s f_s'(x)|>0. \tag{3}
```
The sign of $`q_{n-h}`$ is immaterial to the modulus. The expansion point in this estimate need not be measurable in the coarse field. We evaluated the conditional integral for the given prefix and estimated it at one point in its image.

By (2), (3) and the averaging rule, almost surely for every positive integer $`h`$,
```math
 \limsup_N\left|\frac1N\sum_{n=1}^N Z_n\right|
 \le C b^{-h}+
 \limsup_N\frac1N\sum_{k=1}^N\left|\widehat\mu(A b^{h-U_k})\right| . \tag{4}
```
If $`\mu`$ is Rajchman, the last term tends to zero as $`h\to\infty`$ since the arguments are at least $`A b^{h-L}`$. This proves the first case without any rate of decay.

## The overshoot distribution

Suppose now that some $`\ell_j`$ is irrational. Almost surely the empirical law of $`U_k`$ at integer levels $`k=1,2,\ldots`$ converges weakly to
```math
 \frac{\sum_j p_j\mathbf{1}_{[0,\ell_j]}(u)}{\sum_j p_j\ell_j}\,du. \tag{5}
```
Here one irrational step suffices, even if all the differences of step lengths are integers.

For a nonzero integer $`a`$ put $`V_m=e(aR_m)`$ and $`\gamma=\sum_j p_j e(a\ell_j)`$. Then $`V_{m+1}-\gamma V_m`$ is a bounded martingale difference for the letter filtration. Since $`\gamma\ne1`$, averaging and comparing the two shifted sums gives average zero for $`V_m`$. This argument includes $`|\gamma|=1`$. By the character criterion $`R_m\bmod 1`$ is equidistributed. Applying the same averaging rule to $`V_m(\mathbf{1}_{J_{m+1}=j}-p_j)`$, now including $`a=0`$, shows that $`(R_m\bmod 1,J_{m+1})`$ equidistributes for uniform measure times the letter law.

Group the levels by $`R_m\lt k\le R_{m+1}`$. For a continuous test $`g`$ on $`[0,L]`$, the sum of $`g(U_k)`$ in such a group, at $`v=\{R_m\}`$ and $`j=J_{m+1}`$, is
```math
 H_j(v)=\sum_{\substack{z\in\mathbb Z\\ v\lt z\le v+\ell_j}}
                 g(v+\ell_j-z).
```
It is bounded and piecewise continuous. Its integral over $`0\le v\lt1`$ is $`\int_0^{\ell_j}g(u)\,du`$ by translating the successive intervals. The choice of endpoints counts exact hits once. The first $`M`$ groups contain $`\lfloor R_M\rfloor`$ levels and $`R_M/M\to\sum_j p_j\ell_j`$ by the strong law. An incomplete last group contributes at most $`(1+L)\|g\|_\infty`$. This proves (5). Equidistribution on the marked circle works for all these tests on one full-probability event, so in particular we may now use the value $`A`$ on the sampled path.

## Averaging the Fourier transform

For an atomless probability,
```math
 \frac1T\int_0^T|\widehat\mu(t)|^2\,dt\longrightarrow0.
```
Indeed expand the square and integrate first in $`t`$. The mean of $`e(t(x-y))`$ tends to zero off the diagonal, which has measure zero for $`\mu\otimes\mu`$. Apply dominated convergence.

For each $`h`$ the last time average in (4) thus has a limit by (5). The density in (5) is bounded. After the substitution $`t=A b^{h-u}`$, with $`T=A b^h`$, that limit is bounded by
```math
 C\int_{T b^{-L}}^T|\widehat\mu(t)|\,\frac{dt}{t}
 \le C b^L\left(\frac1T\int_0^T|\widehat\mu(t)|^2\,dt\right)^{1/2}.
```
This tends to zero as $`h\to\infty`$, proving (1) also in the second case. Since the conclusion depends only on $`X`$, the result on codes gives precisely the required almost-everywhere assertion for $`\mu`$.

## Further consequence in the Rajchman case

For a fixed sequence of nonzero real frequencies $`\lambda_n`$ with $`|\lambda_{n+1}|/|\lambda_n|\ge b>1`$, the values $`\lambda_n f(x)`$ are uniformly distributed modulo one for $`\mu`$-almost every $`x`$ if $`f`$ is $`C^1`$ as above with $`f'\ne0`$ almost everywhere for $`\mu`$. Indeed, for each nonzero integer character replace the time $`n`$ in the stopping levels by $`t_n=\log_b|\lambda_n|`$. The inequality $`t_{n+2h}-h\ge t_n+h`$ still makes the differences martingale differences by the tower property. The same diameter, linearization and Rajchman bounds apply with $`t_n`$ in place of $`n`$. Intersect the full-measure sets for the countably many characters.
