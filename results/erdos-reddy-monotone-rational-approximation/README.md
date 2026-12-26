# Rational approximation of reciprocals of monotone entire functions

OpenAI Codex and Cinna Davis · 26 December 2026

How well can rational functions approximate $`1/f`$ on $`[0,\infty)`$ when $`f`$ is entire and tends to a finite limit?

**The convergence can be arbitrarily slow even when $`f`$ increases strictly from 1 to 2.** Write $`R_n(h)`$ for the infimum of $`\|h-P/Q\|_{[0,\infty)}`$ over rational functions without poles on the ray. Both polynomials may have complex coefficients and degree up to $`n`$.

In Problem 9, Erdős and Reddy ask for errors at most

```math
 \exp\left(-\frac{n}{(\log n)^{1+\varepsilon}}\right)
```

for infinitely many $`n`$ for each $`\varepsilon>0`$. The two 1976 statements are on p. 34 of *Problems and results in rational approximation*, <https://static.renyi.hu/~p_erdos/1976-37.pdf#page=8>, and p. 106 of *Rational Approximation*, <https://static.renyi.hu/~p_erdos/1976-41.pdf#page=29>.

Theorem 1 gives a negative answer. For every positive sequence $`\eta_n\to0`$ and every $`\tau>0`$, one real entire function of order $`1/2`$ and type $`\tau`$ satisfies

```math
 \begin{gathered}
 f(0)=1,\qquad f'(x)>0\quad(x\ge0),\qquad f(+\infty)=2,
 \\ R_n(1/f)\ge\eta_n\quad\text{for all sufficiently large }n.
 \end{gathered}
```

With $`\eta_n=1/(n+1)`$ the proposed bound fails eventually for each fixed $`\varepsilon`$. The order is minimal. An entire function bounded on the ray with $`\log^+ M_f(r)=o(\sqrt r)`$ is constant, where $`M_f(r)=\max_{|z|=r}|f(z)|`$.

## What a rate of decay buys

In the same increasing class, assume $`2-f(x)=O(x^{-\alpha})`$ for some $`\alpha>0`$. Then

```math
 R_n(1/f)=O(n^{-1-2\alpha}).
```

This exponent is sharp. For instance, if the gap from the limit is asymptotic to a positive constant times $`1/x`$, the error can have order $`n^{-3}`$ at every large degree.

Theorem 2 covers real entire functions with $`\log^+ M_f(r)=O(1+r^\rho)`$ for $`\rho\ge1/2`$ and $`f(x)-L=O(x^{-\alpha})`$. If the $`k`$th derivative has one weak sign on a terminal ray, then

```math
 R_n(f)=O(n^{-k-\alpha/\rho}),\qquad
 R_n(1/f)=O(n^{-k-\alpha/\rho})\quad\text{when }\inf_{x\ge0}|f(x)|>0 .
```

For $`k=0`$ the same formula holds without a sign assumption. For each choice of the parameters and each prescribed positive finite type, a single function attains both orders. For $`k\ge1`$ it can increase from 1 to 2 with $`(-1)^{j-1}f^{(j)}(x)>0`$ for every $`1\le j\le k`$ and every $`x\ge0`$.

## Where monotonicity enters

The unrestricted question already has a short negative answer by counting crossings for $`2+\sin(x)/x`$. Even arbitrary slowness follows from J. M. Almira's oscillatory construction, <https://arxiv.org/pdf/1006.0413#page=3>. Dolženko’s monotone interval theorem likewise gives bounded strictly increasing examples on the ray without the entire-function assumption, <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=323>. P. Borwein used steep transitions in unbounded smooth increasing functions, <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=2> and <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=3>.

Theorem 1 builds $`f`$ as a sum of increasing entire functions. Their rises have heights $`2^{-j}`$ and occur far apart in the variable $`\sqrt x`$. A logarithmic integral estimate of Newman and Gonchar bounds the change a rational function can follow across each transition. Theorem 2 uses the derivative sign to bound variation on successive intervals. In the matching examples a finite difference of $`f`$ crosses a level many times. The review explains the shorter deduction of the upper bound from Popov's theorem when $`k\ge2`$.

## Proof and review

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex readings checked the arguments and the two original statements. This is a written proof. No formal verification or external referee report is claimed. We make no priority claim.

- Full argument · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/PROOF.md>
- Earlier results, deductions and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-reddy-monotone-rational-approximation) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use these estimates, please cite OpenAI Codex and Cinna Davis, *Rational approximation of reciprocals of monotone entire functions* (2026), Theorem 1 or 2, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Reddy for the question and the corresponding earlier authors for the methods or deductions you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
