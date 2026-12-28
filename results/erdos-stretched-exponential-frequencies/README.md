# A Gaussian limit for stretched exponential frequencies

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`m_k=\lfloor c^{k^\alpha}\rfloor`$ with $`c>1`$ and $`\alpha>0`$. For which exponents do the normalized trigonometric sums have a standard normal limit?

**Every positive exponent works.** If $`x`$ is uniform on $`[0,1)`$, then

```math
\frac{1}{\sqrt N}\sum_{k=1}^N
\big(\cos(2\pi m_k x)+\sin(2\pi m_k x)\big)
\ \Longrightarrow\ \mathcal N(0,1).
```

P. Erdős proposed the base $`e`$ in 1962, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=6>, and the general base in 1964, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=4>. We use the variance normalization. The two papers have different discrepancies in the printed scales. The review gives the limiting laws for the literal readings. The separate 1962 question about signed representations of every order is outside this result.

More generally, let $`m_k`$ be any integers with $`|m_k-c^{k^\alpha}|\le Ck^A`$ for fixed $`A,C\ge0`$. For arbitrary fixed real phases $`\theta_k`$ and normalized Lebesgue measure on any positive-measure Borel subset of $`[0,1)`$,

```math
\sqrt{\frac2N}\sum_{k=1}^N\cos(2\pi m_kx+\theta_k)
\ \Longrightarrow\ \mathcal N(0,1).
```

The choice $`\theta_k=-\pi/4`$ gives the first display for the integer parts. Zero phases give the cosine sum divided by $`\sqrt{N/2}`$.

## Why small exponents work

T. Murai proved a criterion using signed relations among four frequencies. His corollary covers powers near $`1/2`$ and permits polynomial errors, <https://doi.org/10.1017/S0027763000019954>. For the base $`e`$, C. Aistleitner, I. Berkes and R. Tichy credit Murai with the range $`\alpha>4/9`$ and describe the smaller powers as open in their 2024 survey, <https://tugraz.elsevierpure.com/ws/portalfiles/portal/86436101/2301.05561v3.pdf#page=26>.

For small exponents, many frequencies can lie between $`T`$ and $`3T`$. The issue is how often pairs in the sequence can have the same sum or difference.

On the increasing tail, for each $`\varepsilon>0`$ we bound the number of pairs $`\ell\lt k\le N`$ representing any given positive sum or difference by $`O_\varepsilon(N^\varepsilon)`$. We rescale the curves traced by the index pairs and use the determinant method of E. Bombieri and J. Pila, <https://doi.org/10.1215/S0012-7094-89-05915-2>. The pair estimate verifies the four-term condition in Murai's theorem, which gives the Gaussian limit with the stated phases and choice of Borel set.

* The proof gives the rescalings, the determinant estimate and the application of Murai's theorem. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-stretched-exponential-frequencies/PROOF.md>
* The review compares the original statements, earlier results and the scope of the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-stretched-exponential-frequencies/REVIEW.md>

OpenAI Codex developed the pair estimate, wrote the proof and checked the argument in a separate internal review. The proof has no external referee report.

**Lean status:** full. The limit theorem and its consequences are [formalized in Lean](FORMALIZATION.md). An earlier [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-stretched-exponential-frequencies) states the theorem with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *A Gaussian limit for stretched exponential frequencies*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-stretched-exponential-frequencies>. Please credit Erdős for the question, Murai for his criterion and earlier range, and Bombieri and Pila for the determinant method. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
