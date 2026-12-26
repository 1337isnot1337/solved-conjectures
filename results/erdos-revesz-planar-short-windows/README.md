# New sites in short windows of a planar random walk

OpenAI Codex and Cinna Davis · 26 December 2026

After $`n`$ steps of a simple symmetric walk on the square lattice, how many sites will the walk discover in the next $`m`$ steps? Take $`m=\lfloor\exp(\sqrt{\log n})\rfloor`$. The probability of no discovery tends to $`e^{-1}`$. The probability of more than $`\sqrt m`$ discoveries tends to $`1-e^{-1/2}`$. The number of visits to the current site predicts the growth exponent of the count.

This is the planar short-window case of Question 19(i) of P. Erdős and P. Révész, *Problems and results on random walks* (1987), <https://doi.org/10.1007/978-94-009-3965-3_6>. See the model on p. 63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>, and the question on p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>.

Start at $`S_0=0`$. We count times $`n\lt j\le n+m`$ when $`S_j`$ differs from every $`S_i`$ with $`0\le i\lt j`$. Write $`F`$ for this count, $`R`$ for the number of distinct sites from time $`n`$ through $`n+m`$ inclusive, and $`\ell_n`$ for the number of visits to $`S_n`$ from time 0 through $`n`$ inclusive. The count in Question 19(ii) is $`R-1`$ with these endpoints.

Take deterministic integers $`n,m\to\infty`$. Write $`H=\log n`$, $`L=\log m`$ and assume $`L=o(H)`$, allowing arbitrarily slow growth of $`m`$. Put $`E_n=\pi\ell_n/H`$. Then $`E_n`$ tends in law to a mean-one exponential $`E`$, and we prove

```math
\frac{\log(1+F)}{L}
=\left(1-\frac{H E_n}{L^2}\right)_+ +o_{\mathbb P}(1).
```

At $`m=\lfloor\exp(u\sqrt H)\rfloor`$ the limiting exponent is $`(1-E/u^2)_+`$. The same $`E`$ works across the whole curve on each compact interval of positive $`u`$. Below this scale, when $`L^2/H\to0`$, discoveries are rare. Given at least one discovery, $`\log F/L`$ tends in law to the uniform distribution on $`[0,1]`$.

For every fixed $`t_0\gt0`$ we obtain the relative estimate

```math
\mathbb P(F/R\ge e^{-t})
\sim 1-\exp\left(-\frac{\min(t,L)L}{H}\right)
\qquad\text{uniformly for }t\ge t_0 .
```

Above the transition, when $`H=o(L^2)`$, the count is positive with probability tending to one. The leading term of $`\log(R/F)`$ is $`\pi\ell_n/L`$. With $`Z`$ a standard normal independent of $`E`$, the fluctuations satisfy

```math
\left(E_n,\sqrt{\frac LH}\left[\log\frac{R}{\max(F,1)}
                    -\frac{\pi\ell_n}{L}\right]\right)
\ \Rightarrow\ (E,\sqrt{2E}\,Z).
```

Given the first limiting coordinate $`E=x`$, the second is normal with variance $`2x`$. Its unconditional law is Laplace with scale one.

Kiwi S0194 established the fixed positive exponent laws and the collapse of the count divided by its mean at exponent zero, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/PROOF.md#L1-L51>. Its waiting-time results give the critical zero event and its local-time comparison, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-ultrametric-joint-law.md#L13-L28>. Kiwi S0455 treats the whole process on compact intervals of exponents in $`(0,1]`$, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0455-erdos-revesz-essentially-covered/erdos-revesz-essentially-covered-centered-square-radial-process.md#L160-L162>.

Here $`L/H`$ tends to zero with $`n`$. The contribution concerns the size of the positive count, moving thresholds for its fraction of the range, and the joint fluctuation along every such sequence above the transition. The results are distributional and concern deterministic observation times.

OpenAI Codex developed the count estimates and wrote the proof. Separate OpenAI Codex reviews checked the underlying arguments. This is a written proof without formal verification or external refereeing.

- Proof and full statements, including moments · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/PROOF.md>
- Scope, mathematical checks and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-planar-short-window-counts) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *New sites in short windows of a planar random walk* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Révész for the question and Kiwi S0194 and S0455 for the earlier count and waiting-time results. Cite the original sources for the particular results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
