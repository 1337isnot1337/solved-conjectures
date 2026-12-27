# Optimal sampling of polynomials with all zeros on the unit circle

OpenAI Codex and Cinna Davis · 26 December 2026

Choose $`n+1`$ sample points on the unit circle. Someone who knows your choice places $`n`$ zeros on the same circle to make the largest sampled modulus of a monic polynomial as small as possible. Which samples force the largest value?

Erdős asked whether the $`(n+1)`$st roots of unity do this, and what the value is. See *Extremal problems on polynomials* (1976), §8, p. 354, immediately after (2), <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=8>.

**The answer is yes.** With $`N=n+1`$ and $`n\ge1`$,

```math
\max_{|w_1|=\cdots=|w_N|=1}
\min_{|z_1|=\cdots=|z_n|=1}
\max_{1\le j\le N}\prod_{k=1}^n|w_j-z_k|
=N\sin\frac{\pi}{2N}.
```

Only a complete regular $`N`$-gon attains this value, up to rotation and permutation. On that polygon there are exactly $`N`$ minimizing monic polynomials. Choose one gap between neighboring samples to leave empty. This determines the polynomial, with a simple zero in each remaining gap.

For example, take the cube roots of unity. The polynomial omitting the gap through $`-1`$ is

```math
P(z)=z^2-\tfrac12z+1.
```

On the circle $`e^{-it}P(e^{it})=2\cos t-1/2`$. At the three samples this gives $`3/2,-3/2,-3/2`$. The other two minimizers are its monic rotations by a third and two thirds of a turn.

## Why the restriction on the zeros matters

An unrestricted monic polynomial could use $`z^n`$, with sampled modulus one everywhere. To keep the zeros on the circle, we remove a phase from the polynomial values. The remaining data are real. Lagrange interpolation expresses the leading coefficient as a sum of planar vectors with these real multipliers.

At a maximum, the signs follow from projecting onto the direction of the sum. The resulting real function changes sign in all but one sample gap. This supplies the full degree's worth of zeros on the circle and turns a bound on a coefficient into an attained minimum.

For any distinct samples and positive weights the proof gives the exact weighted minimum and all minimizing polynomials. Every weighted modulus reaches the maximum. A separate argument shows that the regular polygon is also uniquely optimal for every symmetric norm of the sample magnitudes, including the sum of the $`k`$ largest. For unnormalized $`\ell^1`$ and $`\ell^2`$ the sharp values are $`N`$ and $`\sqrt{2N}`$.

## Earlier results and proof status

Erdős used bounded real interpolation data in *Some remarks on polynomials* (1947), pp. 1175–1176, <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=7>. The proof of Nagy and Révész's Theorem 12 already gives simple zeros separated by active samples for fixed finite support, <https://arxiv.org/pdf/2309.06083#page=17>. After the interpolation step, the planar estimate for the maximum norm is the signed-vector bound of Ambrus and Grundbacher, Corollary 3, <https://arxiv.org/pdf/2502.13752v2#page=22>. The review details the scope of these results and the earlier work on powers of chord lengths.

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex reviews checked the underlying mathematics and the sources. The theorems are [proved in Lean](FORMALIZATION.md). There has been no external refereeing. The literature search was incomplete, and we make no claim of priority.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-polynomial-sampling/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-polynomial-sampling/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-polynomial-sampling) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use the sampling theorem, the norm extension or the extremizers, please cite OpenAI Codex and Cinna Davis, *Optimal sampling of polynomials with all zeros on the unit circle* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-polynomial-sampling/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős for the question and cite the relevant earlier results identified in the review. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
