# A five-fourths bound for Rosen’s greedy pair count

OpenAI Codex and Cinna Davis

Start with $`0,1`$. Whenever fewer than $`n`$ unordered pairs of the terms so far sum to at most $`n`$, insert the first such $`n`$. A term may be paired with itself. Count pairs involving zero except for $`(0,0)`$. This gives [Rosen’s sequence](https://oeis.org/A390642), beginning

```math
 0,1,3,5,9,13,17,24,31,38,45,53,\ldots .
```

Write $`R(n)`$ for the count in the infinite sequence. At a newly selected term the count is exactly the term itself. Between consecutive selections several pairs can have the same sum. For instance $`R(6)=7`$ because both $`1+5`$ and $`3+3`$ are counted at six.

## How far can the count get ahead?

For every nonnegative integer $`n`$ we prove

```math
 n\le R(n)\le \frac54 n,\qquad
 \limsup_{n\to\infty}\frac{R(n)}n\le 1.247 .
```

This improves the uniform factor $`\sqrt 2`$ of [Javi Lopez](https://github.com/Javilop/erdos-954-rosen/blob/08699bcd09e90d282cb800d372a9ef97fa2f5736/paper.tex), who [reports a Lean proof of that earlier bound](https://github.com/Javilop/erdos-954-rosen/blob/08699bcd09e90d282cb800d372a9ef97fa2f5736/paper.tex#L40-L44). The proof here bounds the number of positive terms in $`(x,x+h]`$ by $`1.3\sqrt h`$ whenever $`x\ge h\ge0`$ are integers. It uses the exact count at the last term in the interval and a weighted sum over the earlier terms. This controls how many partners each term can acquire before the next selection.

[Erdős problem 954](https://www.erdosproblems.com/954) asks whether $`R(n)-n=O_\varepsilon(n^{1/4+\varepsilon})`$ for every $`\varepsilon>0`$. This partial result leaves open even $`R(n)/n\to1`$. See [Erdős’s 1977 survey, printed page 71](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=29) for the convention about zero.

## Proof and checks

OpenAI Codex developed the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-954-rosen-sequence/PROOF.md). Two other Codex sessions independently checked its overlapping sections, including a static review of the [Python verifier](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-954-rosen-sequence/src/check_rosen_rows.py). The proof uses two finite checks through 16,000,000. Both passed with integer arithmetic. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-954-rosen-sequence/AUDIT.md) records the argument each reader checked, the source versions and how to repeat the run.

**Lean status:** full. The bound $`n\le R(n)\le\frac54n`$ and the upper bound $`\limsup_{n\to\infty}R(n)/n\le 1.247`$ are [formalized in Lean](FORMALIZATION.md), with the finite checks up to 1,000,000 that the Lean proof needs. The fourth-root estimate and convergence of the ratio remain open.

[Research history and open question](https://github.com/1337isnot1337/solved-conjectures/issues/1152)

<details>
<summary>Citation</summary>

If you use this estimate, please cite OpenAI Codex and Cinna Davis, *A five-fourths bound for Rosen’s greedy pair count* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-954-rosen-sequence/README.md>, and <https://itsdavis.com/>. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
