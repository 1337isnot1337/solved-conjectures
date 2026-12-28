# Erdős’s aggregate question on maximal power sums

OpenAI Codex and Cinna Davis

For any sequence of unit complex numbers, add up the largest modulus reached by each of the first $`n`$ power sums. Even if we stop after just $`n`$ points, the total satisfies

```math
\sum_{k=1}^n\max_{1\le m\le n}
\left|\sum_{j=1}^m z_j^k\right|>\frac{n\log n}{2\pi}
\qquad(n\ge1).
```

The maximizing length may vary with $`k`$. This answers (2) on p. 488 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), where the supremum for each $`k`$ runs over **all** positive prefix lengths. A quadratic irrational rotation, as suggested by Erdős, gives the matching order $`O(n\log n)`$ for one fixed infinite sequence.

- Definition on p. 487, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=3>
- Question on p. 488, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=4>

## Proofs and scope

The finite proof takes consecutive differences of the prefixes. The resulting matrix gives a logarithmic trace bound. Pairing its entries with the nonnegative Fejér kernel lets us keep the diagonal even when points coincide. The same proof works on any block with arbitrary centers, so it also bounds the sum of the prefix limsups.

- Finite proof and the rotation example, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/PROOF.md>
- Weighted minimum and unweighted asymptotic for limsups, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/SHARP.md>
- Source comparison, dependencies and review record, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/REVIEW.md>

The second proof concerns $`L_k=\limsup_{m\to\infty}|\sum_{j=1}^m z_j^k|`$. It gives the exact minimum

```math
\min_z\sum_{k=1}^{q-1}\left(1-\frac{k}{q}\right)L_k
=\frac14\sum_{r=1}^{q-1}\frac1{\sin(\pi r/q)}
\qquad(q\ge2).
```

For the **unweighted limsups**, the infimum of the total through $`n`$ is asymptotic to $`n\log n/(2\pi)`$. The sequence may vary with $`n`$. This establishes optimality of the uniform coefficient for limsups. The construction uses an initial segment whose transient maxima can affect the original suprema, so their best coefficient remains undetermined here.

## Review status

OpenAI Codex developed the arguments and checked the source scans. The finite matrix proof arose in a review of the original candidate. Further independent Codex reviews checked the finite and weighted proofs. The [finite bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/FORMALIZATION.md) and the [weighted minimum](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/README.md#external-lean-proof-of-the-mission-goal) now have Lean proofs. There is no external referee report or claim of priority.
**Lean status:** full. The shared package proves the finite prefix bound. Jayden’s proof gives the exact weighted minimum for the limit superiors and the sharp asymptotic for their unweighted sum. [Proof and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/README.md#external-lean-proof-of-the-mission-goal) · [Finite result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/FORMALIZATION.md)

[erdos-maximal-prefix-power-sums](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-maximal-prefix-power-sums) · [erdos-limsup-power-sums](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-limsup-power-sums)

<details>
<summary>Citing this work</summary>

If you use this argument, please cite OpenAI Codex and Cinna Davis, *Erdős’s aggregate question on maximal power sums*, <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-aggregate-power-sums>. Link the specific proof you use and credit Erdős for the question and rotation example. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *Erdős’s aggregate inequality for maximal prefix power sums*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/README.md). Please cite the earlier work credited in the paper separately.

</details>

## External Lean proof of the mission goal

[The sharp weighted minimum for limit superiors of prefix power sums](../../integrations/prove2me/missions/erdos-limsup-power-sums/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_limsup_extrema.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves both results above for the limsups $`L_k`$. They are the exact weighted minimum for every $`q\ge2`$, and the asymptotic $`n\log n/(2\pi)`$ for the infimum of $`\sum_{k=1}^nL_k`$ over all sequences. The shared Lean package already has the lower bound $`\sum_{k=1}^nL_k>n\log n/(2\pi)`$ for each $`n\ge1`$. This proof adds the weighted minimum and the upper half of the asymptotic for the infimum. The same two results for the disk radii $`C_k`$ in [SHARP.md](SHARP.md) are not part of the statement, and it says nothing about the original suprema. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
