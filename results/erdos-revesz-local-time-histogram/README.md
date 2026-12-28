# The largest class of equally visited sites on the line

OpenAI Codex and Cinna Davis · 26 December 2026

Among the sites visited by a simple symmetric random walk on the integers, how many share the most common visit count? Count visits from step 1 through step $`n`$. For example, on the path

```math
0,1,2,3,4,5,4,3,2,1,0,1
```

the sites 0 and 5 have each been visited once, the sites 2, 3 and 4 twice, and site 1 three times. The largest class has size three. Its members all have two visits, though the most visited site has three.

Start the walk at $`S_0=0`$ with independent fair steps of size one. For each positive integer $`r`$, let $`f_r(n)`$ count the sites visited exactly $`r`$ times. The local-time histogram has height

```math
M_n=\max_{r\ge1} f_r(n).
```

**Theorem.** Almost surely, with natural logarithms,

```math
\liminf_{n\to\infty}\frac{M_n\log\log n}{\log n}=\frac12.
```

In particular, $`M_n\to\infty`$ almost surely. This proves the first assertion of the conjecture in §5 of P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), pp. 309, 319–320, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317>, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=327> and <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=328>. Their $`|A(n,1)|`$ equals $`M_n`$. Including the starting visit changes only the origin's class, so the resulting maximum satisfies $`M_n-1\le M_n^{(0)}\le M_n+1`$ and has the same lower limit after normalization.

Almost surely, for every $`0\lt\varepsilon\lt1/2`$, the height is eventually at least $`(1/2-\varepsilon)\log n/\log\log n`$ and infinitely often at most $`(1/2+\varepsilon)\log n/\log\log n`$. The level attaining the maximum can vary with the path and the time.

## Why the constant is one half

For the lower bound, leave the midpoints of many two-step loops undecided. At suitably separated sites the visit counts are then independent binomial variables with different shifts. Within a group of sites with similar shifts, each count has a chance to be drawn uniformly from the same list of target values. Across all groups there are $`n^{1/2+o(1)}`$ pairs of a group and a target. For $`k`$ of order $`\log n/\log\log n`$, the probability of at least $`k`$ uniform draws of one target in one group is $`\exp(-(1+o(1))k\log k)`$. The balance occurs at $`k\log k\sim\tfrac12\log n`$.

For the upper bound, stop at the $`K`$th return to zero. The edge crossings on either side form branching processes. Reading them outwards gives a conditional probability for each next site to have a given visit count. Controlling the sums of these probabilities across nearby counts yields the matching estimate along a sequence of returns.

* The proof gives the all-times lower bound in §§1–2 and the return-time upper bound in §§3–6. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/PROOF.md>
* The source comparison and proof checks discuss the second assertion about the minimum, earlier results on once-visited sites and the methods used here. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-local-time-histogram) is a statement with a proof placeholder. The result has a written proof only. Since that was written, an [external Lean proof](#external-lean-proof-of-the-mission-goal) of the theorem has been added and is recorded below. The shared Lean package does not cover this result.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The lower envelope of the largest class of equally visited sites*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/PROOF.md>. Please credit Erdős and Révész for the question and cite the original sources for earlier results you use. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[The largest class of equally visited sites on the line](../../integrations/prove2me/missions/erdos-revesz-local-time-histogram/goal.lean) · [Lean proof](../../integrations/mission-proofs/liminf_eq_half_almost_surely.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the theorem above. For the walk started at 0, with visits counted from step 1 through step $`n`$, almost surely the lower limit of $`M_n\log\log n/\log n`$ is $`1/2`$. The Lean statement says that, almost surely, for every $`\varepsilon>0`$ the ratio is eventually above $`1/2-\varepsilon`$ and infinitely often below $`1/2+\varepsilon`$. The remark that the maximum $`M_n^{(0)}`$, which also counts the starting visit, has the same normalized lower limit is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
