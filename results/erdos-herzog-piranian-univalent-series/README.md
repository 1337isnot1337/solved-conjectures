# A restriction on the exponents of univalent Taylor series

OpenAI Codex and Cinna Davis · 26 December 2026

Suppose a Taylor series represents a one-to-one holomorphic function in the unit disk and converges uniformly but fails to converge absolutely on the circle. Erdős, Herzog and Piranian observed that the positive exponents $`E`$ must satisfy $`\sum_{n\in E}1/n=\infty`$. They asked whether the exponents satisfy any stronger restriction. See the question after (2) on p. 75 of their 1951 paper, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=2>.

**Yes.** Count how many of the first $`J`$ intervals $`(1,2],(2,4],(4,8],\ldots`$ contain an exponent from $`E`$. If the count is $`D(J)`$, then

```math
d_E=\limsup_{J\to\infty}\frac{D(J)}{J}
\ \ge\ \frac1{\log_2 64828}\ >\ \frac1{16}.
```

To see what this rules out, start with exponent 1. For each $`k\ge2`$ take every $`k`$th integer in $`(2^{k^2},2^{k^2+1}]`$, starting at $`2^{k^2}+1`$. Each block contributes at least $`1/(2k)`$ to the reciprocal sum. The gaps tend to infinity, just as in the authors' second example. Yet only square-indexed intervals are occupied, giving $`d_E=0`$. Every univalent series supported on this set converges absolutely on the circle.

## Where the reciprocal sum must diverge

Bieberbach's distortion inequality bounds the growth of the sum of squared moduli of the derivative coefficients when the degree cutoff doubles. An empty interval contributes no growth. Iterating from different starting degrees gives a restriction even when the occupied intervals have density one.

Write $`S_J`$ for the sum of $`1/n`$ over $`n\in E`$ with $`2^{J-1}\lt n\le2^J`$, and put $`D(0)=0`$. Then

```math
R_J=\max_{0\le i\le J}\{J-i-16(D(J)-D(i))\},
\qquad
\sum_{J\ge1}2^{-R_J}S_J=\infty .
```

An interval following $`g`$ empty ones receives weight at most $`2^{15-g}`$. Section 3 gives an example with $`D(J)/J\to1`$ for which this weighted sum is finite even though the ordinary reciprocal sum diverges.

## A sharp endpoint

At $`d_E=0`$ every univalent series satisfies $`\sum_{n\ge1}n^s|a_n|\lt\infty`$ for $`0\le s\lt1/2`$. Section 4 constructs an example with divergence at $`s=1/2`$ and an injective continuous extension to the closed disk. For small positive densities the loss in the guaranteed exponent has linear order in $`d_E`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying estimates, examples and source question. The proof is written mathematics without Lean verification or external refereeing. The literature review leaves historical priority unsettled.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-herzog-piranian-univalent-series/PROOF.md>
- Mathematical review and earlier results · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-herzog-piranian-univalent-series/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-herzog-piranian-univalent-series) is a statement with a proof placeholder. The result has a written proof only. The shared Lean package does not cover this result. An [external Lean proof](#external-lean-proof-of-the-mission-goal) of the bound $`d_E>1/16`$, the divergence of the weighted sum and a set with growing gaps and $`d_E=0`$ is recorded below.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *A restriction on the exponents of univalent Taylor series* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-herzog-piranian-univalent-series/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős, Herzog and Piranian for the question and cite the original authors of any earlier results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[A weighted restriction on exponents of nonabsolutely convergent univalent series](../../integrations/prove2me/missions/erdos-herzog-piranian-univalent-series/goal.lean) · [Lean proof](../../integrations/mission-proofs/exponent_obstruction.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. Let $`\sum a_nz^n`$ converge in the open unit disk to a bounded one-to-one function with $`\sum|a_n|=\infty`$, and let $`E`$ be any set of positive integers containing the positive exponents of the series. This proves that $`\sum_{n\in E}1/n=\infty`$, $`d_E>1/16`$ and $`\sum_{J\ge1}2^{-R_J}S_J=\infty`$. It also proves that there is an infinite set $`E`$ of positive integers, not tied to such a series, that contains 1 and has gaps tending to infinity, a divergent reciprocal sum and $`d_E=0`$. The density bound for unbounded functions, the sharper bound $`1/\log_2 64828`$, the example with $`D(J)/J\to1`$ and the results on $`\sum n^s|a_n|`$ are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
