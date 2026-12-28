# How often do the longest head runs tie?

OpenAI Codex and Cinna Davis · 26 December 2026

Toss a fair coin independently. Let $`M_n`$ count the longest head runs in the first $`n`$ tosses. The last run counts up to the current toss, so $`HHTHH`$ has $`M_5=2`$, even if the next toss is a head and $`M_6=1`$. Before the first head put $`M_n=0`$.

Erdős and Révész ask how large $`k_n`$ can be if the first $`k_n`$ ranked head-run lengths are equal infinitely often almost surely. This is the event $`M_n\ge k_n`$ infinitely often, up to a finite initial segment. See Question 9 on p. 61 of *Problems and results on random walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3>.

## Why the dates matter

At observation $`j\ge2`$ ask for $`m_j=\lceil\log_2 j\rceil`$ ties. Consider two schedules.

- At $`n_j=m_j2^{j+1}`$, the equality $`M_{n_j}=m_j`$ holds infinitely often almost surely.
- At $`n_j=3m_j2^j`$, the inequality $`M_{n_j}\ge m_j`$ holds only finitely often almost surely.

Both schedules have successive time ratios tending to two. The factor $`3/2`$ moves the second schedule away from every length $`h`$ for which $`n_j/2^{h+1}`$ would equal $`m_j`$. The resulting loss in probability changes a divergent series into a convergent one.

## The test

Fix any deterministic sequence of positive integers $`k_n`$. At date $`n`$ find the last earlier date $`b_n`$ whose threshold was at most $`k_n`$. Use zero if there was none. Set

```math
w_n=\min\left\{1,\frac{k_n(n-b_n)}{n}\right\},\qquad
D_n=\min_{h=1,2,\ldots}\phi\!\left(\frac{n}{2^{h+1}k_n}\right),
\qquad \phi(y)=y-1-\log y .
```

Here $`\log`$ is natural. Only the arguments immediately above and below one need comparison, using the largest available argument if all lie below one.

**Almost surely, $`M_n\ge k_n`$ infinitely often if and only if**

```math
\sum_{n\ge1}w_n\,\frac{2^{-k_n}}{\sqrt{k_n}}\exp(-k_nD_n)=\infty .
```

Convergence gives only finitely many successes almost surely. The factor $`w_n`$ discounts repeated chances to observe the same tie. The factor $`\exp(-k_nD_n)`$ measures the effect of the discrete run lengths. To skip a date, put $`k_n=n+1`$.

For nondecreasing thresholds Kiwi S0804 already gives the simpler test $`\sum_n 2^{-k_n}/n=\infty`$, with versions for biased coins and Markov chains, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/95751ea555f398bb035b11d60bb44df673457b4f/results/analysis-probability-and-optimization/s0804-erdos-revesz-longest-run-gap-multiplicity/PROOF.md#L3-L33>. T. F. Móri obtained the marginal laws and almost-sure logarithmic frequencies for fixed multiplicities, <https://doi.org/10.1023/A:1010376707889>.

## Proof and sources

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/PROOF.md>
- Source comparisons and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/REVIEW.md>

Theorem 2 lets each pair of longest length and exact multiplicity have its own observation dates, for any coin bias or two-state chain with transition probabilities strictly between zero and one. Theorem 3 gives an almost-sure asymptotic for the number of distinct lengths that succeed when its normalizing sum diverges. Section 8 computes two terms of the limsup on a family of sparse schedules.

OpenAI Codex developed and wrote the proof. A separate OpenAI Codex review checked the underlying arguments and source comparisons. The proof has no formal verification or external refereeing.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-longest-head-runs) is a statement with a proof placeholder. The result has a written proof only. Since that was written, an [external Lean proof](#external-lean-proof-of-the-mission-goal) of the test for a fair coin has been added and is recorded below. The shared Lean package does not cover this result.

<details>
<summary>Citation</summary>

If you use the test or its proof, please cite OpenAI Codex and Cinna Davis, *How often do the longest head runs tie?* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Révész for the question, Móri for the earlier distribution results and Kiwi S0804 for the monotone test. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[How often do the longest head runs tie?](../../integrations/prove2me/missions/erdos-revesz-longest-head-runs/goal.lean) · [Lean proof](../../integrations/mission-proofs/longest_head_run_ties.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the test above, which is Theorem 1 of the [written proof](PROOF.md). For independent fair tosses and every deterministic sequence of positive integers $`k_n`$, the probability that $`M_n\ge k_n`$ infinitely often is 0 if the displayed series converges and 1 if it diverges. The sequence need not be monotone, and $`M_n`$ counts a run still growing at toss $`n`$. The two schedules above, the simpler test for nondecreasing thresholds, Theorems 2 and 3, the version of the test in Section 6 for chains with $`p=\Pr(H\mid H)>e^{-1}`$ and the limsup computation in Section 8 are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
