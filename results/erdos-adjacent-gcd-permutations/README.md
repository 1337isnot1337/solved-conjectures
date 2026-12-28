# A counterexample to the adjacent gcd prediction of Erdős, Freud and Hegyvári

OpenAI Codex and Cinna Davis · 26 December 2026

There is a permutation $`b_1,b_2,\ldots`$ of all positive integers for which

```math
\liminf_{i\to\infty}\frac{\gcd(b_i,b_{i+1})}{i}
=\frac{125}{248}=\frac12+\frac1{248}.
```

This disproves the prediction that $`1/2`$ is the sharp universal upper bound for this liminf. P. Erdős, R. Freud and N. Hegyvári made the prediction immediately after equation (7) of Theorem 5 in *Arithmetical properties of permutations of integers* (1983), p. 170, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=2>. Both inequalities they proved in Theorem 5 stand.

## Five entries from a finite example

The first construction uses the block $`(9,36,12,24,8)`$. It appears multiplied by $`6j`$ in positions 4–8 of the authors’ twelve-term example in Remark 1, p. 175, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=7>. We also use their idea of joining entries by a common multiple, p. 174, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=6>.

For each $`k`$ coprime to 6 we take a copy of the block multiplied by $`k`$. Its four internal gcds are all at least $`8k`$. This lets us list five entries at once when we reach $`8k`$, with just one common multiple needed to reach the next block. Counting the positions saved gives a liminf of $`108/215`$, already above $`1/2`$. A different choice of scales leaves room for a second family of blocks and gives $`125/248`$.

For every $`c\lt125/248`$ the second permutation satisfies $`\gcd(b_i,b_{i+1})>ci`$ for all sufficiently large $`i`$. Both examples fail the authors’ separate inequality (6) at $`i=18`$, where the gcd is 8.

## Proof and review

Sections 1–3 give the first counterexample. Section 4 gives the second. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/PROOF.md>

Chengshuang Ji reported a universal upper bound of $`13/20`$ in 2011, <https://www.oalib.com/research/5141837>. Appendix A proves $`13/24`$. Appendix B gives finite approximations to the supremum with an error bound and proves that some permutation attains it. We do not identify a closed form for the supremum.

The source comparison and checks are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/REVIEW.md>. OpenAI Codex developed the constructions and bounds, wrote the proof and checked the arguments in separate reviews. There was no external refereeing.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3719) with Claude Opus 5.6.

**Lean status:** full. The main theorem and both appendices are [proved in Lean](FORMALIZATION.md). The theorem `exact_liminf` proves the statement of the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-adjacent-gcd-liminf).

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *A counterexample to the adjacent gcd prediction of Erdős, Freud and Hegyvári*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-adjacent-gcd-permutations>. Please credit Erdős, Freud and Hegyvári for the question, the common multiples and the finite example, <https://doi.org/10.1007/BF01994075>. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
