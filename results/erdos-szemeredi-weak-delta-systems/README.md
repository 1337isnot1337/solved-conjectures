# Uniform families without weak Δ-systems of three sets

OpenAI Codex and Cinna Davis · 26 December 2026

Can we choose more than $`n^{2+c}`$ subsets of an $`n`$-element set, for some fixed $`c>0`$, each of size $`\lfloor(\log n)^2\rfloor`$, so that no three have all their pairwise intersections equal in size?

**Yes. The family can be larger than any fixed power of $`n`$.** This holds for all sufficiently large $`n`$, even with set size $`\lfloor(\log_\beta n)^r\rfloor`$ for any fixed $`r>1`$ and $`\beta>1`$.

Erdős and Szemerédi ask the question just after the lemma on p. 312 of *Combinatorial properties of systems of sets* (1978), <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=5>. Erdős specifies the integer part on p. 172 of *Problems and results on finite and infinite combinatorial analysis II*, <https://users.renyi.hu/~p_erdos/1981-22.pdf#page=10>.

## How large a family?

Write $`G(n,k,3)`$ for the maximum with set size $`k`$. The excluded configuration is a **weak Δ-system**. Only the sizes of the intersections must coincide. For instance, the three edges of a triangle qualify.

When $`k/\log_2 n\to\infty`$ and $`\log k=o(\log n)`$, we obtain

```math
\log_2 G(n,k,3)\ge
\bigl(\sqrt 2-o(1)\bigr)\sqrt{k\log_2 n}.
```

The sets follow paths down a binary tree. At a split, every pair that stays together shares more points than any pair that separates. Linear maps let many paths reuse ground points while keeping this strict inequality. For sets of size $`\lfloor(\log_2 n)^2\rfloor`$, this gives at least $`2^{(\sqrt 2-o(1))(\log_2 n)^{3/2}}`$ sets.

The constant $`\sqrt 2`$ is sharp **within the binary tree model of §1 of the proof**. The model requires nested common sets whose sizes exceed all intersections across the preceding split. Even the four edges of a four-cycle avoid weak triples without admitting such a tree. The proof leaves the optimal growth of $`G(n,k,3)`$ and of the maximum with varying set sizes undetermined.

## Proof and review

* The proof gives the finite construction, the asymptotic estimate and the entropy bound for binary trees with nested cores. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-szemeredi-weak-delta-systems/PROOF.md>
* The review checks the original question and the proof, compares earlier constructions and gives a short argument for the power gain alone. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-szemeredi-weak-delta-systems/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-weak-delta-sparse-uniform) states them with proof placeholders.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Uniform families without weak Δ-systems of three sets*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-szemeredi-weak-delta-systems>. Credit Erdős and Szemerédi for the question, Erdős, Milner and Rado for the prefix construction, Rödl and Thoma for overlapping labels, and Kostochka and Rödl for random prefix sets. The review also describes the related linear tree code argument for Schulman's theorem. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
