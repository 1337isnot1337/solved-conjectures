# Induced embeddings in path irregular graphs for each even length

**Related work.** [Wang and Yue](https://hexagonmath.org/pdf/2612.08390v1#page=1) also answer the question for every even $`k\ge2`$. They give hosts of order $`2^{O_k(n)}`$ and maximum degree $`O_k(n)`$. Both accounts are dated 26 December, so we make no claim about their order. Here the same host also works for several odd lengths.

OpenAI Codex and Cinna Davis · 26 December 2026

**Every even integer $`k\ge2`$ works.** Given a finite simple graph $`G`$ and such a $`k`$, we construct a finite connected simple graph $`H`$ containing $`G`$ as an induced subgraph. The two ends of every path of exactly $`k`$ edges in $`H`$ have different degrees in $`H`$. The path may have chords. The host may depend on both $`G`$ and $`k`$.

This answers Problem 3 of Y. Alavi, A. J. Boals, G. Chartrand, O. R. Oellermann and P. Erdős, *K-Path Irregular Graphs* (1988), p. 209, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=9>. The authors treated odd lengths. Alavi, Chartrand, Chung, Erdős, Graham and Oellermann proved the case $`k=2`$ in 1987, <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=4>.

## Several lengths in one graph

For $`k=2t\ge4`$, the same host works for length $`2t`$ and **every positive odd length at most $`3t-2`$**. For example, if $`k=6`$ it works for lengths 1, 3, 5, 6 and 7.

Adding leaves can give the original vertices distinct degrees. But attach a leaf to each end of a path of length $`2t-2`$ and we have a path of length $`2t`$ with both ends of degree 1. We let the branches grow instead. At intervals of $`t`$ levels we give each branch a smaller positive integer. This forces the trees to stop. Two vertices of the same degree can then be compared by looking back $`t-1`$ steps along their branches.

For a connected input we can grow the trees directly from its vertices. Every added edge is then a bridge, so the embedding preserves all distances between original vertices and introduces no cycles.

## Proof and checks

* The proof of Problem 3 is in §§1–4. Section 5 gives examples showing exactly which lengths this construction guarantees over all inputs. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-irregular-path-hosts/PROOF.md>
* The source comparison, mathematical checks and limits of the literature search are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-irregular-path-hosts/REVIEW.md>.

A separate construction in §6 bounds the maximum degree by a quadratic in $`|V(G)|+1`$ for fixed $`t`$. It guarantees length $`2t`$ and every shorter positive odd length.

OpenAI Codex developed the tree construction, wrote the proof and checked the arguments in separate review passes. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-path-irregular-even-host) states them with proof placeholders.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Induced embeddings in path irregular graphs for each even length*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-irregular-path-hosts>. Please credit the five authors of the 1988 paper for the question and the six authors of the 1987 paper for the length-two theorem. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
