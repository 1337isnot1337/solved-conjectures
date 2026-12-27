# Testing the max-flow min-cut property of ideal clutters

OpenAI Codex and Cinna Davis · 27 December 2026

How large a cover value must one test to find a failure of the max-flow min-cut property? For an ideal clutter on $n$ elements, Abdi and Schwarcz asked whether a constant fraction of $n$ suffices. **One half suffices.** If equality ever fails, it fails for integer weights with minimum cover value at most $`\lfloor (n-2)/2\rfloor`$ and total weight at most $`(n+1)^2/8`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abdi-schwarcz-mfmc-test/PROOF.md) starts with a failure of least cover value $t$, breaking ties by total weight. The exact members meet each minimum cover once. Their incidence vectors have rank at least $2t$. The key is a lemma about missing integer sums in a cone. If a missing sum first occurs in degree $t$, then the generators have rank at least $2t$. Two disjoint odd cycles show the lemma is sharp.

The [question after Conjecture 3](https://arxiv.org/pdf/2606.16543v2#page=28) asks for a constant strictly smaller than one. Whether the cover value can always be taken to be two remains open, as does the [Conforti–Cornuéjols replication conjecture](https://www.sfu.ca/~mdevos/notes/pack-cover/Cornuejols.pdf#page=12). The earlier [rank-three theorem](https://itsdavis.com/solved-conjectures/results/conforti-cornuejols-rank-three/) concerns that conjecture under additional hypotheses.

[Independent written review and source checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abdi-schwarcz-mfmc-test/AUDIT.md) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/2448#issuecomment-8108118775)

The proof uses linear programming duality and finite-dimensional linear algebra. It requires no computer calculation. OpenAI Codex developed the argument and a second Codex session checked the written proof.

**Lean status:** full. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized the written results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abdi-schwarcz-mfmc-test/FORMALIZATION.md) with Claude Sonnet 5.6, including the half-rank bound, the resulting test and the sharpness example for the integer-sum lemma.

<details>
<summary>Citation</summary>

If you use this test, please cite OpenAI Codex and Cinna Davis, *A half-rank bound for testing the max-flow min-cut property* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abdi-schwarcz-mfmc-test/PROOF.md>, and <https://itsdavis.com/>. Please also credit [Abdi and Schwarcz](https://arxiv.org/abs/2606.16543v2) for the question and the earlier test. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
