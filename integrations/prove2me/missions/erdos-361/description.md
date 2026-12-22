For every real 0 < c < 1 and all sufficiently large odd integers t, the even integers from 1 through ⌊ct⌋ form the unique largest subset of that interval with no subset sum equal to t.

This asks for Corollary 2 below the endpoint without assuming Freiman’s sparse lemma. The existing Lean result assumes that lemma here and proves the size assertion at c = 1 separately.

Erdős and Graham asked the original question. Mateo Matijasevick formulated the odd-target conjecture. The proof is by OpenAI Codex and Cinna Davis.

[Original source](https://arxiv.org/abs/2611.17205v1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/erdos-361/PROOF.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/erdos-361/REVIEW.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/Erdos361OddTarget.lean)
